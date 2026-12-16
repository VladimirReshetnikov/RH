import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMinorPivots
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPreparedCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelLattice
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestFamilyBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMinorBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualPairing

/-! # Discriminant estimates from lattice coordinates

Compare two changes of the common basis, test the exceptional
columns against forms vanishing on that basis and bound the cost
of the change of level on the full family. The integer matrix of
exceptional pairings uses the columns before orthogonal projection. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (subMat)
open RationalBlockLeftInverse (prefix_inverse)
open RationalBlockTriangular (zeroMat)
open RationalCommonIndex (common_index level_lattice)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalResidualBlock (residual_pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H b m D I τ T M N f F W A B E R V L P Q q : PTm n}

theorem first_inverse (c : Cut n)
    (inv : Γ ⊢[PRAAx] matEq (matMul c.inverse (c.basis b m) (c.width+m) b (c.width+m))
      (identityMat (c.width+m)) (c.width+m) (c.width+m)) :
    let L := subMat (subMat c.inverse zero zero c.width b) zero zero c.p b
    Γ ⊢[PRAAx] matEq (matMul L c.common c.p b c.p) (identityMat c.p) c.p c.p :=
  prefix_inverse c.common c.extra _ b c.p c.q
    (prefix_inverse (c.head b) c.last c.inverse b c.width m inv)

theorem common_estimate (c : Cut n)
    (inv : Γ ⊢[PRAAx] matEq (matMul c.inverse (c.basis b m) (c.width+m) b (c.width+m))
      (identityMat (c.width+m)) (c.width+m) (c.width+m))
    (fx : Γ ⊢[PRAAx] matEq c.common (matMul F B b c.p c.p) b c.p)
    (fw : Γ ⊢[PRAAx] matEq W (matMul F A b c.p c.p) b c.p)
    (ia : Γ ⊢[PRAAx] integerMatrix A c.p)
    (ib : Γ ⊢[PRAAx] integerMatrix B c.p)
    (idx : Γ ⊢[PRAAx] magnitude (determinant A c.p) ≐ I)
    (low : Γ ⊢[PRAAx] le (D*denominatorOf (disc H W b c.p)) (magnitude (disc H W b c.p))) :
    Γ ⊢[PRAAx] le (D*denominatorOf (disc H c.common b c.p))
      (pw I two*magnitude (disc H c.common b c.p)) := by
  have left := matEq_trans (matMul_assoc _ F B c.p b c.p c.p)
    (matEq_trans (matMul_congr_right _ c.p b c.p (matEq_symm fx)) (c.first_inverse inv))
  have nz := nonzero_det_of_left_inverse _ B c.p left
  exact common_index H F c.common W A B b c.p I D fx fw ia ib nz idx low

theorem combine (c : Cut n) {z : PTm n}
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one c.minor) (hi : Γ ⊢[PRAAx] le one c.index)
    (scale : Γ ⊢[PRAAx] T ≐ c.index*c.weight)
    (inv : Γ ⊢[PRAAx] matEq (matMul c.inverse (c.basis b m) (c.width+m) b (c.width+m))
      (identityMat (c.width+m)) (c.width+m) (c.width+m))
    (common : Γ ⊢[PRAAx] le (D*denominatorOf (disc H c.common b c.p))
      (pw I two*magnitude (disc H c.common b c.p)))
    (orth : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose E b c.q) H c.q b b)
      c.common c.q b c.p) (zeroMat c.q c.p) c.q c.p)
    (ir : Γ ⊢[PRAAx] integerMatrix R c.q)
    (nr : Γ ⊢[PRAAx] nonzero (determinant R c.q))
    (low : Γ ⊢[PRAAx] le z (magnitude (determinant R c.q)))
    (pair : Γ ⊢[PRAAx] matEq (pairing H E c.extra b c.q) R c.q c.q)
    (hn : Γ ⊢[PRAAx] le one N)
    (tests : Γ ⊢[PRAAx] testFamily (metricGram H E b c.q) c.q N f c.term c.minor)
    (total : Γ ⊢[PRAAx] c.full H b m τ M f) :
    Γ ⊢[PRAAx] c.estimates H b m D I τ T M N f z := by
  have r := matEq_trans (RationalResidualBlock.residual_pairing H E c.common c.extra b c.p c.q orth) pair
  have mid := minor_bound_at H E (c.middle H b) b c.q (c.maximum N f) c.minor
    hb sh ph ir r low hd (test_cap hn hd (RationalMatrixTraceAndProjectors.metricGram_symmetric _ _ _ _ sh)
      (RationalMetricPairing.minor_pivots sh ph pair nr) tests)
  exact .andI hd (.andI hi (.andI scale (.andI inv (.andI common (.andI mid total)))))

theorem from_full (c : Cut n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one c.minor) (hi : Γ ⊢[PRAAx] le one c.index)
    (scale : Γ ⊢[PRAAx] T ≐ c.index*c.weight)
    (inv : Γ ⊢[PRAAx] matEq (matMul c.inverse (c.basis b m) (c.width+m) b (c.width+m))
      (identityMat (c.width+m)) (c.width+m) (c.width+m))
    (fx : Γ ⊢[PRAAx] matEq c.common (matMul F B b c.p c.p) b c.p)
    (fw : Γ ⊢[PRAAx] matEq W (matMul F A b c.p c.p) b c.p)
    (ia : Γ ⊢[PRAAx] integerMatrix A c.p)
    (ib : Γ ⊢[PRAAx] integerMatrix B c.p)
    (idx : Γ ⊢[PRAAx] magnitude (determinant A c.p) ≐ I)
    (low : Γ ⊢[PRAAx] le (D*denominatorOf (disc H W b c.p)) (magnitude (disc H W b c.p)))
    (orth : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose E b c.q) H c.q b b)
      c.common c.q b c.p) (zeroMat c.q c.p) c.q c.p)
    (ir : Γ ⊢[PRAAx] integerMatrix R c.q)
    (nr : Γ ⊢[PRAAx] nonzero (determinant R c.q))
    (pair : Γ ⊢[PRAAx] matEq (pairing H E c.extra b c.q) R c.q c.q)
    (hn : Γ ⊢[PRAAx] le one N)
    (tests : Γ ⊢[PRAAx] testFamily (metricGram H E b c.q) c.q N f c.term c.minor)
    (total : Γ ⊢[PRAAx] c.full H b m τ M f) :
    Γ ⊢[PRAAx] c.estimates H b m D I τ T M N f one := by
  exact c.combine hb sh ph hd hi scale inv (c.common_estimate inv fx fw ia ib idx low)
    orth ir nr nr pair hn tests total

theorem prepared_estimates (c : Cut n) {U : PTm n}
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one c.minor) (hi : Γ ⊢[PRAAx] le one c.index)
    (scale : Γ ⊢[PRAAx] T ≐ c.index*c.weight)
    (data : Γ ⊢[PRAAx] c.prepared P H U V (matMul (transpose E b c.q) H c.q b b) b c.q m τ M f)
    (fx : Γ ⊢[PRAAx] matEq c.common (matMul F B b c.p c.p) b c.p)
    (fw : Γ ⊢[PRAAx] matEq W (matMul F A b c.p c.p) b c.p)
    (ia : Γ ⊢[PRAAx] integerMatrix A c.p)
    (ib : Γ ⊢[PRAAx] integerMatrix B c.p)
    (idx : Γ ⊢[PRAAx] magnitude (determinant A c.p) ≐ I)
    (low : Γ ⊢[PRAAx] le (D*denominatorOf (disc H W b c.p)) (magnitude (disc H W b c.p)))
    (ir : Γ ⊢[PRAAx] integerMatrix R c.q)
    (nr : Γ ⊢[PRAAx] nonzero (determinant R c.q))
    (pair : Γ ⊢[PRAAx] matEq (pairing H E c.extra b c.q) R c.q c.q)
    (hn : Γ ⊢[PRAAx] le one N)
    (tests : Γ ⊢[PRAAx] testFamily (metricGram H E b c.q) c.q N f c.term c.minor) :
    Γ ⊢[PRAAx] c.estimates H b m D I τ T M N f one := by
  unfold prepared at data
  ipra_rcases data as ⟨_,_,_,_,orth,inv,total⟩
  exact from_full c hb sh ph hd hi scale inv fx fw ia ib idx low orth ir nr pair hn tests total

#print axioms prepared_estimates

theorem lattice_estimates (c : Cut n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one c.minor) (hi : Γ ⊢[PRAAx] le one c.index)
    (scale : Γ ⊢[PRAAx] T ≐ c.index*c.weight)
    (inv : Γ ⊢[PRAAx] matEq (matMul c.inverse (c.basis b m) (c.width+m) b (c.width+m))
      (identityMat (c.width+m)) (c.width+m) (c.width+m))
    (fx : Γ ⊢[PRAAx] matEq c.common (matMul F B b c.p c.p) b c.p)
    (fw : Γ ⊢[PRAAx] matEq W (matMul F A b c.p c.p) b c.p)
    (ia : Γ ⊢[PRAAx] integerMatrix A c.p)
    (ib : Γ ⊢[PRAAx] integerMatrix B c.p)
    (idx : Γ ⊢[PRAAx] magnitude (determinant A c.p) ≐ I)
    (low : Γ ⊢[PRAAx] le (D*denominatorOf (disc H W b c.p)) (magnitude (disc H W b c.p)))
    (orth : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose E b c.q) H c.q b b)
      c.common c.q b c.p) (zeroMat c.q c.p) c.q c.p)
    (ir : Γ ⊢[PRAAx] integerMatrix R c.q)
    (nr : Γ ⊢[PRAAx] nonzero (determinant R c.q))
    (pair : Γ ⊢[PRAAx] matEq (pairing H E c.extra b c.q) R c.q c.q)
    (hn : Γ ⊢[PRAAx] le one N)
    (tests : Γ ⊢[PRAAx] testFamily (metricGram H E b c.q) c.q N f c.term c.minor)
    (hm : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le q (two*c.rank*f))
    (ip : Γ ⊢[PRAAx] integerRect P q (c.width+m))
    (lv : Γ ⊢[PRAAx] matEq (matMul L V (c.width+m) b (c.width+m))
      (identityMat (c.width+m)) (c.width+m) (c.width+m))
    (iq : Γ ⊢[PRAAx] integerMatrix Q (c.width+m))
    (level : Γ ⊢[PRAAx] matEq (matMul V (RationalLevelBasis.basis P (c.width+m) q M) b (c.width+m) (c.width+m))
      (matMul (c.basis b m) Q b (c.width+m) (c.width+m)) b (c.width+m))
    (base : Γ ⊢[PRAAx] le (pw (τ*c.index) two*magnitude (disc H V b (c.width+m)))
      (pw c.minor two*denominatorOf (disc H V b (c.width+m)))) :
    Γ ⊢[PRAAx] c.estimates H b m D I τ T M N f one := by
  exact from_full c hb sh ph hd hi scale inv fx fw ia ib idx low orth ir nr pair hn tests
    (level_lattice H hm hq ip lv iq level base)

#print axioms lattice_estimates

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
