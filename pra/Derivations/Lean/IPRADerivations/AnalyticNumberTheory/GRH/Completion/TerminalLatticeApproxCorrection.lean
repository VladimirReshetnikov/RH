import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxScalar

/-! A left inverse up to p^v converts both scaled residuals into
corrections against G itself. The observation need not be diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open RationalGaussianEmbedding (embed embed_congr embed_multiply subst_embed)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeValuation (ratio subst_ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open SpreadCodedMatrixAlgebra (matScale matScale_at matAdd matAdd_congr matScale_congr
  subst_matScale subst_matAdd)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible_of_same matIntegral_rightMap
  matDivisible_at subst_matIntegral qIntegral qDivisible_congr)
open SpreadMatrixTrace (same flip chain pre post assoc subst_same)
open TerminalIndexedMatrix (lift subst_lift lift_product)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (canonical_congr canonical_pair)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open SpreadCodedMatrixAlgebra (canonicalCells canonicalRow canonical_at subst_canonicalCells
  matSub matSub_at subst_matSub matSub_canonical matAdd_at same_refl rightMap_canonical)
open SpreadMatrixTrace (row subst_row)
open SpreadCodedPAdicIntegrality (matDivisible matDivisibleRow subst_matDivisible)
open TerminalLatticeDescent (clearing subst_clearing)
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at rightMap_id_right rightMap_scale_right matScale_mul)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correction (p k A B H r m : PTm n) := rightMap (errorTable p k A B r m) H r m m

theorem correction_integral (p k A B H r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] matIntegral p H m m)
    (h : Γ ⊢[PRAAx] matDivisible p k (matSub A B r m) r m) :
    Γ ⊢[PRAAx] matIntegral p (correction p k A B H r m) r m :=
  matIntegral_rightMap hp (error_integral _ _ _ _ _ _ hp h) hh

theorem corrected (p k A B H Y r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] canonicalCells A r m)
    (hy : Γ ⊢[PRAAx] same (rightMap H Y m m m) (lift (clearing p k m) m) m m) :
    Γ ⊢[PRAAx] same A (matAdd B (rightMap (correction p k A B H r m) Y r m m) r m) r m := by
  let E := errorTable p k A B r m
  have z := chain (assoc E H Y r m m m) (pre E r hy)
  have w := chain z (applied _ _ _ _ _ (normalized_canonical _ _ _ _ _))
  exact chain (decompose p k A B r m hp ha) (matAdd_congr (same_refl _ _ _) (flip w))

theorem extra_left (p v H G m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] same (rightMap H (lift G m) m m m) (lift (clearing p v m) m) m m) :
    Γ ⊢[PRAAx] same (rightMap H (weighed p one G m) m m m) (lift (clearing p (succ v) m) m) m m :=
  chain (rightMap_scale_right _ _ _ _ _ _)
    (chain (matScale_congr (.eqRefl _) hy) (extra _ _ _ hp))

#print axioms correction_integral
#print axioms corrected
#print axioms extra_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
