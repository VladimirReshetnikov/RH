import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictionCorrection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul

/-! # Rank of the correction on the selected span

For every integral approximation H to the scaled ambient operator A,
the order deficit is bounded by a clearing exponent times the rank
of (A − H) on the selected span. The rank can be computed on any
spanning list, even one with dependent columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_pw)
open GaussianRationalSyntheticBounds (natCode)
open RationalCyclicAction (restricted)
open RationalEntryExpansion (cleared of_exponent)
open RationalFullRankSolver (fullColumns full_of_left_inverse)
open RationalIndependentColumns (selectedRank rank_of_factor selected_factorization)
open RationalLocalInversion (clearMatExp)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalOrthogonalBasis (subst_absorbRank)
open RationalPrimeValuation (nonzero ratio value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p A H F X G Y m b r s e U P V L T k : PTm n}

def correctionRank (A H F m b r : PTm n) :=
  selectedRank (identityMat m) (matMul (matSub A H m b) F m b r) m r

ipra_subst correctionRank [selectedRank,subst_absorbRank,subst_identityMat,subst_matMul,subst_matSub]

theorem correction_rank_mono (A H m : PTm n)
    (span : Γ ⊢[PRAAx] matEq (matMul F X b r s) G b s) :
    Γ ⊢[PRAAx] le (correctionRank A H G m b s) (correctionRank A H F m b r) :=
  rank_of_factor (RationalIdentityMetric.sym m) (RationalIdentityMetric.pivots m)
    (matMul_replace_right (matSub A H m b) m span)

theorem correction_rank_eq (A H m : PTm n)
    (span : Γ ⊢[PRAAx] matEq (matMul F X b r s) G b s)
    (back : Γ ⊢[PRAAx] matEq (matMul G Y b s r) F b r) :
    Γ ⊢[PRAAx] correctionRank A H G m b s ≐ correctionRank A H F m b r :=
  le_antisymm (correction_rank_mono A H m span) (correction_rank_mono A H m back)

theorem restriction_of_exponent (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] fullColumns F b r) (ih : Γ ⊢[PRAAx] integralRect p H m b)
    (hc : Γ ⊢[PRAAx] cleared p e A m b) :
    Γ ⊢[PRAAx] le (restrictionCost p A F m b r) (correctionRank A H F m b r * e) := by
  let W := matMul (matSub A H m b) F m b r
  have fact := (selected_factorization (Γ := Γ) (identityMat m) W m r
    (RationalIdentityMetric.sym m) (RationalIdentityMetric.pivots m)).andE₂.andE₁
  have hd := pw_one_le (le_trans Common.one_le_two hp.andE₁) e
  have read := matEq_refl (Γ := Γ) (matMul (scaleMat (natCode (pw p e)) A m b) F m b r) m r
  have bound := (restriction_of_scaled_correction hp hf hd hc ih read fact).andE₂
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (val_pw e hp.andE₁)) bound

theorem scaled_order_of_rank (t : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] restricted U P V L T b k)
    (hn : Γ ⊢[PRAAx] nonzero (determinant T k))
    (ih : Γ ⊢[PRAAx] integralRect p H b b)
    (hc : Γ ⊢[PRAAx] cleared p e (scaleMat (ratio p t.neg t.pos) U b b) b b) :
    let R := scaleMat (ratio p t.neg t.pos) U b b
    Γ ⊢[PRAAx] zle (ZT.ofNat k*t)
      (value p (determinant T k) + ZT.ofNat (correctionRank R H V b b k * e)) := by
  intro R
  have low := scaled_restriction_floor t hp h hn
  have bound := restriction_of_exponent hp (full_of_left_inverse h.andE₂.andE₁) ih hc
  ipra_zle [R] zsl low + sl bound

theorem computed_order_of_rank (t : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] restricted U P V L T b k)
    (hn : Γ ⊢[PRAAx] nonzero (determinant T k))
    (ih : Γ ⊢[PRAAx] integralRect p H b b) :
    let R := scaleMat (ratio p t.neg t.pos) U b b
    Γ ⊢[PRAAx] zle (ZT.ofNat k*t)
      (value p (determinant T k) + ZT.ofNat (correctionRank R H V b b k * clearMatExp p R b b)) :=
  scaled_order_of_rank t hp h hn ih (of_exponent hp (le_refl _))

#print axioms correction_rank_mono
#print axioms correction_rank_eq
#print axioms restriction_of_exponent
#print axioms scaled_order_of_rank
#print axioms computed_order_of_rank

end LeanProofs.IPRA.Analysis.RationalLocalClearing
