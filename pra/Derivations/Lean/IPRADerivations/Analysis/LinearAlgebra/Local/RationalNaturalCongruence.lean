import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDivisibility

/-! # Reduction of natural coefficients in a local matrix congruence -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalDivision (rationalEq_of_eq)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq integralRect_scaleMat)
open RationalLocalModuleLength (pPow)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matAdd_cancel_right)
open RationalSignedInteger (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B C D X m r a b : PTm n}

theorem pPow_code (p k : PTm n) : Γ ⊢[PRAAx] pPow p k ≐ natCode (pw p k) := by
  unfold pPow RationalPrimeValuation.ratio natCode
  ipra_rw [pw_zero] using [RationalIntegerNormalization.subst_normalize,ZT.subst_ofNat]

theorem nat_scale_congr (X m r : PTm n) (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode a) X m r) (scaleMat (natCode b) X m r) m r :=
  scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr e)) (matEq_refl _ _ _)

theorem reduceAt (a k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] integralRect p X m r) :
    Γ ⊢[PRAAx] modAt p k (scaleMat (natCode a) X m r)
      (scaleMat (natCode (rem a (pw p k))) X m r) m r := by
  let b := quo a (pw p k)
  have v := scaled_bound k hp (integralRect_scaleMat _ _ _ _ _ hp (integral_scalarOfNat p b hp) x)
  ipra_rw [pPow_code] at v using [subst_bound,subst_scaleMat]
  refine of_equal hp (sub_of_sum ?_) v
  exact matEq_trans (matAdd_congr_matEq (nat_scale_mul _ _ _ _ _) (matEq_refl _ _ _))
    (matEq_trans (nat_scale_add _ _ _ _ _) (nat_scale_congr _ _ _ (div_mod_eq _ _).eqSymm))

theorem natAt (hp : Γ ⊢[PRAAx] prime p) (x : Γ ⊢[PRAAx] integralRect p X m r)
    (e : Γ ⊢[PRAAx] rem a (pw p k) ≐ rem b (pw p k)) :
    Γ ⊢[PRAAx] modAt p k (scaleMat (natCode a) X m r) (scaleMat (natCode b) X m r) m r :=
  transAt hp (reduceAt a k hp x)
    (transAt hp (eqAt hp (nat_scale_congr _ _ _ e)) (symmAt hp (reduceAt b k hp x)))

/-- A + D = B + C transports the congruence C ≡ D to A ≡ B. -/
theorem balanceAt (hp : Γ ⊢[PRAAx] prime p)
    (balance : Γ ⊢[PRAAx] matEq (matAdd A D m r) (matAdd B C m r) m r)
    (cd : Γ ⊢[PRAAx] modAt p k C D m r) :
    Γ ⊢[PRAAx] modAt p k A B m r := by
  refine of_equal hp (sub_of_sum (matAdd_cancel_right (S := D) ?_)) cd
  refine matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans ?_ (matEq_symm balance))
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_comm _ _ _ _)) ?_
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _)) (matEq_trans
    (matAdd_congr_matEq (matAdd_sub_cancel _ _ _ _) (matEq_refl _ _ _)) (matAdd_comm _ _ _ _))

#print axioms pPow_code
#print axioms nat_scale_congr
#print axioms reduceAt
#print axioms natAt
#print axioms balanceAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
