import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral

/-! # A uniform denominator for the simultaneous section

Each factor contributes at most one period to the denominator,
even at primes dividing the period. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add natCode_represents)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_one scaleMat_at
  scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat)
open RationalDivision (rationalEq_of_eq rationalEq_refl reciprocal subst_reciprocal)
open GaussianRationalSyntheticBounds (natCode_multiply)
open RationalLocalInversion (wellFormedRect_scaleMat)
open RationalNaturalScaling (nat_nonzero)

theorem scale_section (T m i : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode i) (sectionMap T m i) m m) (primitive T m i) m m :=
  matEq_trans (scaleMat_scaleMat _ _ _ m m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq
      (RationalDivision.multiply_reciprocal_right _ (nat_nonzero i hi))) (matEq_refl _ _ _))
      (scaleMat_one _ m m))

theorem step_denominator (T m i j : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (pw i (succ j))) (sections T m i (succ j)) m m)
      (matMul (primitive (entry T j) m i) (scaleMat (natCode (pw i j)) (sections T m i j) m m) m m m)
      m m := by
  let C := sectionMap (entry T j) m i
  let Q := sections T m i j
  let d := natCode (pw i j)
  ipra_rw [pw_succ,sections_succ] using [subst_matEq,subst_scaleMat,subst_natCode]
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply _ _).eqSymm)
    (matEq_refl _ _ _)) ?_
  refine matEq_trans (matEq_symm (scaleMat_scaleMat d (natCode i) _ m m)) ?_
  refine matEq_trans ?_ (matEq_symm (scaleMat_mul_left d _ Q m m m))
  exact scaleMat_congr_matEq (rationalEq_refl _)
    (matEq_trans (matEq_symm (scaleMat_mul_right _ C Q m m m))
      (matMul_congr_left Q m m m (scale_section _ _ _ hi)))

theorem sections_integral (p T m i f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le one i)
    (h : Γ ⊢[PRAAx] integralFamily p T m f) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (natCode (pw i f)) (sections T m i f) m m) m m := by
  ipra_binduct_upto f using [subst_integralRect,subst_scaleMat,subst_natCode,subst_sections]
  · ipra_rw [pw_zero,sections_zero] using [subst_integralRect,subst_scaleMat,subst_natCode]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
      (scaleMat_one _ _ _) (integralRect_identityMat _ _ hp)
  · ipra_step [ih,hj] with [hp,hi,h] using
      [subst_prime,subst_integralFamily,subst_integralRect,subst_scaleMat,subst_natCode,subst_sections]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
      (step_denominator _ _ _ _ hi) (integralRect_matMul _ _ _ _ _ _ hp
        (primitive_integral _ _ _ _ hp (integral_at h hj)) ih)

theorem preimage_integral (p T m i f Y k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le one i)
    (h : Γ ⊢[PRAAx] integralFamily p T m f) (int : Γ ⊢[PRAAx] integralRect p Y m k) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (natCode (pw i f))
      (matMul (sections T m i f) Y m m k) m k) m k :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (scaleMat_mul_right _ _ _ _ _ _))
    (integralRect_matMul _ _ _ _ _ _ hp (sections_integral p T m i f hp hi h) int)

#print axioms preimage_integral

end LeanProofs.IPRA.Analysis.RationalCyclicAction
