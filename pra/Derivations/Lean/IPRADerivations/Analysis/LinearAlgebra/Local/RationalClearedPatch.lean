import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePatch

/-! # Integral codes for both directions of a rational lattice change

Clearing the prescribed power of p gives the exact codes H I ± D Z,
where Z is the integer quotient of the scaled numerator. In particular
the same H works for the two opposite changes of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd matAdd_congr_matEq wellFormedRect_matAdd)
open RationalColumnDenominator (patchFactor_multiple patchQuotient patchQuotient_integer)
open RationalImageTransport (integer_scale)
open RationalIndependentColumns (complement)
open RationalIntegralBlocks (integerRect subst_integerRect integer_add integer_neg integer_identity)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixScaling (scaleMat scalarMat wellFormedRect_scaleMat)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq wellFormedRect_matSub scaleMat_sub)
open RationalMatrixValuation (clear_power_inverse)
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X m : PTm n}

theorem cleared_patch_code (a k D X m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let N := patchMove p a k D X m
    let H := clearPower p a (identityMat m) m
    let W := scaleMat (natCode D) (patchQuotient p (a+k) D X m m) m m
    Γ ⊢[PRAAx] clearPower p a (complement N m) m ≐ matSub H W m m ⋏
      clearPower p a (shear N m) m ≐ matAdd H W m m := by
  intro N H W
  have e : Γ ⊢[PRAAx] matEq (clearPower p a N m) W m m :=
    matEq_trans (clear_power_inverse a _ _ _ hp) (patchFactor_multiple p (a+k) D X m m)
  have h := matEq_refl (Γ := Γ) H m m
  have minus := matEq_trans (scaleMat_sub _ _ _ _ _) (matSub_congr_matEq h e)
  have plus := matEq_trans (scaleMat_add _ _ _ _ _) (matAdd_congr_matEq h e)
  exact .andI (table_code (wellFormedRect_scaleMat _ _ _ _) (wellFormedRect_matSub _ _ _ _) minus)
    (table_code (wellFormedRect_scaleMat _ _ _ _) (wellFormedRect_matAdd _ _ _ _) plus)

theorem cleared_patch_integer (a k D X m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let N := patchMove p a k D X m
    Γ ⊢[PRAAx] integerRect (clearPower p a (complement N m) m) m m ⋏
      integerRect (clearPower p a (shear N m) m) m m := by
  have h := integer_scale (pw p a) (integer_identity (Γ := Γ) m)
  have w := integer_scale D (patchQuotient_integer (Γ := Γ) p (a+k) D X m m)
  ipra_obtain ⟨minus,plus⟩ := cleared_patch_code a k D X m hp
  dsimp only
  ipra_rw [minus,plus] using [subst_integerRect]
  exact .andI (integer_add h (integer_neg w)) (integer_add h w)

theorem cleared_patch_products (p a k D : PTm n)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (RationalBlockTriangular.zeroMat m m) m m) :
    let N := patchMove p a k D X m
    let S := clearPower p a (complement N m) m
    let T := clearPower p a (shear N m) m
    let H := scalarMat (natCode (pw p a * pw p a)) m
    Γ ⊢[PRAAx] matEq (matMul S T m m m) H m m ⋏ matEq (matMul T S m m m) H m m := by
  have inv := square_zero_patch_inverse p a (RationalColumnDenominator.patchFactor p (a+k) D X m m) sq
  exact .andI (clearPower_product p a inv.andE₁) (clearPower_product p a inv.andE₂)

#print axioms cleared_patch_code
#print axioms cleared_patch_integer
#print axioms cleared_patch_products

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
