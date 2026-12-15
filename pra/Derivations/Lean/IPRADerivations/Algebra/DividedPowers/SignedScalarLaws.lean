import IPRADerivations.Algebra.DividedPowers.SignedScalar

/-! # Arithmetic of signed inputs under the scalar embedding

Use the ring of constant tables of length one. The scalar images
and the results of their operations are fixed by the unit, so the
ring equalities give equality of the actual coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable [Coefficients] [ModularCoefficients]

theorem pair_image_zero (q F R S : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] pairImage q F R S (pairT zero zero) ≐ coeffZero q F :=
  (pair_image_nat _ _ _ _ _).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ hq (rem_zero _))

omit [ModularCoefficients] in
theorem pair_image_one (q F R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] pairImage q F R S (pairT one zero) ≐ coeffUnit q F R S :=
  (pair_image_nat _ _ _ _ _).eqTrans (coeff_unit_one _ _ _ _ hq hF hR)

theorem pair_image_plus (q F R S a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let L := pairImage q F R S
    Γ ⊢[PRAAx] L (pairPlus a b) ≐ coeffAdd q F (L a) (L b) := by
  let c : TableContext Γ := ⟨q,F,R,S,one,hq,hF,hR⟩
  refine (pair_image_fixed c _).eq_of_constant
    ((pair_image_fixed c a).add (pair_image_fixed c b)) (le_refl one) ?_
  unfold pairPlus
  rw [pair_image_value,constant_table_add,pair_image_difference,pair_image_difference,
    scalar_plus,scalar_plus]
  ring

theorem pair_image_times (q F R S a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let L := pairImage q F R S
    Γ ⊢[PRAAx] L (pairTimes a b) ≐ coeffMul q F R S (L a) (L b) := by
  let c : TableContext Γ := ⟨q,F,R,S,one,hq,hF,hR⟩
  refine (pair_image_fixed c _).eq_of_constant
    ((pair_image_fixed c a).mul (pairImage q F R S b)) (le_refl one) ?_
  unfold pairTimes
  rw [pair_image_value,constant_table_mul,pair_image_difference,pair_image_difference]
  simp only [scalar_plus,scalar_times]
  ring

theorem pair_image_scale (q F R S m a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let L := pairImage q F R S
    Γ ⊢[PRAAx] L (pairScale m a) ≐ coeffScale q F m (L a) := by
  let c : TableContext Γ := ⟨q,F,R,S,one,hq,hF,hR⟩
  refine (pair_image_fixed c _).eq_of_constant
    ((pair_image_fixed c a).scale m) (le_refl one) ?_
  unfold pairScale
  rw [pair_image_value,constant_table_scale,pair_image_difference,scalar_times,scalar_times]
  ring

theorem pair_image_flip (q F R S a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let L := pairImage q F R S
    Γ ⊢[PRAAx] L (pairFlip a) ≐ coeffScale q F (pred q) (L a) := by
  let c : TableContext Γ := ⟨q,F,R,S,one,hq,hF,hR⟩
  refine (pair_image_fixed c _).eq_of_constant
    ((pair_image_fixed c a).scale (pred q)) (le_refl one) ?_
  unfold pairFlip
  rw [pair_image_value,constant_table_scale,pair_image_difference]
  change _ = tableScalar c (pred c.q) * _
  rw [table_scalar_neg_one]
  ring

#print axioms pair_image_zero
#print axioms pair_image_one
#print axioms pair_image_plus
#print axioms pair_image_times
#print axioms pair_image_scale
#print axioms pair_image_flip

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
