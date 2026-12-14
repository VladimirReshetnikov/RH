import IPRADerivations.Algebra.DividedPowers.DescendedSepticMap

/-! # Frobenius in the degree-seven chart

After reduction modulo α = 2w − 1 the denominator is one, and
the velocity multiplier is the cube of the square of the velocity.
These identities also hold over nonreduced coefficient rings. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

variable {R : Type*} [CommRing R]

theorem descended_residue (a w x : R) (h7 : (7 : R) = 0) (hw : 2*w - 1 = 0)
    (ha : a^2 = 6 + 3*w) :
    descendedA w x = x^7 ∧ descendedB w x = 1 ∧ descendedP w x = 1 ∧
      descendedC w x = H a x ^ 3 := by
  have e : w = 4 := by linear_combination 4 * hw - w * h7
  have h : a^2 = 4 := by rw [ha,e]; linear_combination 2 * h7
  rw [e]
  unfold descendedA descendedB descendedP descendedC H
  rw [h]
  clear hw ha h e
  exact ⟨by grind, by grind, by grind, by grind⟩

theorem descended_frobenius (a w x y : R) (h7 : (7 : R) = 0) (hw : 2*w - 1 = 0)
    (ha : a^2 = 6 + 3*w) (curve : y^2 + a*x*y = x + x^3) :
    descendedA w x = x^7 ∧ descendedB w x = 1 ∧
      descendedC w x * (2*y + a*x) = 2*y^7 + a*x^7 := by
  obtain ⟨hx,hb,_,hc⟩ := descended_residue a w x h7 hw ha
  refine ⟨hx,hb,?_⟩
  have h : H a x = (2*y + a*x)^2 := by unfold H; linear_combination -4 * curve
  rw [hc,h, ← pow_mul, ← pow_succ]
  have e : w = 4 := by linear_combination 4 * hw - w * h7
  have h2 : a^2 = 4 := by rw [ha,e]; linear_combination 2 * h7
  clear hx hb hc h curve e hw ha
  grind

#print axioms descended_residue
#print axioms descended_frobenius

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
