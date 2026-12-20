import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Complex roots indexed by natural exponents

The exponential formula agrees with powers of the canonical root.
Passing to a multiple of the order scales the index by the same factor.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootObservation

noncomputable def rootValue (h r : ℕ) : ℂ :=
  Complex.exp (((2*Real.pi*(r : ℝ)/(h : ℝ) : ℝ) : ℂ)*Complex.I)

theorem rootValue_eq_pow (h r : ℕ) :
    rootValue h r = (Complex.exp (2 * Real.pi * Complex.I / h))^r := by
  rw [rootValue,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootObservation

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelExponentPacket

open CharacterRootObservation (rootValue)

/-- Scaling the exponent by the ratio of orders preserves its complex phase. -/
theorem rootValue_scale_of_dvd {h H : ℕ} (hpos : 0 < h) (Hpos : 0 < H)
    (hdiv : h ∣ H) (r : ℕ) : rootValue H (r*(H/h)) = rootValue h r := by
  rw [rootValue,rootValue,_root_.mul_div_assoc,_root_.mul_div_assoc,show ((r*(H/h) : ℕ) : ℝ)/(H : ℝ) = (r : ℝ)/(h : ℝ) by
    rw [div_eq_div_iff (by exact_mod_cast Hpos.ne') (by exact_mod_cast hpos.ne'),
      Nat.cast_mul,_root_.mul_assoc,show ((H/h : ℕ) : ℝ)*(h : ℝ) = H by exact_mod_cast Nat.div_mul_cancel hdiv]]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelExponentPacket
