import IPRADerivations.Combinatorics.WeightedTests.SpreadFourthSum

/-! # Fourth-power comparisons for three gain estimates

Each case combines the two square bounds with its gain inequality.
In the growing case the powers of two stay in the denominator of
the gain until the sixth-power ratio absorbs them. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {b m j J P Y d V W X Z G H D C e v i M : PTm n}
variable (hb : Γ ⊢[PRAAx] le two b)
  (labels : Γ ⊢[PRAAx] le (pw J (num 4)) (pw b m))
  (ref : Γ ⊢[PRAAx] le Y (d * V)) (weight : Γ ⊢[PRAAx] le W (X * Z))
  (hx : Γ ⊢[PRAAx] le (P * G * (X * X)) (pw b m * D))
  (hz : Γ ⊢[PRAAx] le (P * H * (Z * Z)) (pw b m * D))

include hb labels ref weight hx hz

theorem same_case (hj : Γ ⊢[PRAAx] le j one) (he : Γ ⊢[PRAAx] le one e)
    (h : Γ ⊢[PRAAx] le (v * D) C) (gain : Γ ⊢[PRAAx] le (d * e * (d * e)) (G * H)) :
    Γ ⊢[PRAAx] le (scale (pw b m) j P Y * pw (J * (e * v) * W) (num 4))
      (pw (pw b m * pw b m * C * V) (num 4)) :=
  fourth_rate labels he ref (product_le_of_squares weight gain hx hz)
    (budget_same e (pw_one_le (le_trans Common.one_le_two hb) m) hj h)

theorem low_case (hj : Γ ⊢[PRAAx] j ≐ zero)
    (h : Γ ⊢[PRAAx] le (pw (pw b m) (num 4) * D) C)
    (gain : Γ ⊢[PRAAx] le (d * d) (G * H)) :
    Γ ⊢[PRAAx] le (scale (pw b m) j P Y * pw (J * pw b m * W) (num 4))
      (pw (C * V) (num 4)) := by
  have g : Γ ⊢[PRAAx] le (d * one * (d * one)) (G * H) :=
    le_congr (by ipra_ring) (.eqRefl _) gain
  exact fourth_rate labels (le_refl one) ref (product_le_of_squares weight g hx hz)
    (budget_low (pw_one_le (le_trans Common.one_le_two hb) m) hj h)

theorem growing_case (hM : Γ ⊢[PRAAx] le (b * b) M)
    (hr : Γ ⊢[PRAAx] le (pw (pw b (num 6)) m * D) (pw M m * C))
    (hi : Γ ⊢[PRAAx] le one i) (hj : Γ ⊢[PRAAx] le j (i + one))
    (gain : Γ ⊢[PRAAx] le (d * pw (pw M m) i * (d * pw (pw M m) i))
      (pw (pw two m) i * pw (pw two m) i * (G * H))) :
    Γ ⊢[PRAAx] le (scale (pw b m) j P Y * pw (J * pw b m * W) (num 4))
      (pw (C * V) (num 4)) := by
  have pos := le_trans Common.one_le_two hb
  have hp := le_trans (Common.one_le_mul _ _ pos pos) hM
  exact fourth_rate labels (pw_one_le (pw_one_le hp m) i) ref
    (product_le_scaled weight gain hx hz) (budget_ratio hb hM hr hi hj)

#print axioms same_case
#print axioms low_case
#print axioms growing_case

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
