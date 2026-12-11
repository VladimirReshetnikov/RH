import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarePairBox

/-! Every address in the square factor box has positive factor
coordinates bounded by the radix and scale either one or two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairBoxBounds

open_ipra
open TwistSquarePairBox (boxSize scaleAt commonAt leftAt rightAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem box_coordinates (N j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N)) :
    let B := two*N
    let s := scaleAt B j
    let g := commonAt B j
    let u := leftAt B j
    let v := rightAt B j
    Γ ⊢[PRAAx] (s ≐ one ⋎ s ≐ two) ⋏
      le one g ⋏ le g B ⋏ le one u ⋏ le u B ⋏ le one v ⋏ le v B := by
  intro B s g u v
  let q₁ := quo j B
  let q₂ := quo q₁ B
  let q₃ := quo q₂ B
  have hB := Common.pos_of_one_le (Common.one_le_two_mul N hN)
  have first : Γ ⊢[PRAAx] lt q₁ ((two*B)*B) :=
    Division.quo_lt_of_lt_mul hB (lt_congr (.eqRefl _) (mul_comm ((two*B)*B) B) hj)
  have second : Γ ⊢[PRAAx] lt q₂ (two*B) :=
    Division.quo_lt_of_lt_mul hB (lt_congr (.eqRefl _) (mul_comm (two*B) B) first)
  have third : Γ ⊢[PRAAx] lt q₃ two :=
    Division.quo_lt_of_lt_mul hB (lt_congr (.eqRefl _) (mul_comm two B) second)
  have scale : Γ ⊢[PRAAx] (s ≐ one ⋎ s ≐ two) := by
    ipra_cases (zero_or_succ q₃) as [lower, upper] with [third]
    · exact .orI₁ (congrSucc lower)
    · have small := Order.le_of_lt_succ (lt_congr upper (.eqRefl _) third)
      have last := Order.le_of_lt_succ small
      exact .orI₂ (congrSucc (upper.eqTrans (congrSucc (le_antisymm last (zero_le _)))))
  exact .andI scale (.andI (Common.one_le_succ _) (.andI (div_mod_at (x := q₂) hB).andE₂
    (.andI (Common.one_le_succ _) (.andI (div_mod_at (x := q₁) hB).andE₂
      (.andI (Common.one_le_succ _) (div_mod_at (x := j) hB).andE₂)))))

#print axioms box_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairBoxBounds
