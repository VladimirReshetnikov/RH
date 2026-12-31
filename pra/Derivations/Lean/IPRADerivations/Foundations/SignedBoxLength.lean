import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.Core.OrderTactics

/-! A signed box with radius at most x^e has width at most x^(e+1)
for x ≥ 3, so x(e+1) bits suffice to index it. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.DyadicSize

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder (binary_length_le_of_le_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b x e : PTm n}

theorem signed_box_length (hx : Γ ⊢[PRAAx] le (num 3) x) (hb : Γ ⊢[PRAAx] le b (pw x e)) :
    Γ ⊢[PRAAx] le (binaryLength (succ (b+b))) (x*succ e) := by
  have hp := pw_one_le (le_trans (by ipra_pos) hx) e
  have width : Γ ⊢[PRAAx] le (succ (b+b)) (pw x (succ e)) := by
    refine le_trans ?_ (le_congr (.eqRefl _) (pw_succ x e).eqSymm (mul_le_mul_left _ hx))
    ipra_le! with [hb,hp]
  exact binary_length_le_of_le_pow _ _ (le_trans width
    (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw _ (DyadicGain.amplitude_absorb x))))

#print axioms signed_box_length

end LeanProofs.IPRA.Foundations.DyadicSize
