import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthAnnulus
import IPRADerivations.Core.OrderTactics

/-! One table margin suffices for all the widths in a finite detector
schedule. The final width fixes the denominator for the common test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFixedMargin

open_ipra
open TwistChoiceCount (detectorBound detector_guard gammaExponent marginDen width)
open TwistThetaWidthAnnulus (widthAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original table margin denominator at the given detector width. -/
def marginAtWidth (q W h : PTm n) : PTm n :=
  num 4*(pw two (two*q+gammaExponent h+one)*((q*W)*(q*W)+num 3))

ipra_subst marginAtWidth [gammaExponent]

theorem margin_at_schedule (q k h : PTm n) : marginAtWidth q (width q k h) h = marginDen q k h :=
  rfl

theorem margin_positive (q W h : PTm n) : Γ ⊢[PRAAx] le one (marginAtWidth q W h) := by
  ipra_pos using [marginAtWidth]

theorem threshold_mono (q V W : PTm n) (hVW : Γ ⊢[PRAAx] le V W) :
    Γ ⊢[PRAAx] le ((q*V)*(q*V)) ((q*W)*(q*W)) := by
  have root := mul_le_mul_left q hVW
  exact Common.mul_le_mul root root

theorem margin_mono (q V W h : PTm n) (hVW : Γ ⊢[PRAAx] le V W) :
    Γ ⊢[PRAAx] le (marginAtWidth q V h) (marginAtWidth q W h) := by
  unfold marginAtWidth
  have square := threshold_mono q V W hVW
  ipra_le! with [square]

theorem shell_margin_le (q W h j H : PTm n) (hj : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] le (marginAtWidth q (widthAt W (succ j)) h) (marginAtWidth q (widthAt W H) h) :=
  margin_mono q _ _ h (mul_le_mul_left W (pw_le_pw_exp Common.one_le_two hj))

/-- The Gamma threshold chosen at the starting width is also paid at
every larger width used in the reciprocal-prime argument. -/
theorem detector_guard_of_width (q k h V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le (width q k h) V) :
    Γ ⊢[PRAAx] le (num 50*pw two (two*gammaExponent h)) ((q*V)*(q*V)) :=
  le_trans (detector_guard q k h hq)
    (show Γ ⊢[PRAAx] le (detectorBound q k h) ((q*V)*(q*V)) from threshold_mono q (width q k h) V hV)

#print axioms margin_positive
#print axioms shell_margin_le
#print axioms detector_guard_of_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFixedMargin
