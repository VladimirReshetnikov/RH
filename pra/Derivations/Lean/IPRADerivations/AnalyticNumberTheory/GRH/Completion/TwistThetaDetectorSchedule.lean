import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceCount
import IPRADerivations.Foundations.PowerTactics

/-! The theta family extends to exactly `q*D`, with `D` the original
prime search cap. The paid rational threshold yields the marked-count
inequality of the choice schedule at that cap. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open TwistChoiceCount (width widthExponent meanConst primeBound detectorBound schedule_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def timeRoot (q k h : PTm n) : PTm n := q*width q k h
def timeCutoff (q k h : PTm n) : PTm n := pw (timeRoot q k h) k

ipra_subst timeRoot [width, widthExponent, TwistChoiceCount.slack, meanConst, TwistChoiceCount.gammaExponent]
ipra_subst timeCutoff

theorem time_root_positive (q k h : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (timeRoot q k h) := by
  ipra_pos with [hq] using [timeRoot, width]

theorem prime_bound_positive (q k h : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (primeBound q k h) := by
  ipra_pos with [hq] using [primeBound, width]

theorem time_cutoff_square_at_width (q k W : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] pw (q*W) k*pw (q*W) k ≐ q*(pw q (pred (two*k))*pw W (two*k)) := by
  have index := Common.pos_of_one_le (Common.one_le_two_mul k hk)
  ipra_pow_eq with [index]

theorem time_cutoff_square (q k h : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] timeCutoff q k h*timeCutoff q k h ≐ q*primeBound q k h :=
  time_cutoff_square_at_width q k (width q k h) hk

theorem prime_bound_in_family (q k h : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (primeBound q k h) (timeCutoff q k h*timeCutoff q k h) :=
  le_congr (one_mul _) (time_cutoff_square q k h hk).eqSymm (mul_le_mul_right (primeBound q k h) hq)

theorem moment_cost_read (k : PTm n) :
    Γ ⊢[PRAAx] meanConst k ≐ num 36*k*pw (succ (two*k)) two := by
  unfold meanConst
  ipra_pow_eq

/-- Convert the detector moment into a marked-count bound for any positive
width. The same arithmetic applies on successive dyadic windows. -/
theorem paid_marked_at_width (q k W Z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le one k) (hW : Γ ⊢[PRAAx] le one W)
    (charged : Γ ⊢[PRAAx] le ((q*W)*(q*W)*Z)
      (two*q*meanConst k*(pw (q*W) k*pw (q*W) k)*(q*W))) :
    Γ ⊢[PRAAx] le (W*Z) (two*q*meanConst k*(pw q (pred (two*k))*pw W (two*k))) := by
  let D := pw q (pred (two*k))*pw W (two*k)
  let C := meanConst k
  let factor := q*q*W
  have hf : Γ ⊢[PRAAx] le one factor := by ipra_pos with [hq, hW] using [factor]
  have lhs : Γ ⊢[PRAAx] (q*W)*(q*W)*Z ≐ factor*(W*Z) := by
    unfold factor
    ipra_ring
  have rhs : Γ ⊢[PRAAx] two*q*C*(pw (q*W) k*pw (q*W) k)*(q*W) ≐ factor*(two*q*C*D) := by
    have square := time_cutoff_square_at_width (Γ := Γ) q k W hk
    unfold factor C D
    ipra_lc 2*𝔞 q*𝔞 q*𝔞 (meanConst k)*𝔞 W*natEq square
  exact Common.mul_cancel_le hf (le_congr lhs rhs charged)

/-- The computed rational score threshold pays the scheduled count
with a factor of two. The published choice margin has room for three. -/
theorem paid_marked_at_schedule (q k h Z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le one k)
    (charged : Γ ⊢[PRAAx] le (detectorBound q k h*Z)
      (two*q*meanConst k*(timeCutoff q k h*timeCutoff q k h)*timeRoot q k h)) :
    Γ ⊢[PRAAx] le (width q k h*Z) (two*q*meanConst k*primeBound q k h) :=
  paid_marked_at_width q k (width q k h) Z hq hk (by ipra_pos using [width]) charged

theorem schedule_gap_of_scores (q k h P Z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le one k)
    (supply : Γ ⊢[PRAAx] le (primeBound q k h) (num 4*q*k*(q+widthExponent q k h)*P))
    (charged : Γ ⊢[PRAAx] le (detectorBound q k h*Z)
      (two*q*meanConst k*(timeCutoff q k h*timeCutoff q k h)*timeRoot q k h)) :
    Γ ⊢[PRAAx] lt Z P := by
  have paid := paid_marked_at_schedule q k h Z hq hk charged
  apply schedule_gap q k h (primeBound q k h) P Z (prime_bound_positive q k h hq) supply
  exact le_trans paid (by ipra_le!)

#print axioms time_cutoff_square
#print axioms paid_marked_at_width
#print axioms paid_marked_at_schedule
#print axioms schedule_gap_of_scores

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorSchedule
