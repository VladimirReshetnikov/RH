import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelGerms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsHorizon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringGuard
import IPRADerivations.Foundations.PowerTactics

/-! The literal degree schedule pays the approximation and product
truncation errors of a real model step at geometric ratio 128. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelClock

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleClock (degreeProgram demand degree_succ halfDegree tail)
open ChartRecentringGuard (tail_closed)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open ScheduleGuardsHorizon (degree_floor degree_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bits (radius A0 AR : PTm n) := binaryLength (radius+(A0*AR+two*(A0+AR)))

def floor (radius A0 AR : PTm n) := num 5*(num 9+two*bits radius A0 AR)

def floorAt (radius A0 AR offset : PTm n) := num 5*(num 7+offset+two*bits radius A0 AR)

private theorem scale_unit (a b e R : PTm n)
    (ha : Γ ⊢[PRAAx] le a (unit b))
    (room : Γ ⊢[PRAAx] le (b+e) R) :
    Γ ⊢[PRAAx] le (a*unit e) (unit R) :=
  le_trans (le_congr (.eqRefl _) (by ipra_pow_eq using [unit]) (mul_le_mul_right _ ha))
    (pw_le_pw_exp Common.one_le_two room)

private theorem double_le_unit (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (two*m) (unit m) := by
  have predEq := (Common.pos_of_one_le hm).eqSymm
  have bound : Γ ⊢[PRAAx] le m (unit (pred m)) :=
    le_congr predEq (.eqRefl _) (RationalClosure.succ_le_two_pow _)
  exact le_congr (.eqRefl _) (by ipra_pow_eq with [predEq] using [unit])
    (mul_le_mul_left two bound)

private theorem product_tail (d X b e l R : PTm n)
    (hx : Γ ⊢[PRAAx] le X (unit b)) (hl : Γ ⊢[PRAAx] le (succ d) (unit l))
    (room : Γ ⊢[PRAAx] le (l+(b+e)) R) :
    Γ ⊢[PRAAx] le (monus (d+d) d*X*unit e) (unit R) := by
  have hd : Γ ⊢[PRAAx] le (monus (d+d) d) (unit l) :=
    le_congr (by ipra_rw [add_monus']) (.eqRefl _) (le_trans (le_succ_self d) hl)
  have term := mul_le_mul_right (unit e) (Common.mul_le_mul hd hx)
  have regroup : Γ ⊢[PRAAx] unit l*unit b*unit e ≐ unit (l+(b+e)) := by ipra_pow_eq using [unit]
  exact le_trans (le_congr (.eqRefl _) regroup term) (pw_le_pw_exp Common.one_le_two room)

/-- Pay the overlap at any precision at most the stage demand plus
the chosen offset. -/
theorem paid_at (cap : PTm 2) (extra : PTm 3) (t k x radius A0 AR e offset : PTm n)
    (he : Γ ⊢[PRAAx] le e (k+offset))
    (pay : Γ ⊢[PRAAx] le (floorAt radius A0 AR offset) k) :
    let d := inst3 degreeProgram t (ap3 (demand cap extra) t k x) x
    let d' := inst3 degreeProgram (succ t) k x
    let b := bits radius A0 AR
    let Q := unit (succ (succ (succ e)+b))
    Γ ⊢[PRAAx] le (two*(A0+AR)) (unit b) ⋏
      (le (radius*Q) (unit (succ d)) ⋏ le (radius*Q) (pw (num 128) (succ d'))) ⋏
      le (monus (d'+d') d'*(A0*AR)*unit (succ (succ (succ e)))) (pw (num 128) (succ d')) ⋏
      le (monus (d+d) d*(A0*AR)*unit (succ (succ (succ e)))) (unit (succ d)) := by
  intro d d' b Q
  let m := halfDegree cap extra t k x
  let j := succ d'
  let s := succ (succ (succ e))
  have budget : Γ ⊢[PRAAx] le (radius+(A0*AR+two*(A0+AR))) (unit b) :=
    (binary_length_correct _).andE₁
  have hbRadius : Γ ⊢[PRAAx] le radius (unit b) := le_trans (le_add_right _ _) budget
  have hbProduct : Γ ⊢[PRAAx] le (A0*AR) (unit b) :=
    le_trans (le_add_right _ _) (le_trans (le_add_left _ _) budget)
  have hbSum : Γ ⊢[PRAAx] le (two*(A0+AR)) (unit b) :=
    le_trans (le_add_left _ _) (le_trans (le_add_left _ _) budget)
  have kmin : Γ ⊢[PRAAx] le (num 5) k := by ipra_le! with [pay] using [floorAt]
  have qroom : Γ ⊢[PRAAx] le (num 7+offset+two*b) j :=
    degree_floor (succ t) k x _ kmin pay
  have upper : Γ ⊢[PRAAx] le k (num 5*j+num 4) := degree_upper (succ t) k x kmin
  have oldDemand : Γ ⊢[PRAAx] succ d ≐ two*m := degree_succ cap extra t k x
  have reserve : Γ ⊢[PRAAx] le (num 3+offset+two*b) k := by ipra_le! with [pay] using [floorAt,b]
  have mroom : Γ ⊢[PRAAx] le (b+(s+b)) m := by
    ipra_le! with [he,reserve,tail_closed (inst2 cap t x) k] using [s,m,halfDegree,tail]
  have hm : Γ ⊢[PRAAx] le one m := by ipra_le! with [mroom] using [s]
  have oldLength : Γ ⊢[PRAAx] le (succ d) (unit m) :=
    le_congr oldDemand.eqSymm (.eqRefl _) (double_le_unit m hm)
  have newLength : Γ ⊢[PRAAx] le (succ d') (unit j) :=
    le_trans (le_succ_self j) (RationalClosure.succ_le_two_pow j)
  have qread : Γ ⊢[PRAAx] Q ≐ unit (s+b) := by ipra_pow_eq using [Q,s,unit]
  have newPower : Γ ⊢[PRAAx] unit (num 7*j) ≐ pw (num 128) j := by ipra_pow_eq using [unit]
  have oldPrecision : Γ ⊢[PRAAx] le (radius*Q) (unit (succ d)) := by
    refine le_congr (congrMul (.eqRefl _) qread.eqSymm) (.eqRefl _) (scale_unit radius b (s+b) (succ d) hbRadius ?_)
    ipra_le! with [mroom,oldDemand]
  have newRoom : Γ ⊢[PRAAx] le (b+(s+b)) (num 6*j) := by
    ipra_le! with [he,qroom,upper] using [s]
  have newPrecision : Γ ⊢[PRAAx] le (radius*Q) (pw (num 128) j) :=
    le_congr (congrMul (.eqRefl _) qread.eqSymm) newPower
      (scale_unit radius b (s+b) (num 7*j) hbRadius (le_trans newRoom (by ipra_le!)))
  have newTail : Γ ⊢[PRAAx] le (monus (d'+d') d'*(A0*AR)*unit s) (pw (num 128) j) :=
    le_congr (.eqRefl _) newPower
      (product_tail d' (A0*AR) b s j _ hbProduct newLength
        (by ipra_le! with [he,qroom,upper] using [s]))
  have oldTail : Γ ⊢[PRAAx] le (monus (d+d) d*(A0*AR)*unit s) (unit (succ d)) :=
    product_tail d (A0*AR) b s m _ hbProduct oldLength
      (by ipra_le! with [mroom,oldDemand])
  exact .andI hbSum (.andI (.andI oldPrecision newPrecision) (.andI newTail oldTail))

/-- One lower bound on the target demand pays the four power guards
of the regularized chart step. The previous degree is the degree at
the scheduled demand, and the next degree is the degree at k. -/
theorem paid (cap : PTm 2) (extra : PTm 3) (t k x radius A0 AR : PTm n)
    (pay : Γ ⊢[PRAAx] le (floor radius A0 AR) k) :
    let d := inst3 degreeProgram t (ap3 (demand cap extra) t k x) x
    let d' := inst3 degreeProgram (succ t) k x
    let e := k+two
    let b := bits radius A0 AR
    let Q := unit (succ (succ (succ e)+b))
    Γ ⊢[PRAAx] le (two*(A0+AR)) (unit b) ⋏
      (le (radius*Q) (unit (succ d)) ⋏ le (radius*Q) (pw (num 128) (succ d'))) ⋏
      le (monus (d'+d') d'*(A0*AR)*unit (succ (succ (succ e)))) (pw (num 128) (succ d')) ⋏
      le (monus (d+d) d*(A0*AR)*unit (succ (succ (succ e)))) (unit (succ d)) := by
  have hp : Γ ⊢[PRAAx] le (floorAt radius A0 AR two) k :=
    le_congr (by unfold floor floorAt; ipra_ring) (.eqRefl _) pay
  exact paid_at cap extra t k x radius A0 AR (k+two) two (le_refl _) hp

#print axioms paid_at
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelClock
