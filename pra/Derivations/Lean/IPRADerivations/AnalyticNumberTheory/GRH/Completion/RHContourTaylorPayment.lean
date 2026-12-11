import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftContinuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinTaylor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRadiusBudget

/-! A stage-independent lower bound on the chosen window cap ensures
that the continuation degree also pays for the Mellin Taylor expansion.
Both the cutoff logarithm and the requested Taylor accuracy may grow
linearly with the seed precision and the logarithm of the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTaylorPayment

open_ipra
open LeanProofs.IPRA.Analysis
open AgreementChainModel (modelCap modelRadius)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalExponentialTail (last_successor)
open RHContourContinuation (L)
open RHContourMellinTaylor (order radius)
open RHContourShiftContinuation (degree seedPrecision)
open RHContourSweepBudget (turns)
open RHContourSweepOrder (height exponent)
open RHContourTubeContinuation (T)
open RHContourWindow (Window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charge (M A : PTm n) := succ M*(A+num 10)
def margin (M A Z : PTm n) := binaryLength (charge M A)+Z+num 3

ipra_subst charge
ipra_subst margin

/-- The first half of the height pays the static multiplier and the
propagation factor. The second half absorbs the remaining linear term. -/
theorem absorb (M A Z p e : PTm n) (he : Γ ⊢[PRAAx] le (two*margin M A Z) e)
    (hp : Γ ⊢[PRAAx] le p ((num 3*e+num 5)*unit Z)) :
    Γ ⊢[PRAAx] le (charge M A*(p+e+one)) (unit e) := by
  let c := charge M A
  let a := margin M A Z
  let s := monus e a
  have ha : Γ ⊢[PRAAx] le a e := le_trans (by ipra_le!) he
  have eq := eq_add_of_le ha
  have hs : Γ ⊢[PRAAx] le e (two*s) := by ipra_le! with [he,eq] using [s,a]
  have hu : Γ ⊢[PRAAx] le (p+e+one) ((num 4*e+num 6)*unit Z) := by
    ipra_le! with [hp,mul_le_mul_left (e+one) (unit_positive (Γ := Γ) Z)]
  have h8 : Γ ⊢[PRAAx] le (num 4*e+num 6) (num 8*unit s) :=
    le_trans (by ipra_le! with [hs]) (mul_le_mul_left (num 8) (RationalClosure.succ_le_two_pow s))
  have h : Γ ⊢[PRAAx] le (p+e+one) ((num 8*unit s)*unit Z) :=
    le_trans hu (mul_le_mul_right _ h8)
  have split : Γ ⊢[PRAAx] unit e ≐ unit (binaryLength c)*((num 8*unit s)*unit Z) := by
    refine (congrAp2 powF eq (.eqRefl two)).eqTrans ((pw_add two a s).eqTrans ?_)
    have ea : Γ ⊢[PRAAx] unit a ≐ (unit (binaryLength c)*unit Z)*num 8 :=
      (pw_add two _ _).eqTrans (congrMul (pw_add two _ _) (pw_numeral 2 3))
    exact (congrMul ea (.eqRefl _)).eqTrans (by unfold unit; ipra_ring)
  exact le_congr (.eqRefl _) split.eqSymm (Common.mul_le_mul (binary_length_correct _).andE₁ h)

/-- A Taylor radius and accuracy bounded by `2^e` cost at most
`8·2^(2e)` coefficients. -/
theorem quadratic (M l m e : PTm n) (hr : Γ ⊢[PRAAx] le (radius M l) (unit e))
    (hm : Γ ⊢[PRAAx] le m (unit e)) :
    Γ ⊢[PRAAx] le (order M l m) (unit (exponent e)) := by
  let u := unit e
  have one := unit_positive (Γ := Γ) e
  have sq := Common.mul_le_mul hr hr
  have h := last_successor (Γ := Γ) (radius M l) m
  have eq : Γ ⊢[PRAAx] unit (exponent e) ≐ num 8*(u*u) := by
    refine (congrAp2 powF (show Γ ⊢[PRAAx] exponent e ≐ num 3+(e+e) by
      unfold exponent; ipra_ring) (.eqRefl _)).eqTrans ?_
    exact (pw_add two _ _).eqTrans (congrMul (pw_numeral 2 3) (pw_add two _ _))
  refine le_congr (.eqRefl _) eq.eqSymm ?_
  ipra_le! with [hr,hm,sq,one,mul_le_mul_left u one,h]
    using [order,GaussianRationalExponentialTail.cutoff,ExponentialTail.Nt,u]

def level (w : Window n) (B : PTm n) :=
  height (B+modelCap w.Ru w.Rt one w.S w.Bc (L w)) (binaryLength (modelRadius w.Ru w.Rt w.S w.Bc))
    (succ (T w)) (RHContourSweepExit.bits w.D)

def floor (M A t : PTm n) := unit (two*margin M A (num 9*turns (succ t)))
ipra_subst floor [turns]

def scale (w : Window n) (B : PTm n) := seedPrecision w B+level w B+one

theorem pays (w : Window n) (B M A l m : PTm n)
    (hc : Γ ⊢[PRAAx] le (floor M A (T w)) B)
    (hl : Γ ⊢[PRAAx] le l (A*scale w B)) (hm : Γ ⊢[PRAAx] le m (A*scale w B)) :
    Γ ⊢[PRAAx] le (order M l m) (degree w B) := by
  let Z := num 9*turns (succ (T w))
  let e := level w B
  let P := scale w B
  have hg := RetainedReportRadiusBudget.binary_length_ge_of_unit _ _ (le_trans hc
    (le_add_right B (modelCap w.Ru w.Rt one w.S w.Bc (L w))))
  have he : Γ ⊢[PRAAx] le (two*margin M A Z) e := by
    unfold e level height
    exact le_trans hg (by ipra_le!)
  have h : Γ ⊢[PRAAx] le (charge M A*P) (unit e) :=
    absorb M A Z (seedPrecision w B) e he
      (RHContourShiftOrder.precision w.Ru w.Rt w.S w.Bc (L w) B (T w) w.D)
  refine quadratic M l m e (le_trans ?_ h) (le_trans hm (le_trans ?_ h))
  · have pos : Γ ⊢[PRAAx] le one P := le_add_left _ _
    ipra_le! with [mul_le_mul_left M hl,mul_le_mul_left M pos] using [radius,charge]
  · ipra_le! using [charge]

#print axioms absorb
#print axioms quadratic
#print axioms pays

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTaylorPayment
