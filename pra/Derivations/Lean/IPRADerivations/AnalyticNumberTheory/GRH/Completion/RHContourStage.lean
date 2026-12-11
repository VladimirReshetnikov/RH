import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListLengths

/-! Choose a split stage before constructing the roots. For a bound
Q·2^a on their total number, the contour seed costs only linearly
many digits in a. This pays an arbitrary extra factor on those digits
at a common split stage, with principal report length 2^(2^a). -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open AgreementChainModel (modelCap modelRadius)
open FarRightSums (untwistedRoots twistedRoots)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open RHContourListLengths (slope all_roots)
open RHContourShiftOrder (order digits precision)
open RHContourSweepBudget (cost turns)
open RHContourSweepExit (bits)
open RHContourSweepOrder (height)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mass (Q F A L B : PTm n) := B+L+(Q+A)*(num 3*F)
def overhead (Q F A L B T D : PTm n) :=
  let l := binaryLength (mass Q F A L B)
  bits D+l+num 7+l+num 9*turns (succ T)
def index (e C R : PTm n) :=
  let b := e+R+num 32
  (b+b)+R+C
def stage (Q F A L B T D R : PTm n) :=
  unit (index (overhead Q F A L B T D) (num 9*turns (succ T)) (succ R))

ipra_subst mass
ipra_subst overhead [turns]
ipra_subst index
ipra_subst stage [turns]

theorem logs (Ru Rt Q F A L B a : PTm n)
    (h : Γ ⊢[PRAAx] le (length Ru+length Rt) (Q*unit a)) :
    let l := binaryLength (mass Q F A L B)
    Γ ⊢[PRAAx] le (binaryLength (B+modelCap Ru Rt one F A L)) (l+a) ⋏
      le (binaryLength (modelRadius Ru Rt F A)) (l+a) := by
  intro l
  have pos := unit_positive (Γ := Γ) a
  have big : Γ ⊢[PRAAx] le (mass Q F A L B*unit a) (unit (l+a)) :=
    le_congr (.eqRefl _) (pw_add two l a).eqSymm (mul_le_mul_right _ (binary_length_correct _).andE₁)
  have extra := mul_le_mul_left (B+L) pos
  have more := mul_le_mul_left (A*F) pos
  have lists := mul_le_mul_right F h
  exact .andI (binary_length_le_of_unit _ _ (le_trans
      (by ipra_le! with [extra,more,lists] using [mass,modelCap]) big))
    (binary_length_le_of_unit _ _ (le_trans
      (by ipra_le! with [more,lists] using [mass,modelRadius]) big))

theorem digits_bound (Ru Rt Q F A L B T D a : PTm n)
    (h : Γ ⊢[PRAAx] le (length Ru+length Rt) (Q*unit a)) :
    let N := order Ru Rt F A L B T D+(one+one)
    let e := overhead Q F A L B T D
    Γ ⊢[PRAAx] le (digits Ru Rt F A L B N T D) ((num 3*e+num 6*a+num 5)*cost (turns (succ T))) := by
  intro N e
  ipra_rcases logs Ru Rt Q F A L B a h as ⟨hm,hr⟩
  refine le_trans (precision _ _ _ _ _ _ _ _) (mul_le_mul_right _ ?_)
  ipra_le! with [hm,hr] using [height,e,overhead]

theorem absorb (e C R p : PTm n) (hc : Γ ⊢[PRAAx] le C e) :
    let a := index e C R
    (Γ ⊢[PRAAx] le p ((num 3*e+num 6*a+num 5)*unit C)) →
    (Γ ⊢[PRAAx] le (R*succ p) (unit a)) := by
  intro a hp
  let b := e+R+num 32
  have square : Γ ⊢[PRAAx] le (num 3*e+num 6*a+num 6) (unit (b+b)) := by
    have hb : Γ ⊢[PRAAx] le (num 32) b := le_add_left _ _
    have grow := RationalClosure.succ_le_two_pow (Γ := Γ) b
    refine le_congr (.eqRefl _) (pw_add two b b).eqSymm (le_trans ?_ (Common.mul_le_mul grow grow))
    ipra_le! with [hc,mul_le_mul_left b hb] using [a,index,b]
  have rounded : Γ ⊢[PRAAx] le (succ p) (unit (b+b)*unit C) :=
    le_trans (by ipra_le! with [hp,unit_positive (Γ := Γ) C]) (mul_le_mul_right _ square)
  have first := le_trans (le_succ_self R) (RationalClosure.succ_le_two_pow (Γ := Γ) R)
  have eq : Γ ⊢[PRAAx] unit a ≐ unit R*(unit (b+b)*unit C) :=
    (pw_add two (b+b+R) C).eqTrans ((congrMul (pw_add two (b+b) R) (.eqRefl _)).eqTrans (by unfold unit; ipra_ring))
  exact le_congr (.eqRefl _) eq.eqSymm (Common.mul_le_mul first rounded)

theorem pays (Ru Rt Q F A L B T D R : PTm n)
    (h : Γ ⊢[PRAAx] le (length Ru+length Rt) (Q*stage Q F A L B T D R)) :
    let N := order Ru Rt F A L B T D+(one+one)
    Γ ⊢[PRAAx] le (succ R*succ (digits Ru Rt F A L B N T D)) (stage Q F A L B T D R) :=
  absorb (overhead Q F A L B T D) (num 9*turns (succ T)) (succ R) _ (le_add_left _ _)
    (digits_bound Ru Rt Q F A L B T D _ h)

theorem both_lists (q d J F A L B T D R : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let k := stage (slope q d J) F A L B T D R
    let Ru := append (untwistedRoots q J k) (principalRoots q J (unit k))
    let Rt := twistedRoots q d J k
    let N := order Ru Rt F A L B T D+(one+one)
    Γ ⊢[PRAAx] le (succ R*succ (digits Ru Rt F A L B N T D)) k := by
  intro k Ru Rt N
  exact pays Ru Rt (slope q d J) F A L B T D R (all_roots q d J k hq (unit_positive _))

#print axioms logs
#print axioms digits_bound
#print axioms absorb
#print axioms both_lists

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourStage
