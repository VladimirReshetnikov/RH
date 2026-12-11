import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrincipalColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrincipalCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCutoffClock

/-! The principal comparison on every rounded vertex needs one
observation stage, at a precision affine in the seed accuracy. The
auxiliary phase and weight clocks are internal to the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalPayment

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDyadicRowTail (cutoff)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open MellinTwistPrincipal (principalName)
open PrimeRemainderPrincipalRealDerivative (meshError)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrincipalRightVaryingMomentName (momentClock)
open PrincipalRightVaryingMomentProduct (phaseClock)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedVaryingEulerCutoffClock (cutoffClock clock_accepts_floor cutoff_clock_valid)
open PrimeWindowTowerPrincipalColumn (principalModel)
open PrimeWindowTowerPrincipalValue (tailCost)
open RHContourPrincipalColumn (cap column)
open RHContourPrincipalCutoff (extra)
open RHContourPrincipalStage (stage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def size (q J m : PTm n) :=
  m+extra+binaryLength (meshError q J)+binaryLength (tailCost (num 3+one+one+one) one)+num 5

def bits (q J m : PTm n) := num 4*size q J m+num 4+m

def stageFloor (q J m : PTm n) := stage q J (bits q J m)

private def mesh (B : PTm n) := num 4*(B*B)*(B*B)

private theorem shell (q J m : PTm n) :
    Γ ⊢[PRAAx] le (tailCost (num 3+one+one+one) one*unit (bits q J m))
      (unit (unit (size q J m))) := by
  let c : PTm n := tailCost (num 3+one+one+one) one
  let k := m+extra+binaryLength (meshError q J)+binaryLength c
  have h : Γ ⊢[PRAAx] le (succ k*num 32) (unit (size q J m)) :=
    le_congr (congrMul (.eqRefl _) (pw_numeral 2 5)) (pw_add two k _).eqSymm
      (mul_le_mul_right (pw two (num 5)) (RationalClosure.succ_le_two_pow k))
  have h' : Γ ⊢[PRAAx] le (binaryLength c+bits q J m) (succ k*num 32) := by
    ipra_le! using [k,c,bits,size]
  exact le_trans (le_congr (.eqRefl _) (pw_add two _ _).eqSymm
    (mul_le_mul_right _ (binary_length_correct c).andE₁)) (unit_monotone (le_trans h' h))

private theorem scale (T m : PTm n) :
    Γ ⊢[PRAAx] le ((mesh (unit T)*(num 4+num 4))*unit m) (two*unit (num 4*T+num 4+m)) := by
  have read : Γ ⊢[PRAAx] unit (num 4*T+num 4+m) ≐
      (unit T*unit T)*(unit T*unit T)*num 16*unit m := by
    dsimp only [unit]
    ipra_pow_eq
  ipra_rw [read]
  ipra_le! using [mesh]

private theorem mesh_paid (B M m : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hM : Γ ⊢[PRAAx] le M B) (hm : Γ ⊢[PRAAx] le (unit m) B) :
    Γ ⊢[PRAAx] le B (mesh B) ⋏ le ((two*B*(one+B))*unit m) (mesh B) ⋏
      le (M*unit m) (mesh B) ⋏ le ((two*(B*B)*(one+B))*unit m) (mesh B) := by
  have h₂ := le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B hB)
  have h₄ := Common.mul_le_mul h₂ h₂
  have h₃ := mul_le_mul_right B h₂
  have hlog := mul_le_mul_left (two*B*(one+B)) hm
  have hdel := mul_le_mul_left (two*(B*B)*(one+B)) hm
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · ipra_le! with [h₂,h₄] using [mesh]
  · ipra_le! with [hlog,h₃,h₄] using [mesh]
  · ipra_le! with [Common.mul_le_mul hM hm,h₄] using [mesh]
  · ipra_le! with [hdel,mul_le_mul_right B h₃] using [mesh]

private def delta (D X B m : PTm n) :=
  (num 34*(D*D)*X+(two*(num 14*(D*D)))*(one+B))*unit m

private theorem delta_paid (D X B m p : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le (delta D X B m) p)
    (h : Γ ⊢[PRAAx] le ((two*(B*B)*(one+B))*unit m) D) :
    Γ ⊢[PRAAx] le ((num 34*(D*D)*X+(two*((B*B)*unit p+num 14*(D*D)))*(one+B))*unit m)
      (two*(D*unit p)) := by
  have early : Γ ⊢[PRAAx] le (delta D X B m) (unit p) :=
    le_trans hp (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow p))
  have paid := Common.mul_le_mul hD early
  exact le_congr (by unfold delta; ipra_ring) (by ipra_ring)
    (Common.add_le_add paid (mul_le_mul_right (unit p) h))

private theorem long (q J i t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (cutoff one t) (length q J i t) := by
  have h : Γ ⊢[PRAAx] le (t*one) (two*(PrincipalPrescribedCofinalComparison.shell q J i+t)) :=
    by ipra_le!
  exact le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul hq (unit_monotone h))


theorem principal (q J L m r b a j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hleft : Γ ⊢[PRAAx] le (two*b) a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*b)) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hm : Γ ⊢[PRAAx] le (num 6) m) (hr : Γ ⊢[PRAAx] le m r)
    (hk : Γ ⊢[PRAAx] le (stageFloor q J m) (succ (reportSplitStage q J L))) :
    Γ ⊢[PRAAx] distanceBounded (principalName q a b j one r)
      (principalModel q J (succ (reportSplitStage q J L)) (centeredVertex J b one a j)) (cap q J)
      (unit m) := by
  let T := size q J m
  let s := bits q J m
  let B := unit T
  let D := mesh B
  let X := cutoff one B
  let p := num 7+phaseFloor q J L B a b j (b*one) b+
    phaseFloor q J L B (a*D+b) (b*D) (j*D) ((b*D)*one) (b*D)+
    delta D X B m+phaseClock m X+momentClock m one zero
  let f := weightFloor q J L p b+weightFloor q J L p (b*D)+
    PrimeRemainderRealWeightStep.weightFloor p b D+momentClock m one zero
  let K := cutoffClock X f p a b j (b*one) b
  have hK := clock_accepts_floor (Γ := Γ) X f p a b j (b*one) b
  have hX := RHContourPrincipalCutoff.paid (Γ := Γ) m T (by ipra_le! using [T,size])
  have hB := unit_positive (Γ := Γ) T
  have hM := le_trans (binary_length_correct (Γ := Γ) (meshError q J)).andE₁
    (unit_monotone (show Γ ⊢[PRAAx] le (binaryLength (meshError q J)) T by ipra_le! using [T,size]))
  have budget := mesh_paid B (meshError q J) m hB hM (unit_monotone (by ipra_le! using [B,T,size]))
  have hD := le_trans hB budget.andE₁
  have high : Γ ⊢[PRAAx] le (num 4*(two*num 8)) (unit m) :=
    le_congr ((pw_numeral 2 6).eqTrans (by ipra_ring)) (.eqRefl _) (unit_monotone hm)
  exact column q J L B K p b a j B D B s m r hq hb hleft h3 (by ipra_le! with [hj]) hL
    hD (by ipra_le! using [p]) (unit_monotone (by ipra_le!)) budget.andE₁
    (by ipra_le! using [s,bits]) hk (shell q J m) (long q J L B hq)
    (by ipra_le! using [p]) (by ipra_le! using [p])
    (le_trans (by ipra_le! using [f]) hK) (le_trans (by ipra_le! using [f]) hK)
    (le_trans (by ipra_le! using [f]) hK) (scale T m)
    (delta_paid D X B m p hD (by ipra_le! using [p]) budget.andE₂.andE₂.andE₂)
    budget.andE₂.andE₁ budget.andE₂.andE₂.andE₁ high hX.andE₁
    (by ipra_le! using [p,X]) (cutoff_clock_valid X f p a b j (b*one) b)
    hr hX.andE₂ (by ipra_le! using [p]) (le_trans (by ipra_le! using [f]) hK)

#print axioms principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalPayment
