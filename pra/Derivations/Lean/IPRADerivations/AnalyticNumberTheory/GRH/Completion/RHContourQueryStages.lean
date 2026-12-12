import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinTablePayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrincipalPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryPrecision

/-! The uniform character comparison stage increases by two for
each additional digit requested from a Mellin sample. The prescribed
principal observation grows by five. A fixed reserve therefore pays
all observations at the ordinary split, before any grid is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryStages

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open RHContourPrincipalPayment (stageFloor)
open RHContourQueryPrecision (digits overhead)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock)
open RHContourMellinStageStability (bits stage)
open RHContourMellinTablePayment (comparisonBits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threshold (q Q J m : PTm n) := stage (succ (comparisonBits q m)) Q J

theorem affine (q Q J t p : PTm n) :
    Γ ⊢[PRAAx] threshold q Q J (t+p) ≐ threshold q Q J t+two*p := by
  let u := bits (succ (comparisonBits q (t+p))) Q J
  let v := bits (succ (comparisonBits q t)) Q J
  let D := magnitude Q J*outerNumerator J*outerNumerator J*outerNumerator J
  let cost (z : PTm n) := clock (succ z+binaryLength (D+D)+succ z+num 2)
  change Γ ⊢[PRAAx] cost u ≐ cost v + two*p
  dsimp only [cost,clock,u,v,bits,comparisonBits]
  ipra_ring


theorem principal (q J t p : PTm n) :
    Γ ⊢[PRAAx] stageFloor q J (t+p) ≐ stageFloor q J t+num 5*p := by
  unfold stageFloor RHContourPrincipalStage.stage RHContourPrincipalPayment.bits
    RHContourPrincipalPayment.size
  ipra_ring

def budget (q d J m : PTm n) :=
  num 550 + m + threshold q q J m + threshold q (q*d) J m + stageFloor q J m

def reserve (q d J H f A T : PTm n) := budget q d J (overhead J H f A T)+num 10

theorem linear (q d J t p : PTm n) :
    Γ ⊢[PRAAx] budget q d J (t+p) ≐ budget q d J t+num 10*p := by
  unfold budget
  ipra_rw [affine q q J t p,affine q (q*d) J t p,principal q J t p]
  ipra_ring

def guards (q d J k L m : PTm n) : Fm PTm n :=
  let s := succ (reportSplitStage q J L)
  le (num 550) k ⋏ le (num 8) L ⋏ le (num 6) m ⋏ le m (succ k) ⋏ le m s ⋏
    le (threshold q q J m) (succ k) ⋏ le (threshold q (q*d) J m) (succ k) ⋏
    le (stageFloor q J m) s

open private cost hi lo from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrincipalCutoff

ipra_subst RHContourPrincipalCutoff.extra [cost,hi,lo]
ipra_subst threshold [stage,bits,comparisonBits,RHContourMellinStageStability.budget]
ipra_subst RHContourPrincipalPayment.stageFloor [RHContourPrincipalStage.stage,
  RHContourPrincipalPayment.bits,RHContourPrincipalPayment.size,
  PrimeRemainderPrincipalRealDerivative.meshError,PrincipalRightUniformDerivative.derivativeCap,
  PrincipalRightUniformDerivative.outerNumerator,PrincipalRightUniformDerivative.innerNumerator,
  PrimeWindowTowerPrincipalValue.tailCost,PrincipalPrescribedCofinalComparison.cost]
ipra_subst guards
ipra_subst budget
ipra_subst reserve

theorem paid_at (q d J m k : PTm n)
    (h : Γ ⊢[PRAAx] le (budget q d J m) k)
    (hL : Γ ⊢[PRAAx] le k (prescribedStage q J (unit k)))
    (large : Γ ⊢[PRAAx] le (num 6) m) :
    Γ ⊢[PRAAx] guards q d J k (unit k) m := by
  have low : Γ ⊢[PRAAx] le (num 550) k := le_trans
    (le_trans (le_trans (le_add_right _ _) (le_add_right _ _))
      (le_trans (le_add_right _ _) (le_add_right _ _))) h
  have pos : Γ ⊢[PRAAx] le one k := le_trans (Common.one_le_succ _) low
  have s : Γ ⊢[PRAAx] le k (succ (reportSplitStage q J (unit k))) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (le_trans pos hL)) hL
  have high : Γ ⊢[PRAAx] le (num 8) (unit k) :=
    le_trans (le_trans (by ipra_le!) low) (le_trans (le_succ_self k) (RationalClosure.succ_le_two_pow k))
  have hm : Γ ⊢[PRAAx] le m k := le_trans (by ipra_le! using [budget]) h
  have right := le_trans h (le_succ_self k)
  unfold guards
  ipra_split!
  · exact low
  · exact high
  · exact large
  · exact le_trans hm (le_succ_self k)
  · exact le_trans hm s
  · exact le_trans (by ipra_le! using [budget]) right
  · exact le_trans (by ipra_le! using [budget]) right
  · exact le_trans (le_add_left _ _) (le_trans h s)

theorem paid (q d J H f A T p k : PTm n)
    (hk : Γ ⊢[PRAAx] le (succ (reserve q d J H f A T)*succ p) k)
    (hL : Γ ⊢[PRAAx] le k (prescribedStage q J (unit k))) :
    Γ ⊢[PRAAx] guards q d J k (unit k) (digits J H f A T p) := by
  let t := overhead J H f A T
  let m := digits J H f A T p
  have h : Γ ⊢[PRAAx] le (budget q d J m) k :=
    le_trans (le_congr (linear q d J t p).eqSymm (.eqRefl _)
      (by ipra_le! using [reserve,t])) hk
  exact paid_at q d J m k h hL (RHContourQueryPrecision.large _ _ _ _ _ _)

#print axioms affine
#print axioms principal
#print axioms linear
#print axioms paid_at
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryStages
