import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassNecessary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassTransfer

/-! # Scalar consequence of the class-one test

For any nonnegative column price satisfying the test and any admissible
rank fraction, the original signed near and far amounts differ by at most
three halves of the loss unit in the required direction. No matrix,
field or determinant assumptions enter this implication. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassNecessary

open_ipra
open NearRowsCofinal (cutoffCoordinate scalarAtCutoff)
open PrimeRemainderAdmissibleMultiple (weight_base_window)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalGainArchActualPrice (meshFloor)
open TerminalGainArchCofinal (level)
open TerminalGainArchSharedClock (horizonFloorAt)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (left right loss rankFraction)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (rankFactor completionCost completion_budget)
open TerminalRateAccount (schedule demand classTest)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

private theorem fraction (N base r v : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 7) N) (hb : Γ ⊢[PRAAx] le one base)
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] le (rankFactor N base*v) ((rankFactor N base+one)*r)) :
    Γ ⊢[PRAAx] le (num 32*v) (num 33*r) := by
  let k := rankFactor N base
  have wide : Γ ⊢[PRAAx] le (num 32) (rankFactor N base) := by
    have hn := Common.mul_le_mul (Common.mul_le_mul hN hN) hb
    ipra_le! with [hn] using [rankFactor]
  have fit : Γ ⊢[PRAAx] le (k*monus v r) r := by
    ipra_le! with [rank,congrMul (.eqRefl k) (eq_add_of_le hrv)] using [k]
  ipra_le! with [fit,mul_le_mul_right (monus v r) wide,eq_add_of_le hrv] using [k]

private theorem settle (r v ℓ w A T W : PTm 1)
    (hr : Γ ⊢[PRAAx] le one r)
    (frac : Γ ⊢[PRAAx] le (num 32*v) (num 33*r))
    (cap : Γ ⊢[PRAAx] le A (v*ℓ)) (budget : Γ ⊢[PRAAx] le (num 100*ℓ) w)
    (price : Γ ⊢[PRAAx] le (num 3*r*T) (num 3*r*W+num 3*charges r v ℓ w A+r*w)) :
    Γ ⊢[PRAAx] le (two*T) (two*W+num 3*w) := by
  have small : Γ ⊢[PRAAx] le (two*(num 3*charges r v ℓ w A+r*w)) (num 9*r*w) := by
    apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 31))
    unfold charges
    ipra_le 192*sl cap + 12*𝔞 ℓ*sl frac + 6*𝔞 w*sl frac + 10*𝔞 r*sl budget +
      28*𝔞 (r*ℓ) + 16*𝔞 (r*w)
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_succ two) hr)
  ipra_le! with [price,small]

theorem scalar_of_class (s : Inputs) (t B D r v : PTm 1) (z : Chart) (b : ZT 1)
    (modulus : s.leftModulus = num 18480) (oneRight : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (hb : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b)
    (h : Γ ⊢[PRAAx] classTest s t B D r v z b) :
    let x := cutoffCoordinate
    Γ ⊢[PRAAx] le (two*left s x t B) (two*right s x t B+num 3*loss s x t B) := by
  intro x
  let p := level s x t D
  let o := data s x t B p
  let K := denominator s x t B
  let a := schedule s x t B p D r z
  let ℓ := TerminalAmountReserve.level s x t B
  let w := loss s x t B
  let A := completionCost o.far o.base ℓ r v
  let c := succ (demand z o r K)
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have far := far_cutoff_guards s x t sources.andE₁ sources.andE₂ places
  have win := weight_base_window o.conductor o.far far.andE₂.andE₁
    (le_trans Common.one_le_two far.andE₁) far.andE₂.andE₂
  have high := TerminalGainScalarCofinalClock.selected_budget s x t sources.andE₁ sources.andE₂ places
  have size := fraction o.far o.base r v high.andE₂.andE₂.andE₁
    (le_trans (pw_one_le Common.one_le_two _) win.andE₂.andE₁) hrv rank
  have cap := completion_budget o.far o.base ℓ r v hrv rank
  have budget := TerminalAmountReserve.funded s x t B sources.andE₁ sources.andE₂ places hB
  have mesh := TerminalGainScalarCofinalClock.scheduled s x t (meshFloor s x t+c)
    (horizonFloorAt s x t D c (z.extent o)) sources.andE₁ sources.andE₂ places
  have price := scheduled s t B D r v z b modulus oneRight sources large div hB bounds hb h
  have original := TerminalRateClassTransfer.transfer s x t B a.mesh a.horizon r (charges r v ℓ w A)
    oneRight sources.andE₁ sources.andE₂ places hB mesh.andE₂.andE₂ price
  exact settle r v ℓ w A (left s x t B) (right s x t B) hr size cap budget.andE₂ original

theorem cutoff_of_scalar (s : Inputs) (t B : PTm 1)
    (h : let x := cutoffCoordinate
      Γ ⊢[PRAAx] le (two*left s x t B) (two*right s x t B+num 3*loss s x t B)) :
    Γ ⊢[PRAAx] scalarAtCutoff s t B := by
  let x := cutoffCoordinate
  change Γ ⊢[PRAAx] le (left s x t B) (right s x t B+num 10*loss s x t B)
  apply Common.mul_cancel_le (Common.one_le_two (Γ := Γ))
  ipra_le! with [h]

#print axioms scalar_of_class
#print axioms cutoff_of_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassNecessary
