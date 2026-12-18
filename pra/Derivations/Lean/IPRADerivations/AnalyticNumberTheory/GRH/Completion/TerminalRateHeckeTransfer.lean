import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeNonnegative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeMass

/-! # One finite rounding allowance on the scheduled volume chart

The volume row is already accounted for in the demand. The remaining
row can be paid by a raw size bound for signed entries, or by its
logarithmic price when the charges are nonnegative. The resulting
error is one unit per target dimension, independent of the lift count.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Products (fact)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedPrimeHeight (allowance allowance_of_size bound total transfer_difference transfer_nonnegative)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalDeterminantProduct (localBounds primeMajorant)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (size)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

private theorem mesh_bounds (s : Inputs) (x t B p I r : PTm 1) (z : Chart)
    (hd : Γ ⊢[PRAAx] le one (denominator s x t B)) :
    let o := data s x t B p
    let c := schedule s x t B p I r z
    Γ ⊢[PRAAx] le one c.mesh ⋏ le (c.mesh*z.extent o) c.horizon ⋏
      le (two*size (volumeRow z) (z.extent o) (var 0)) c.mesh := by
  intro o c
  have h := scheduled_mass (Γ := Γ) s x t B p I r z
  have k := mul_le_mul_right (num 10+num 4*size (volumeRow z) (z.extent o) (var 0)) hd
  refine .andI ?_ (.andI h.andE₂ ?_)
  all_goals exact le_trans (le_trans (by ipra_le!) k) h.andE₁

variable (s : Inputs) (x t B p I r : PTm 1) (z : Chart) (E v : PTm 1)
  {W : ZB} {q : PTm 1} {a ζ H : ZT 1}

theorem scheduled_allowance (hd : Γ ⊢[PRAAx] le one (denominator s x t B))
    (hc : Γ ⊢[PRAAx] le one z.clearing) (hv : Γ ⊢[PRAAx] le one v) :
    let o := data s x t B p
    let c := schedule s x t B p I r z
    let P := scale o z (denominator s x t B) E c.mesh c.horizon
    let T := fact o.far*E*fact c.horizon
    (Γ ⊢[PRAAx] le (two*size W (z.extent o) (var 0)) (z.clearing*c.mesh*v)) →
    (Γ ⊢[PRAAx] allowance P (W + -volumeRow z) one c.mesh (T*v)) := by
  intro o c P T h
  exact allowance_of_size (s := P) hc hv (mesh_bounds s x t B p I r z hd).andE₂.andE₂ h

theorem scheduled_transfer (hd : Γ ⊢[PRAAx] le one (denominator s x t B)) :
    let o := data s x t B p
    let K := denominator s x t B
    let c := schedule s x t B p I r z
    let P := scale o z K E c.mesh c.horizon
    let T := fact o.far*E*fact c.horizon
    (Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) K ζ) →
    (Γ ⊢[PRAAx] lt (denominatorOf q) (z.extent o)) →
    (Γ ⊢[PRAAx] localBounds (volumeRow z) W q z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] allowance P (W + -volumeRow z) one c.mesh (T*v)) →
    (Γ ⊢[PRAAx] bound P (a+ζ) W H) →
    (Γ ⊢[PRAAx] bound P a (volumeRow z) (H+ZT.ofNat (T*v))) := by
  intro o K c P T real cover h pay price
  have m := mesh_bounds s x t B p I r z hd
  exact transfer_difference (s := P) (M := c.mesh) (L := c.horizon)
    rfl rfl hd m.andE₁ m.andE₂.andE₁ real cover h pay price

theorem scheduled_positive (hd : Γ ⊢[PRAAx] le one (denominator s x t B))
    (hc : Γ ⊢[PRAAx] le one z.clearing) (hv : Γ ⊢[PRAAx] le one v) :
    let o := data s x t B p
    let K := denominator s x t B
    let c := schedule s x t B p I r z
    let P := scale o z K E c.mesh c.horizon
    let T := fact o.far*E*fact c.horizon
    (Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) K ζ) →
    (Γ ⊢[PRAAx] lt (denominatorOf q) (z.extent o)) →
    (Γ ⊢[PRAAx] localBounds (volumeRow z) W q z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] primeMajorant (ZB.ofNat zero) W (z.extent o)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (num 4)*total P W) (ZT.ofNat (z.clearing*c.mesh*fact c.horizon*v))) →
    (Γ ⊢[PRAAx] bound P (a+ζ) W H) →
    (Γ ⊢[PRAAx] bound P a (volumeRow z) (H+ZT.ofNat (T*v))) := by
  intro o K c P T real cover h pos budget price
  have m := mesh_bounds s x t B p I r z hd
  exact transfer_nonnegative (s := P) (M := c.mesh) (L := c.horizon)
    rfl rfl hd m.andE₁ m.andE₂.andE₁ hc hv m.andE₂.andE₂ real cover h pos budget price

#print axioms scheduled_allowance
#print axioms scheduled_transfer
#print axioms scheduled_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
