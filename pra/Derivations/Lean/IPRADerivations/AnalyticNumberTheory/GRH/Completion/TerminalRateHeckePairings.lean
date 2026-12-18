import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeIndexedPairings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantUnitSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeProjection

/-! # Scheduled price for the two determinant pairings

The local pairs share one weighted unit allowance. The prime horizon
can extend beyond the far cutoff without changing its value. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (Projection atIndex indexed finiteValues
  multiplierPrice)
open TerminalDeterminantProduct (units unit_sum)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data cofinal_ready)
open TerminalGainPrice (at_variable)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

theorem scheduled_units (s : Inputs) (x t B p : PTm 1) (z : Chart) (w : PTm 2)
    (left : s.leftModulus = num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (data s x t B p).far p) :
    let o := data s x t B p
    Γ ⊢[PRAAx] ap2 (sumF (units o*w)) (z.extent o) (var 0) ≐ allUnits o w o.far (var 0) := by
  intro o
  have three : Γ ⊢[PRAAx] le (num 3) s.leftModulus := by rw [left]; ipra_le!
  have four : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 4620) (Common.pos_of_one_le (by ipra_pos)) (by ipra_ring)
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have ready := cofinal_ready s x t B p srcF srcG large hB three four six
  have h := ready.andE₂.andE₂.andE₂
  have k := h.andE₂.andE₂
  have fee := unit_sum (Γ := Γ) o w (z.extent o) (var 0)
  simp only [at_variable] at fee
  exact fee (le_trans Common.one_le_two h.andE₁) k.andE₁ k.andE₂.andE₁ k.andE₂.andE₂.andE₁
    k.andE₂.andE₂.andE₂.andE₁ (le_trans hp (le_trans (le_succ_self _) (le_add_right _ _)))

theorem scheduled_pairings (s : Inputs) (x t B D r : PTm 1) (z : Chart)
    (P : Projection 2) (u : PTm 2) (d g : PTm 1) (ζ : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let p := level s x t D
    let o := data s x t B p
    let c := schedule s x t B p D r z
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact c.horizon
    let S := scale o z K E c.mesh c.horizon
    let n := quo o.rank two
    let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
    let U := allUnits o S.w o.far (var 0)
    let Δ := indexed Γ o.lifts
    (Γ ⊢[PRAAx] le o.far p) →
    (indexed Δ (atIndex n) ⊢[PRAAx] multiplierPrice S.index.index (multiply d g)
      (atIndex (atIndex c.mesh)) (atIndex (two*atIndex β)) ζ) →
    (indexed Δ (atIndex n) ⊢[PRAAx] Projection.pairedTests S.index.index P u (sndB (sndB (units o)))
      d g (atIndex (atIndex (fact o.far)))) →
    (Δ ⊢[PRAAx] (finiteValues (P.residual u)).each S.index (atIndex n)
      (ZT.ofNat (two*atIndex β+atIndex (E*U)))) := by
  intro p o c K E T S n β U Δ hp price tests
  have caps := norm_reserve s x t B p D r z left right srcF srcG large hB
  exact Projection.indexed_residual (s := S) (M := c.mesh) (L := c.horizon)
    (S := fact o.far) (E := E) (T := U) (m := o.lifts) (n := n) (β := β) (d := d) (g := g)
    (A := P) (u := u) (f := units o) rfl rfl rfl caps.andE₁ caps.andE₂.andE₁
    caps.andE₂.andE₂.andE₁ (scheduled_units s x t B p z S.w left srcF srcG large hB hp) price tests

#print axioms scheduled_units
#print axioms scheduled_pairings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
