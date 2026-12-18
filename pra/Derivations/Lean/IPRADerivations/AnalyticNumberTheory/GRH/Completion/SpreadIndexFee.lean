import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountIndex

/-! # The fee for the actual number of selected translates

The chart uses the full source dimension throughout. Charge exactly
the blocks taken by the selection, at the mesh chosen for this chart.
There is no need to identify two greedy runs or enlarge the count. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (charge translateCount loss)
open TerminalLatticeSample (charges)
open TerminalRateAccount (chart schedule demand chart_caps)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (fee)
open TerminalTraceGram (Data)
open TerminalRateSelected (limit)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t M D : PTm 1)

theorem counted_fee_at (a : Data 1) (L r P τ s v : PTm 1) (g u : PTm 2) (Q : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (hm : Γ ⊢[PRAAx] le one a.degree) (hp : Γ ⊢[PRAAx] le one P)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s v) :
    let x := cutoffCoordinate
    let p := level S x t D
    let w := data S x t M p
    let z := chart a L r w P τ s s g u
    let c := TerminalRateSchedule.price S x t M p D Q (z.extent w)
    Γ ⊢[PRAAx] charges w s s ⋏
      zle (fee z w (denominator S x t M) c.mesh c.horizon z.index)
        (ZT.ofNat (charge S x t M τ s)) ⋏
      le (charge S x t M τ s) (num 3*v*loss S x t M) := by
  intro x p w z c
  have orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have par := selected_parameters S x t M D s sources.andE₁ sources.andE₂ large orig div hM bounds
  have guards := par.andE₂.andE₂.andE₂.andE₂
  have caps := chart_caps a L r w P τ s s _ g u guards.andE₂.andE₂.andE₂.andE₂ (le_refl _)
  have pay := TerminalIndexCofinal.paid_copies S t M D Q
    (z.extent w) (τ*s) z left right sources large div hM (Common.one_le_mul _ _ hm hp) bounds caps
  refine .andI guards (.andI ?_
    (EffectiveIndexPayment.index_charge_pay τ s v _ _ _ _ count))
  have read : Γ ⊢[PRAAx] τ*s*TerminalAmountReserve.level S x t M ≐ charge S x t M τ s := by
    dsimp only [TerminalAmountReserve.level,charge,TerminalJoinComparison.terminalIndexCharge,
      EffectiveIndexPayment.indexCharge]
    ipra_ring
  refine Analysis.PolynomialBisection.zle_congr rfl ?_ pay
  change ZT.toZ Γ (ZT.ofNat (τ*s*TerminalAmountReserve.level S x t M)) = _
  simp only [ZT.toZ_ofNat,natEq read]

theorem counted_fee (a : Data 1) (L r P τ s v : PTm 1) (g u : PTm 2)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (hm : Γ ⊢[PRAAx] le one a.degree) (hp : Γ ⊢[PRAAx] le one P)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s v) :
    let x := cutoffCoordinate
    let p := level S x t D
    let w := data S x t M p
    let z := chart a L r w P τ s s g u
    let c := schedule S x t M p D r z
    Γ ⊢[PRAAx] charges w s s ⋏
      zle (fee z w (denominator S x t M) c.mesh c.horizon z.index)
        (ZT.ofNat (charge S x t M τ s)) ⋏
      le (charge S x t M τ s) (num 3*v*loss S x t M) := by
  intro x p w z c
  exact counted_fee_at S t M D a L r P τ s v g u (demand z w r (denominator S x t M))
    left right sources large div hM bounds hm hp count

#print axioms counted_fee_at
#print axioms counted_fee

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
