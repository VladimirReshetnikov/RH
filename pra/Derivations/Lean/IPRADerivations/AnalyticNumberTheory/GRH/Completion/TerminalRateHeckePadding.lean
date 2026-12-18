import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePayment

/-! # Choose the mesh after fixing the table of comparison charges

The chart used for scheduling adds a cancelling pair to its volume
rows. This preserves the original test, all its signed fees and the
support cutoff. The larger demand automatically pays the comparison
table, including all cancellations in a signed representation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open PolynomialBisection (zle_congr)
open SignedPrimePadding (padding reserve reserve_ceil reserve_fees size_reserve)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalDeterminantProduct (localBounds)
open TerminalEmbeddingSource (fees)
open TerminalGainCofinalSource (data)
open TerminalGainCopies (copies)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (size size_fees_add size_net)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateAccount (demand schedule)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (fee)
open TerminalSourceGain (copiesAt)

variable {Γ : List (Fm PTm 1)}

def reserveChart (z : Chart) (W : ZB) : Chart := {z with volume := reserve z.volume W}

theorem reserved_demand (z : Chart) (W : ZB) (o : SourceData) (r K : PTm 1) :
    Γ ⊢[PRAAx] le (demand z o r K) (demand (reserveChart z W) o r K) := by
  let y := reserveChart z W
  let N := z.extent o
  let I := copies z.index two
  let G := copies z.gamma (TerminalEmbeddingCost.lift z.auxiliary)
  let mass := fun A => size (fees A one z.degree) N (var 0)
  have split (A B : ZB) : Γ ⊢[PRAAx] mass (A+B) ≐ mass A+mass B :=
    size_fees_add A B one z.degree N (var 0)
  have extra : Γ ⊢[PRAAx] le (size z.combined N (var 0)) (size y.combined N (var 0)) := by
    change _ ⊢[PRAAx] le (mass (G+(I+z.volume))) (mass (G+(I+(z.volume+padding W))))
    ipra_le! with [split G (I+z.volume),split G (I+(z.volume+padding W)),split I z.volume,
      split I (z.volume+padding W),split z.volume (padding W)]
  have h := le_congr (size_net (copiesAt o r) z.combined z.clearing N (var 0)).eqSymm
    (size_net (copiesAt o r) y.combined z.clearing N (var 0)).eqSymm (add_le_add_left _ extra)
  exact mul_le_mul_right K (add_le_add_left _ (mul_le_mul_left _ h))

theorem reserved_fee (z : Chart) (W : ZB) (o : SourceData) (K M L : PTm 1)
    (hc : Γ ⊢[PRAAx] le one z.clearing) :
    let y := reserveChart z W
    Γ ⊢[PRAAx] ZT.eq (fee y o K M L y.volume) (fee z o K M L z.volume) :=
  reserve_ceil z.volume W one (TerminalGainWeight.column M L) z.degree (z.extent o) (var 0) K
    (Common.one_le_mul _ _ hc (factorial_positive L))

theorem reserved_local (z : Chart) (W : ZB) {q N : PTm 1}
    (h : Γ ⊢[PRAAx] localBounds (volumeRow z) W q z.clearing N (var 0)) :
    Γ ⊢[PRAAx] localBounds (volumeRow (reserveChart z W)) W q z.clearing N (var 0) := by
  unfold localBounds
  ipra_enter [hi,hp]
  exact zle_congr (ZT.toZ_eq (reserve_fees z.volume W one z.degree _ _)).symm rfl
    ((h.allOpen.wk.wk.impE hi).impE hp)

theorem reserved_mass (s : Inputs) (x t B p I r v : PTm 1) (z : Chart) (W : ZB)
    (hd : Γ ⊢[PRAAx] le one (denominator s x t B))
    (degree : Γ ⊢[PRAAx] le one z.degree) (power : Γ ⊢[PRAAx] le one z.power)
    (hv : Γ ⊢[PRAAx] le one v) :
    let o := data s x t B p
    let c := schedule s x t B p I r (reserveChart z W)
    Γ ⊢[PRAAx] le (two*size W (z.extent o) (var 0)) (z.clearing*c.mesh*v) := by
  intro o c
  let N := z.extent o
  let y := reserveChart z W
  have h : Γ ⊢[PRAAx] le (two*z.degree*size W N (var 0)) (size (volumeRow y) N (var 0)) := by
    simpa only [at_variable,y,reserveChart,volumeRow] using size_reserve (Γ := Γ) z.volume W z.degree N (var 0)
  have m : Γ ⊢[PRAAx] le (size (volumeRow y) N (var 0)) c.mesh := by
    have k := mul_le_mul_right (num 10+num 4*size (volumeRow y) N (var 0)) hd
    exact le_trans (le_trans (by ipra_le!) k) (scheduled_mass s x t B p I r y).andE₁
  have count := Common.one_le_mul _ _ (Common.one_le_mul _ _ degree power) hv
  have e := le_congr (one_mul c.mesh) (show Γ ⊢[PRAAx] z.clearing*v*c.mesh ≐ z.clearing*c.mesh*v
    by unfold TerminalLocalHeight.Chart.clearing; ipra_ring) (mul_le_mul_right c.mesh count)
  exact le_trans (le_trans (by ipra_le! with [h,degree]) m) e

#print axioms reserved_demand
#print axioms reserved_fee
#print axioms reserved_local
#print axioms reserved_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
