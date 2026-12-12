import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateUnitRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainCofinalReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainDirectionCount

/-! Bound the original full unit column by the number of selected
places times the common harmonic Mangoldt estimate. This retains
the sparse count even when the sum scans the entire conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateUnitColumn

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (Sw)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderHarmonicBound (logNum harmonic_mangoldt_le)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainCofinalReadback (gain_weights)
open TerminalGainCofinalSource (ready)
open TerminalGainDirectionCount (body body_at selected_count)
open TerminalGainPlaceAggregate (densePlaceBody dense_place_at place_first)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (allUnits)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeGain (selected)
open TerminalOriginalPrimeGainSum (unitMask)
open private at_variable from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainCofinalReadback

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_place (s : SourceData) (w : PTm 2) (τ y z : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y)) :
    let Q := scalarAt s.conductor y
    let T := scalarAt s.places y
    let B := two*scalarAt s.base y*Sw w (scalarAt s.far y) z
    Γ ⊢[PRAAx] le (inst2 (densePlaceBody false s w) τ (pairT y z))
      (B*inst2 body τ (pairT T Q)) := by
  intro Q T B
  have row := TerminalRateUnitRow.at_place w (scalarAt s.twist y) Q T _ _ _ τ z hQ hx hN hb div
  refine le_congr (dense_place_at false s w τ y z).eqSymm ?_
    (mul_le_mul_left (unitMask Q τ) row)
  ipra_rw [body_at T Q τ]
  dsimp only [B]
  ipra_ring

private theorem aggregate (s : SourceData) (w : PTm 2) (y z K : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y)) :
    let Q := scalarAt s.conductor y
    let T := scalarAt s.places y
    let B := two*scalarAt s.base y*Sw w (scalarAt s.far y) z
    Γ ⊢[PRAAx] le (ap2 (sumF (densePlaceBody false s w)) K (pairT y z))
      (B*ap2 (sumF body) K (pairT T Q)) := by
  intro Q T B
  ipra_sum_lin on K [_inside] with [hQ,hx,hN,hb,div]
    using [B,Q,T,Sw,subst_ap2,subst_scalarAt,subst_pairT]
  exact one_place s w (var 0) (Syn.shift y) (Syn.shift z) hQ hx hN hb div

theorem upper {Δ : List (Fm PTm 1)} (s : SourceData) (c M L : PTm 1)
    (guards : Δ ⊢[PRAAx] ready s c)
    (hM : Δ ⊢[PRAAx] le one M)
    (hL : Δ ⊢[PRAAx] le (M*s.far) L)
    (hCheb : Δ ⊢[PRAAx] le (M*pw two (two*(two*s.far))) L) :
    let F := fact L
    Δ ⊢[PRAAx] le (allUnits s (column M L) s.far (var 0))
      (length s.places*(two*s.base)*fact s.far*(logNum M F s.far+num 4*F)) := by
  intro F
  let z := pairT M F
  unfold ready at guards
  ipra_rcases guards as ⟨d,odd,_,hQ,_,hx,hN,hb,div,_,_,inj,chosen⟩
  have q := le_trans Common.one_le_two hQ
  have logs := gain_weights (Γ := Δ) M L s.far (var 0)
  have read := place_first (Γ := Δ) false s (column M L) wt (var 0) z
  have sum := aggregate (Γ := Δ) s wt (var 0) z s.conductor
  simp only [at_variable] at logs read sum
  have eq := read d odd q hx hN hb div logs
  have n := harmonic_mangoldt_le s.far M L (le_trans hx hN) hM hL hCheb
  have count := selected_count s.modulus s.conductor s.places inj chosen
  have cap := sum q hx hN hb div
  unfold allUnits
  rw [at_variable]
  refine le_congr eq.eqSymm (.eqRefl _) (le_trans cap ?_)
  ipra_rw [count]
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (length s.places*(two*s.base)) n)

#print axioms upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateUnitColumn
