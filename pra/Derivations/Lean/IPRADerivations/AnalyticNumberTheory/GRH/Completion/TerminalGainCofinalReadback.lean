import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassCentered

/-! The exact class-one gain at the computed cofinal cutoff and its
three smoothed numerators, all at the chosen gain mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalReadback

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt wt_at)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderHarmonicBound (smoothedNumerator)
open PrimeRemainderPlaceWeights (offWeight split_weight_bounds)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainClassSmooth (smoothing)
open TerminalGainCofinalSource (data ready)
open TerminalOriginalGainTranspose (classOne)
open TerminalGainWeight (column column_reads)
open TerminalGainPlaceColumn (weights)

private theorem at_variable (f : PTm 1) : scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt,η,Syn.subst_id]

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gain_weights (M L : PTm 1) (N y : PTm n) :
    Γ ⊢[PRAAx] weights (column M L) wt N y (pairT (scalarAt M y) (fact (scalarAt L y))) := by
  have logs := column_reads (Γ := Γ) M L N y
  unfold weights
  ipra_enter [inside] using [subst_scalarAt,fact,subst_ap2]
  have read := logs.allOpen.wk.impE inside
  simp only [TerminalGainWeight.log,Syn.shift,subst_scalarAt] at read
  exact read.eqTrans (congrMul (.eqRefl _) (wt_at (var 0) (scalarAt M (Syn.shift y))
    (fact (scalarAt L (Syn.shift y)))).eqSymm)

/-- The scaled native class-one gain is the near class term minus
the far class term plus the unrestricted far gain. -/
theorem class_balance {Δ : List (Fm PTm 1)} (s : Inputs) (x t B P M L : PTm 1)
    (guards : Δ ⊢[PRAAx] ready (data s x t B P) (totalPlaceCount x)) :
    let z := data s x t B P
    let N := z.far
    let b := z.base
    let u := length z.places
    let c := totalPlaceCount x
    let y : PTm 1 := var 0
    let A := classOne z (column M L) N y
    let E := smoothedNumerator (smoothing true true z M L) y
    let F := smoothedNumerator (smoothing true false z M L) y
    let G := smoothedNumerator (smoothing false false z M L) y
    Δ ⊢[PRAAx] (N*fact x)*A+b*(u*(x*fact x)*F) ≐
      b*(u*(N*fact N)*E+c*(x*fact x)*G) := by
  intro z N b u c y A E F G
  unfold ready at guards
  ipra_rcases guards as ⟨d,odd,hq,hQ,div,hx,hN,hb,divB,read,units,distinct,rows⟩
  have atY := TerminalGainClassNumerator.balance (Γ := Δ) z (column M L) M L c y
  have logs := gain_weights (Γ := Δ) M L N y
  simp only [y,at_variable] at atY logs
  have balance := atY d odd hq hQ div hx hN hb divB read units distinct rows logs
  have product := (split_weight_bounds z.conductor x N b (le_trans Common.one_le_two hQ)
    hx hN hb divB).andE₂.andE₂.andE₂.andE₂
  exact TerminalGainClassCentered.normalize x N b (offWeight x N b) u c A E F G product balance

#print axioms gain_weights
#print axioms class_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalReadback
