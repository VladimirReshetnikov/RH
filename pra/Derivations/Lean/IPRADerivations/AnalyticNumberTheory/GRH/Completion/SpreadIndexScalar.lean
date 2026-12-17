import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPlaces

/-! # The signed comparison for the selected graph

Use one rank and one translate count throughout. The selection
supplies their bounds. The local tests are applied to the measured
columns of precisely that basis and use its actual source width. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalCyclicAction (retained)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param translateBlockBody)
open RationalMatrixAlgebra (matMul)
open RationalSymmetricFactorization (symmetric positivePivots)
open RootFreeGreedyRank (greedyStepCount199)
open ScalarElevenCofinal (scalarAtCutoff11)
open SpreadColumnBasis (scalarMoves sumWidth degreeRoom)
open SpreadRamifiedOrbit (selectionResult)
open TerminalGramProducer (Rates)
open TerminalIndexStack (MixedData powerBasis)
open TerminalJoinNearBound (baseLogNum baseLogDen)
open TerminalLatticeSample (Margins fieldInput liveEntries dimensions grid estimates frameChecks fixed
  scalar11_of_counted_basis charges rateReading countedAllowance)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

theorem scalar11_of_selected_graph (S : Inputs) (t M : PTm 1) (U : PTm 2)
    (G H E F Z N m s v y ℓ J R L α β : PTm 1) (shape q c Y X k z B : PTm 1)
    {b h degree bound : PTm 1} {p : PrimeData 2}
    (a : Data 1) (precision : PTm 1) (rates : Rates) (margin : Margins) (J₀ V u i j l : PTm 1)
    (o : SourceData) (P : PTm 1) (g w : PTm 2) (D extra height gp gm : PTm 1) (change : MixedData 2)
    (left : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (right : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] charges o s s)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth shape q c (pw (succ z) o.placeCount * B))
    (room : Γ ⊢[PRAAx] degreeRoom shape q c k o.placeCount b h degree bound) :
    let n := cutoffCoordinate
    let f := o.placeCount
    let T := scalarMoves shape q c z f B
    let A := matMul E F m m m
    let poolData := pool shape q c Y X k f z B A Z m s
    let x := greedy199Param G zero poolData m s y
    let τ := greedyStepCount199 v (retained H T s f) (baseLogNum S n t M) (baseLogDen S n t M)
    let r := greedyRank (translateBlockBody U) G N m s x τ
    let W := matMul R (greedyBasis (translateBlockBody U) G N m s x τ) L m r
    (Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L α β poolData s) →
    (Γ ⊢[PRAAx] everyPrime (sourceIndex o) U shape q c Y X k f b z B R L m N y A Z s p) →
    (Γ ⊢[PRAAx] fieldInput a precision r) → (Γ ⊢[PRAAx] liveEntries a precision r j l) →
    (Γ ⊢[PRAAx] dimensions a r rates) → (Γ ⊢[PRAAx] le (grid a precision r rates margin) u) →
    (Γ ⊢[PRAAx] estimates a precision r rates margin u) →
    (Γ ⊢[PRAAx] frameChecks a precision r margin J₀ V u i) →
    (Γ ⊢[PRAAx] readings o P τ s s g w (fixed a precision r) W L r change) →
    (Γ ⊢[PRAAx] rateReading a precision r rates o P τ s s g w D extra
      (countedAllowance S n t M r v s τ height gp gm)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro n f T A poolData x τ r W sel tests field live dims hu upper frame src budget
  have localData := selected_places o P τ s s g w (fixed a precision r) (translateBlockBody U)
    R G L N m s x change sym piv hN (all_budgets G dim room tests) field.andE₁ hc
    dims.andE₂.andE₂.andE₂.andE₁ src
  dsimp only [selectionResult] at sel
  ipra_rcases sel as ⟨frac,taken,hr,fit,_⟩
  exact scalar11_of_counted_basis S t M r v s τ height gp gm a precision rates margin J₀ V u i j l
    o P τ s s g w D extra (powerBasis a.degree) left right large hM hP hD
    hr fit frac taken field live dims hu upper frame localData budget

#print axioms scalar11_of_selected_graph

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
