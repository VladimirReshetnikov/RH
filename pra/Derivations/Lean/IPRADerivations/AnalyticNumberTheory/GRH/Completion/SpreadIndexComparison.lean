import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGeometry

/-! # Scalar comparison from one cyclic selection and its geometry

The chosen level fixes the period and local price table. Use the
three geometric inequalities on this chart to obtain the signed
reading with the count of the selected translates. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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
open TerminalIndexStack (MixedData)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalRateAccount (chart precision geometry rates)
open TerminalRateExactFees (Arch)
open TerminalRateSelected (limit)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalJoinNearBound (baseLogNum baseLogDen)
open TerminalLatticeSample (Margins fieldInput liveEntries dimensions grid estimates frameChecks fixed)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

theorem scalar11_of_selected_geometry (S : Inputs) (t M D : PTm 1) (U : PTm 2)
    (G H E F Z N m s y ℓ J R L α β : PTm 1) (shape q c Y X k z B : PTm 1)
    {b h degree bound : PTm 1} {p : PrimeData 2}
    (a : Data 1) (cut : PTm 1) (A : Arch) (margin : Margins) (J₀ V u i j l : PTm 1)
    (P : PTm 1) (g w : PTm 2) (change : MixedData 2)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) :
    let n := cutoffCoordinate
    let o := data S n t M (level S n t D)
    let f := o.placeCount
    let v := a.columns
    let T := scalarMoves shape q c z f B
    let proj := matMul E F m m m
    let poolData := pool shape q c Y X k f z B proj Z m s
    let x := greedy199Param G zero poolData m s y
    let τ := greedyStepCount199 v (retained H T s f) (baseLogNum S n t M) (baseLogDen S n t M)
    let r := greedyRank (translateBlockBody U) G N m s x τ
    let W := matMul R (greedyBasis (translateBlockBody U) G N m s x τ) L m r
    let K := denominator S n t M
    let rate := rates A K v
    let C := chart a cut r o P τ s s g w
    (Γ ⊢[PRAAx] s ≐ sumWidth shape q c (pw (succ z) f * B)) →
    (Γ ⊢[PRAAx] degreeRoom shape q c k f b h degree bound) →
    (Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L α β poolData s) →
    (Γ ⊢[PRAAx] everyPrime (sourceIndex o) U shape q c Y X k f b z B R L m N y proj Z s p) →
    (Γ ⊢[PRAAx] fieldInput a cut r) → (Γ ⊢[PRAAx] liveEntries a cut r j l) →
    (Γ ⊢[PRAAx] dimensions a r rate) → (Γ ⊢[PRAAx] le (grid a cut r rate margin) u) →
    (Γ ⊢[PRAAx] estimates a cut r rate margin u) →
    (Γ ⊢[PRAAx] frameChecks a cut r margin J₀ V u i) →
    (Γ ⊢[PRAAx] readings o P τ s s g w (fixed a cut r) W L r change) →
    (Γ ⊢[PRAAx] geometry S t M D r v C A) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro n o f v T proj poolData x τ r W K rate C dim room sel tests field live dims hu upper frame src pay
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have rank := sel.andE₂.andE₂
  have read := reading_of_geometry S t M D a cut r P τ s g w A left right sources large div
    hM bounds field.andE₁ hP (.andI rank.andE₁ rank.andE₂.andE₁) sel.andE₂.andE₁ pay
  exact scalar11_of_selected_graph S t M U G H E F Z N m s v y ℓ J R L α β shape q c Y X k z B
    a cut rate margin J₀ V u i j l o P g w K (precision C o r K) zero zero zero change
    sources.andE₁ sources.andE₂ places hM hP read.andE₁ sym piv hN read.andE₂.andE₁ dim room
    sel tests field live dims hu upper frame src read.andE₂.andE₂

#print axioms scalar11_of_selected_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
