import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbit

/-! # The cutoff inequality from the projected orbit tests

Use the period of the selected prime and its full place count. The
source row and box bounds give the degree estimate. Both the greedy
selection and the signed comparison use the same local tests. -/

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
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalProjectedEnergy (ProjectionData OrbitTests)
open SpreadColumnBasis (scalarMoves sumWidth sumMetric boxesByColour sourceBase source_room)
open TerminalSourceFamilyTable (familyAt tableSize)
open private natCode_nonneg_rat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
open TerminalIndexStack (MixedData)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalRateAccount (chart geometry rates)
open TerminalRateExactFees (Arch)
open TerminalRateSelected (limit)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalJoinNearBound (baseLogNum baseLogDen)
open TerminalLatticeSample (Margins fieldInput liveEntries dimensions grid estimates frameChecks fixed)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

theorem scalar11_of_orbit (S : Inputs) (t M D : PTm 1) (U σ δ : PTm 2)
    (d d' : ProjectionData 1) (O : OrbitTests 1)
    (G H E F Z ρ N m s y η R L : PTm 1) (shape q c Y X k B h box : PTm 1) {p : PrimeData 2}
    (a : Data 1) (cut : PTm 1) (A : Arch) (margin : Margins) (J₀ V u i j l : PTm 1)
    (P : PTm 1) (g w : PTm 2) (change : MixedData 2)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (width : Γ ⊢[PRAAx] le one s)
    (cell : Γ ⊢[PRAAx] lt c (tableSize shape))
    (occupied : Γ ⊢[PRAAx] le one (length (familyAt shape q c)))
    (hk : Γ ⊢[PRAAx] le one k) (hh : Γ ⊢[PRAAx] le one h) :
    let n := cutoffCoordinate
    let o := data S n t M (level S n t D)
    let z := interior S n t D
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
    (Γ ⊢[PRAAx] le q (f*k)) → (Γ ⊢[PRAAx] boxesByColour shape c f box) →
    (Γ ⊢[PRAAx] matEq (sumMetric shape q c (pw (succ z) f * B)) (metricGram G Z m s) s s) →
    (Γ ⊢[PRAAx] orbitInputs S n t U σ δ d d' O G H E F Z ρ N m s v y η) →
    (Γ ⊢[PRAAx] everyPrime (sourceIndex o) U shape q c Y X k f (sourceBase k f h) z B R L m N y proj Z s p) →
    (Γ ⊢[PRAAx] fieldInput a cut r) → (Γ ⊢[PRAAx] liveEntries a cut r j l) →
    (Γ ⊢[PRAAx] dimensions a r rate) → (Γ ⊢[PRAAx] le (grid a cut r rate margin) u) →
    (Γ ⊢[PRAAx] estimates a cut r rate margin u) →
    (Γ ⊢[PRAAx] frameChecks a cut r margin J₀ V u i) →
    (Γ ⊢[PRAAx] readings o P τ s s g w (fixed a cut r) W L r change) →
    (Γ ⊢[PRAAx] geometry S t M D r v C A) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro n o z f v T proj poolData x τ r W K rate C dim rows boxes form orbit tests
    field live dims hu upper frame src pay
  have orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hsel := selected_parameters S n t M D s sources.andE₁ sources.andE₂ large orig div hM bounds
  ipra_rcases hsel as ⟨_,period,hf,fit,_⟩
  have room := source_room cell occupied hk hf hh rows boxes
  have sel := selection_of_orbit S n t M U σ δ d d' O G H E F Z ρ N m s v y η R L two (natCode one)
    sources places hM width fit period sym piv hN orbit dim room form tests
    PhiLower.prime_two (natCode_nonneg_rat one)
  exact scalar11_of_selected_geometry S t M D U G H E F Z N m s y two _ R L _ _ shape q c Y X k z B
    a cut A margin J₀ V u i j l P g w change left right sources large div hM hP bounds sym piv hN
    dim room sel tests field live dims hu upper frame src pay

#print axioms scalar11_of_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
