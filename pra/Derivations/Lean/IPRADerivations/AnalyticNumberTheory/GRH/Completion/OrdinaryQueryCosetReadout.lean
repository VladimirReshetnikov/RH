import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicImageCaps
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicSpanning
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMeasuredLattice

/-! # A second readout on the ordinary coset selection

The projection, translated pool and greedy pivots come from the
query. The new measurement R need only admit a recovery map on
the image of the projection. We can test the translated columns
in an independent metric J before selecting the basis. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalArgmin (rationalLE)
open RationalCyclicAction (bound product translatedTests translated_image_caps)
open RationalDivision (positive)
open RationalFullRankSolver (fullColumns)
open RationalGreedySubspaceSelection (greedy199Param translateBlockBody)
open RationalIndependentColumns (columnCap greedy_cap imageCaps inside_right_mul
  projected_greedy_rank readout_gram_of_cap)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalProjectedEnergy (projected_inside)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSymmetricFactorization (symmetric positivePivots)
open SpreadColumnBasis (scalarMoves scalarBasis seed_rotations)
open SpreadRamifiedIndex (interior)
open TerminalReferenceGram (blank_columns)

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (q : Request) (J R L : PTm 1)
  {D a : PTm 1}

def GaussianWitness.cosetImage :=
  let s := q.movingInputs
  let w := (u.cosetProjection q).orbit
  let B := w.selectedBasis s (movingOrder q.tailOrder) (fieldDiscriminant s)
  matMul R B L w.maps.target (u.measuredRank q)

def GaussianWitness.cosetRecovery (D : PTm 1) :=
  let b := (u.cosetProjection q).orbit.maps
  let m := b.target
  let P := matMul b.E b.F m m m
  matEq (matMul D (matMul R P L m m) m L m) P m m

def GaussianWitness.cosetImageCaps (a : PTm 1) :=
  let s := q.movingInputs
  let w := (u.cosetProjection q).orbit
  let b := w.maps
  let Y := w.inputPool s (movingOrder q.tailOrder) (fieldDiscriminant s)
  imageCaps (translateBlockBody b.translations) J R L b.order b.target b.width
    (greedy199Param b.G zero Y b.target b.width b.actionCode) a

def GaussianWitness.cosetCyclicTests (a : PTm 1) :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let w := (u.cosetProjection q).orbit
  let b := w.maps
  let c := w.src
  let f := (TerminalGainCofinalSource.data s cutoffCoordinate t zero zero).placeCount
  let z := interior s cutoffCoordinate t (fieldDiscriminant s)
  let P := matMul b.E b.F b.target b.target b.target
  let T := scalarMoves c.shape c.rows c.cell z f c.classes
  let W := scalarBasis c.shape c.rows c.cell c.Y c.X c.size f z c.classes
  translatedTests b.translations J R P b.Z T W L b.order b.target b.width b.width f b.actionCode a

theorem GaussianWitness.coset_image_full
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (back : Γ ⊢[PRAAx] u.cosetRecovery q R L D) :
    Γ ⊢[PRAAx] fullColumns (u.cosetImage q R L) L (u.measuredRank q) := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let w := (u.cosetProjection q).orbit
  let b := w.maps
  let c := w.src
  let f := (TerminalGainCofinalSource.data s cutoffCoordinate t zero zero).placeCount
  let z := interior s cutoffCoordinate t I
  let T := scalarMoves c.shape c.rows c.cell z f c.classes
  let W := scalarBasis c.shape c.rows c.cell c.Y c.X c.size f z c.classes
  have h := (Prf.impI (u.coset_orbit_data q hN)).ofNil.impE guard
  have g := h.andE₁.andE₂.andE₂
  have p := h.andE₂.andE₂.andE₁.andE₂.andE₂
  have sub := inside_right_mul W b.width (projected_inside b.translations
    (matMul b.Z (product T b.width f) b.target b.width b.width) b.width p.andE₁
    p.andE₂.andE₂.andE₂.andE₁)
  exact projected_greedy_rank (R := R) (L := L) (D := D) (w.scheduledSteps s t I)
    g.andE₁ g.andE₂.andE₁
    p.andE₁ p.andE₂.andE₁ g.andE₂.andE₂.andE₁ sub back

theorem GaussianWitness.coset_image_cap
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (caps : Γ ⊢[PRAAx] u.cosetImageCaps q J R L a) :
    Γ ⊢[PRAAx] columnCap J (u.cosetImage q R L) L (u.measuredRank q) a := by
  let s := q.movingInputs
  let w := (u.cosetProjection q).orbit
  have g := ((Prf.impI (u.coset_orbit_data q hN)).ofNil.impE guard).andE₁.andE₂.andE₂
  unfold cosetImageCaps at caps
  exact (greedy_cap _ _ _ _ _ _ _ _ _ _ (w.scheduledSteps s (movingOrder q.tailOrder)
    (fieldDiscriminant s)) g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁ caps).andE₂

theorem GaussianWitness.coset_caps_of_cyclic
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (sj : Γ ⊢[PRAAx] symmetric J L) (pj : Γ ⊢[PRAAx] positivePivots J L)
    (tests : Γ ⊢[PRAAx] u.cosetCyclicTests q J R L a) :
    let f := (TerminalGainCofinalSource.data q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) zero zero).placeCount
    Γ ⊢[PRAAx] u.cosetImageCaps q J R L (bound a f) := by
  intro f
  have h := (Prf.impI (u.coset_orbit_data q hN)).ofNil.impE guard
  have dim := h.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have laws := seed_rotations blank_columns dim
  unfold cosetCyclicTests at tests
  exact translated_image_caps (u.cosetProjection q).orbit.maps.G sj pj laws.andE₁ tests

theorem GaussianWitness.coset_image_gram
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (sj : Γ ⊢[PRAAx] symmetric J L) (pj : Γ ⊢[PRAAx] positivePivots J L)
    (back : Γ ⊢[PRAAx] u.cosetRecovery q R L D)
    (caps : Γ ⊢[PRAAx] u.cosetImageCaps q J R L a) :
    let r := u.measuredRank q
    let g := determinant (metricGram J (u.cosetImage q R L) L r) r
    Γ ⊢[PRAAx] positive g ⋏ rationalLE g (scalarPower a r) :=
  readout_gram_of_cap sj pj (u.coset_image_full q R L (D := D) hN guard back)
    (u.coset_image_cap q J R L (a := a) hN guard caps)

#print axioms GaussianWitness.coset_image_full
#print axioms GaussianWitness.coset_image_cap
#print axioms GaussianWitness.coset_caps_of_cyclic
#print axioms GaussianWitness.coset_image_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
