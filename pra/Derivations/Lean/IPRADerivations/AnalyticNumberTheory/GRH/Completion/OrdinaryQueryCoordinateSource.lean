import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGlobalInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySeededSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIdentityRows

/-! # Coordinate seeds and the two translation estimates

Choose the entire coordinate basis at each prime and set the identity
row of each model before taking the two axes. The local ranks are then
automatic. The translation estimates give the measurements on both
axes and, at the identity, the retained Gram comparison. The global
moment and determinant bounds concern this particular projection. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (identityRow)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalProjectedEnergy.Regular (gaussianBound)
open RHEndpointUnit (cutoff)
open TerminalJoinNearBound (base)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request)

def coordinateInput (s : PTm 1) : GaussianWitness :=
  { u with seeds := coordinateSeeds r u.data
           models := fun i => identityRow (u.models i)
           args := fun i => pairT s (u.args i) }

def coordinateMoments :=
  let a := u.coordinateInput r u.s
  let v := a.generated r
  let e := v.data.projection.span
  let g := projected r (v.weighted.model r)
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  translationLevel r v.data v.W v.s v.models v.args true ⋏
    translationLevel r v.data v.W v.s v.models v.args false ⋏
    gaussianBound v.W e.N v.s g.projection.columns (base S cutoffCoordinate t) e.args

def coordinateTests :=
  let a := u.coordinateInput r u.s
  let g := projected r ((a.generated r).weighted.model r)
  let S := r.movingInputs
  u.coordinateMoments r ⋏ g.determinantTests S (movingOrder r.tailOrder) (fieldDiscriminant S)

theorem inputs_of_coordinates (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.coordinateMoments r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.coordinateInput r u.s).globalInputs r := by
  let a := u.coordinateInput r u.s
  let v := a.generated r
  dsimp only [coordinateMoments] at h
  ipra_rcases h as ⟨left,right,bound⟩
  have level (side : Bool)
      (l : [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationLevel r v.data v.W v.s v.models v.args side) :=
    measurements_of_entries r v.data v.seeds v.W v.s v.models v.args side hN
      (errors_of_translations r v.data v.seeds v.W v.s v.models v.args side hN l)
  have gram := retained_of_identity r v.data u.reference u.clock v.W u.s u.models u.args hN left
  exact .andI (coordinate_ranks r u.data) (.andI (level true left)
    (.andI (level false right) (.andI gram bound)))

theorem global_of_coordinates (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.coordinateTests r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.coordinateInput r u.s).globalTests r := by
  have inputs := u.inputs_of_coordinates r hN h.andE₁
  dsimp only [globalInputs] at inputs
  ipra_rcases inputs as ⟨ranks,left,right,gram,bound⟩
  exact .andI ranks (.andI left (.andI right (.andI gram (.andI bound h.andE₂))))

variable (B : PTm 1)

def coordinateAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] (u.pairedSource R B).coordinateTests R

theorem paired_of_coordinates (y : PTm 1) (h : u.coordinateAt B y) :
    let R := (supplied y).actual cutoff y
    (u.coordinateInput R (u.seeded R B).s).pairedAt B y := by
  intro R
  have e : (u.coordinateInput R (u.seeded R B).s).pairedSource R B =
      (u.pairedSource R B).coordinateInput R (u.pairedSource R B).s := rfl
  dsimp only [pairedAt]
  rw [e]
  exact (u.pairedSource R B).global_of_coordinates R (le_add_left _ _) h

#print axioms inputs_of_coordinates
#print axioms global_of_coordinates
#print axioms paired_of_coordinates

end GaussianWitness

theorem rh_of_coordinate_sources (u v : GaussianWitness) (B C : PTm 1)
    (h : u.coordinateAt B cutoff) (k : v.coordinateAt C (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_paired_sources _ _ B C (u.paired_of_coordinates B cutoff h)
    (v.paired_of_coordinates C (two*cutoff) k)

#print axioms rh_of_coordinate_sources

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
