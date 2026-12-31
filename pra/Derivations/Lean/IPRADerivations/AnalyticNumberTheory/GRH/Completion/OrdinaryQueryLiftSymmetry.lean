import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftMultiplicity
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankOrbit

/-! # Reindexing the weighted projector sum between two last rows

If the rows agree at i and l, left translation by l i⁻¹ carries
the inputs of the first row to the corresponding inputs of the
second row. The right factor stays fixed throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 85000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at)
open LeanProofs.IPRA.Analysis.RationalFiniteSum (sum)
open LeanProofs.IPRA.Analysis.RationalPermutationSum
  (permutes reindexes reindexes_model reindex_at atIndex atImage reindex_weights sum_eq)
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args orbitShift orbit_reindex permutation)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (rankCount)
open PrincipalSlots (first second width places groupSize groupRow unitRow liftBody)

def PrincipalSlots.orbitData (x i l : PTm 1) :=
  orbitShift i l (args (inst1 first x) (inst1 second x) (inst1 width x) (inst1 places x))

open PrincipalSlots (orbitData)

variable {M : PRAModel} {z : M.V} {b x j r i l : PTm 1}
  (hi : dominatesAt M z x)
  (complete : Simultaneous M z (rankComparison codeRows codeIndex)
    (inst1 (rankCount cutoffCoordinate) x) b x)
  (hj : lt j (rowCount b x) ∈ theory M z) (hr : lt r (rowCount b x) ∈ theory M z)
  (g : lt i (groupSize x) ∈ theory M z) (h : lt l (groupSize x) ∈ theory M z)
  (hit : (inst2 (liftBody b x j b (unitRow x)) i (var 0) ≐
    inst2 (liftBody b x r b (unitRow x)) l (var 0)) ∈ theory M z)

include hi complete hj hr g h hit

theorem dominatesAt.lift_orbit_base :
    let n := groupSize x
    let u := orbitData x i l
    let F := fun s => liftBody b x s b (unitRow x)
    (permutes (permutation true) (permutation false) n u ⋏
      reindexes (F j) (F r) (permutation true) n (var 0) (var 0) u) ∈ theory M z := by
  have bd := hi.principal_parameters.1
  have p := ipra_fact [bd] => bd.andE₁.andE₁
  have q := ipra_fact [bd] => bd.andE₂.andE₁.andE₁
  exact orbit_reindex (d := inst1 width x) (f := inst1 places x)
    (F := liftBody b x j b (unitRow x)) (G := liftBody b x r b (unitRow x)) (y := var 0)
    p q g h (fun _ hk => hi.lift_equal_across complete hj hr g h hk hit)

theorem dominatesAt.lift_orbit_reindex {k : PTm 1} (hk : lt k (groupSize x) ∈ theory M z) :
    let F := fun s => liftBody b x s b (groupRow x k)
    reindexes (F j) (F r) (permutation true) (groupSize x) (var 0) (var 0) (orbitData x i l)
      ∈ theory M z := by
  have u := hi.lift_orbit_base complete hj hr g h hit
  dsimp only at u
  apply reindexes_model
  intro t ht
  have a := ipra_fact [u,ht] => range_at _ _ _ _ u.andE₁.andE₁ ht
  have e := ipra_fact [u,ht] => reindex_at u.andE₂ ht
  exact hi.lift_agree_right complete hj hr a ht hk e

theorem dominatesAt.lift_orbit_weighted {k : PTm 1} (hk : lt k (groupSize x) ∈ theory M z)
    (W : PTm 3) (a : PTm 1) :
    let F := fun s => liftBody b x s b (groupRow x k)
    let y := pairT (var 0) a
    (sum (atIndex W (F r)) (groupSize x) y ≐
      sum (atImage W (permutation false) (F j)) (groupSize x) (pairT (orbitData x i l) y))
      ∈ theory M z := by
  have u := hi.lift_orbit_base complete hj hr g h hit
  dsimp only at u
  ipra_derive [u,e := hi.lift_orbit_reindex complete hj hr g h hit hk]
  exact (sum_eq u.andE₁ (reindex_weights W a u.andE₁ e)).eqSymm

#print axioms dominatesAt.lift_orbit_base
#print axioms dominatesAt.lift_orbit_reindex
#print axioms dominatesAt.lift_orbit_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
