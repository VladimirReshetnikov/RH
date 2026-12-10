import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumStage

/-!
# The points of a vertical mesh as the centres of one continuation path

Notation of `VerticalSegmentMesh`: `vertPoint J S a1` is the mesh going up from the foot
`a₁(x)/S(x)` with the step `√−1/S(x)` (`vert_step`: `c(i,x) − upStep S(x) ≐ c(i+1,x)`), and
`mirrorPoint J S a1` the mesh going down (`mirror_step_at`). A path of the agreement chain has the
centres `c(t,x)` with `c(t,x) + μ(x)/2 ≐ c(t+1,x)` (`PoleSumStage.pathSteps μ c T x`).

* `meshVector u = (−u)·2`: the step vector whose half is `−u`; `half_mesh_vector`:
  `c + meshVector u·(1/2) ≐ c − u`;
* `upVector S`, `downVector S`: the programs `meshVector (upStep S)`, `meshVector (downStep S)` of
  the datum;
* `vert_path_steps`: **`pathSteps (upVector S) (vertPoint J S a1) T x`**: with the step vector
  `μ = −2·upStep S` the centre of the stage `t` of the path that starts at the foot is the mesh
  point `t`, for every number `T` of stages;
* `mirror_path_steps`: the same for the mesh going down.

So ONE path from the foot has all the mesh points as its centres, and the chain of length `T = i`
ends at the mesh point `i`.

Not proved here: `1 ≤ S(x)`. Nothing is said about the size of the step against the separation of
the centres from the roots, nor about the direction `v` with `upVector S(x) ≐ μ_real·v` for the
step vector `μ_real` of a real path ending at the foot.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAgreementMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (qadd qmul subst_qmul)
open GaussianRationalMetric (qsub qnegative subst_qnegative)
open PoleSumStage (pathSteps)
open VerticalSegmentVertex (upStep downStep subst_upStep subst_downStep)
open VerticalSegmentMesh (vertPoint mirrorPoint vert_step mirror_step_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The step vector whose half is `−u`: `(−u)·2`. -/
def meshVector (u : PTm n) : PTm n := qmul (qnegative u) (radiusPoint two one)
ipra_subst meshVector [subst_qmul, subst_qnegative, subst_radiusPoint]

/-- `c + meshVector u·(1/2) ≐ c − u`. -/
theorem half_mesh_vector (c u : PTm n) :
    Γ ⊢[PRAAx] qadd c (qmul (meshVector u) LogDerivGermOverlap.half) ≐ qsub c u := by
  unfold meshVector LogDerivGermOverlap.half
  ipra_gauss_eq

/-- The step vector of the mesh going up, as a program of the datum. -/
def upVector (S : PTm 1) : PTm 1 := meshVector (upStep S)

/-- The step vector of the mesh going down, as a program of the datum. -/
def downVector (S : PTm 1) : PTm 1 := meshVector (downStep S)

theorem up_vector_at (S : PTm 1) (x : PTm n) :
    inst1 (upVector S) x = meshVector (upStep (inst1 S x)) := by
  simp only [upVector, inst1, subst_meshVector, subst_upStep]

theorem down_vector_at (S : PTm 1) (x : PTm n) :
    inst1 (downVector S) x = meshVector (downStep (inst1 S x)) := by
  simp only [downVector, inst1, subst_meshVector, subst_downStep]

/-- One step of the path along the mesh going up. -/
theorem vert_mesh_step (J S a1 : PTm 1) (i x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x)) :
    Γ ⊢[PRAAx] qadd (inst2 (vertPoint J S a1) i x)
        (qmul (inst1 (upVector S) x) LogDerivGermOverlap.half) ≐
      inst2 (vertPoint J S a1) (succ i) x := by
  rw [up_vector_at]
  exact (half_mesh_vector _ _).eqTrans (vert_step J S a1 i x hS)

/-- One step of the path along the mesh going down. -/
theorem mirror_mesh_step (J S a1 : PTm 1) (i x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x)) :
    Γ ⊢[PRAAx] qadd (inst2 (mirrorPoint J S a1) i x)
        (qmul (inst1 (downVector S) x) LogDerivGermOverlap.half) ≐
      inst2 (mirrorPoint J S a1) (succ i) x := by
  rw [down_vector_at]
  exact (half_mesh_vector _ _).eqTrans (mirror_step_at J S a1 i x hS)

/-- **The points of the mesh going up are the centres of one path** with the step vector
`−2·upStep S`. -/
theorem vert_path_steps (J S a1 : PTm 1) (T x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x)) :
    Γ ⊢[PRAAx] pathSteps (upVector S) (vertPoint J S a1) T x := by
  unfold pathSteps
  ipra_enter [_hlt] with [hS] using [subst_inst1]
  exact vert_mesh_step J S a1 (var 0) (Syn.shift x) hS

/-- **The points of the mesh going down are the centres of one path** with the step vector
`−2·downStep S`. -/
theorem mirror_path_steps (J S a1 : PTm 1) (T x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x)) :
    Γ ⊢[PRAAx] pathSteps (downVector S) (mirrorPoint J S a1) T x := by
  unfold pathSteps
  ipra_enter [_hlt] with [hS] using [subst_inst1]
  exact mirror_mesh_step J S a1 (var 0) (Syn.shift x) hS

#print axioms half_mesh_vector
#print axioms vert_path_steps
#print axioms mirror_path_steps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAgreementMesh
