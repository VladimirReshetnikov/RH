import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentMesh

/-!
# The vertical meshes in the fine position format

The meshes of `VerticalSegmentMesh` (`vertPoint J S a₁`, the chart points of `σ + (i/S)·√−1`,
`σ = a₁/S`, and `mirrorPoint J S a₁`, their mirror images; steps `upStep S = −√−1/S`,
`downStep S = √−1/S`), with the position of the points stated in the fine format of
`FinePositionCaps`: `Bp = 16`,

    `Rp = 16·anchor J − 7` (over `16`),    `Rn = 8·(16·anchor J − 7)` (over `128`),

the disk `|c| ≤ anchor J − 7/16`, for caps of radius `1/16` (`Dc = 16`;
`FinePositionVertex.fit_fine_principal`, `fit_fine_nonprincipal` are the two radius
inequalities).

The room condition of `VerticalSegmentMesh.vert_schema`
(`4·Nm² + d² + 2·d·S ≤ 4·d·S·anchor J`, false at `σ = 1/2`) is replaced by

    `Nm ≤ U·S`   and   `U² ≤ 127·(J+12)²`,

which does not involve the real part: it holds for every `1/2 ≤ σ ≤ 4` (`2·a₁ = S + d`,
`a₁ ≤ 4·S`), in particular ON the critical line (`d = 0`), at all heights up to `U`
(`U = 11·(J+12)` is admissible, `FinePositionVertex.tall_of_eleven`).

## Results

* `fine_vert_position`, `fine_mirror_position`: every mesh point `i ≤ Nm` is canonical and has
  `|c(i, x)| ≤ (16·anchor J − 7)/16`;
* `fine_vert_stage`, `fine_mirror_stage`, and `fine_vert_schema`, `fine_mirror_schema`:
  `FinePositionCaps.finePointSchema` for the two meshes, with the radii above.

Not proved here (explicit hypotheses): `1 ≤ S(x)`, `2·a₁(x) = S(x) + d`, `a₁(x) ≤ 4·S(x)`,
`Nm ≤ U·S(x)`, `U² ≤ 127·(J(x)+12)²`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open VerticalSegmentVertex (upStep downStep subst_upStep subst_downStep
  vertical_vertex_canonical mirror_vertex_canonical)
open VerticalSegmentMesh (vertPoint mirrorPoint vert_point_at mirror_point_at vert_step
  mirror_step_at)
open FinePositionCaps (finePointStage finePointSchema)
open FinePositionVertex (fine_vertex_bound fine_mirror_bound fine_inner)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- An index of a mesh of at most `U·S` steps is at most `U·S`. -/
theorem index_height (S Nm i U : PTm n) (hNmS : Γ ⊢[PRAAx] le Nm (U*S))
    (hi : Γ ⊢[PRAAx] le i Nm) : Γ ⊢[PRAAx] le i (U*S) := le_trans hi hNmS

/-! ### The position -/

/-- **The position of the points of the mesh going up**, for every real part in `[1/2, 4]`. -/
theorem fine_vert_position (J S a1 : PTm 1) (Nm i x d U : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hU : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] canonical (inst2 (vertPoint J S a1) i x) ⋏
      bounded (inst2 (vertPoint J S a1) i x) (monus (num 16*anchor (inst1 J x)) (num 7))
        (num 16) := by
  rw [vert_point_at]
  exact .andI (vertical_vertex_canonical _ _ _ _ hS)
    (fine_vertex_bound _ _ _ _ d U hS ed hr (index_height _ _ _ _ hNmS hi) hU)

/-- **The position of the points of the mesh going down**, for every real part in `[1/2, 4]`. -/
theorem fine_mirror_position (J S a1 : PTm 1) (Nm i x d U : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hU : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] canonical (inst2 (mirrorPoint J S a1) i x) ⋏
      bounded (inst2 (mirrorPoint J S a1) i x) (monus (num 16*anchor (inst1 J x)) (num 7))
        (num 16) := by
  rw [mirror_point_at]
  exact .andI (mirror_vertex_canonical _ _ _ _ hS)
    (fine_mirror_bound _ _ _ _ d U hS ed hr (index_height _ _ _ _ hNmS hi) hU)

/-! ### The mesh schema -/

theorem fine_vert_stage (J S a1 : PTm 1) (Nm i x d U : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hU : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hi : Γ ⊢[PRAAx] lt i Nm) :
    Γ ⊢[PRAAx] finePointStage (vertPoint J S a1) (upStep (inst1 S x))
      (num 8*monus (num 16*anchor (inst1 J x)) (num 7))
      (monus (num 16*anchor (inst1 J x)) (num 7)) (num 16) i x := by
  have pos := fine_vert_position J S a1 Nm i x d U hS ed hr hNmS hU (le_of_lt hi)
  unfold finePointStage
  exact .andI (vert_step J S a1 i x hS)
    (.andI pos.andE₁ (.andI (fine_inner _ _ pos.andE₂) pos.andE₂))

theorem fine_mirror_stage (J S a1 : PTm 1) (Nm i x d U : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hU : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hi : Γ ⊢[PRAAx] lt i Nm) :
    Γ ⊢[PRAAx] finePointStage (mirrorPoint J S a1) (downStep (inst1 S x))
      (num 8*monus (num 16*anchor (inst1 J x)) (num 7))
      (monus (num 16*anchor (inst1 J x)) (num 7)) (num 16) i x := by
  have pos := fine_mirror_position J S a1 Nm i x d U hS ed hr hNmS hU (le_of_lt hi)
  unfold finePointStage
  exact .andI (mirror_step_at J S a1 i x hS)
    (.andI pos.andE₁ (.andI (fine_inner _ _ pos.andE₂) pos.andE₂))

/-- **The mesh going up satisfies `finePointSchema`**, for every real part in `[1/2, 4]` and
`Nm ≤ U·S` steps, `U² ≤ 127·(J+12)²`. -/
theorem fine_vert_schema (J S a1 : PTm 1) (Nm x d U : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hU : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12)))) :
    Γ ⊢[PRAAx] finePointSchema (vertPoint J S a1) (upStep (inst1 S x))
      (num 8*monus (num 16*anchor (inst1 J x)) (num 7))
      (monus (num 16*anchor (inst1 J x)) (num 7)) (num 16) Nm x := by
  unfold finePointSchema
  ipra_enter [hlt] with [hS, ed, hr, hNmS, hU] using [subst_upStep, subst_anchor]
  exact fine_vert_stage J S a1 _ (var 0) _ _ _ hS ed hr hNmS hU hlt

/-- **The mesh going down satisfies `finePointSchema`.** -/
theorem fine_mirror_schema (J S a1 : PTm 1) (Nm x d U : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hU : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12)))) :
    Γ ⊢[PRAAx] finePointSchema (mirrorPoint J S a1) (downStep (inst1 S x))
      (num 8*monus (num 16*anchor (inst1 J x)) (num 7))
      (monus (num 16*anchor (inst1 J x)) (num 7)) (num 16) Nm x := by
  unfold finePointSchema
  ipra_enter [hlt] with [hS, ed, hr, hNmS, hU] using [subst_downStep, subst_anchor]
  exact fine_mirror_stage J S a1 _ (var 0) _ _ _ hS ed hr hNmS hU hlt

#print axioms fine_vert_position
#print axioms fine_mirror_position
#print axioms fine_vert_schema
#print axioms fine_mirror_schema

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionMesh
