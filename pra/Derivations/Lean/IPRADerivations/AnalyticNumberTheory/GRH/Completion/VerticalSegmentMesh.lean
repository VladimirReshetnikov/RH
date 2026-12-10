import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentMesh

/-!
# The vertical mesh above (and below) a point of the real segment

Data, programs of one datum `x`: the chart level `J(x)`, a mesh denominator `S(x) ≥ 1` and the
numerator `a₁(x)` of the real part `σ = a₁/S`. The mesh points are the chart points of
`σ + (i/S)·√−1` and of their mirror images:

    `vertPoint J S a₁ (i, x)   = centeredVertex J(x) S(x) 0 a₁(x) i`,
    `mirrorPoint J S a₁ (i, x) = mirrorVertex J(x) S(x) a₁(x) i`,

so `c(i+1) = c(i) − h` with the purely imaginary steps `h = upStep S(x) = −√−1/S` and
`h = downStep S(x) = √−1/S` of modulus `1/S`. There is no condition on the index in the step
equation (the mesh goes up indefinitely); the position is where the height enters.

With `d = 2·a₁ − S` (`σ − 1/2 = d/(2S)`), `a₁ ≤ 4S` and the room at the last index

    `4·Nm² + d² + 2·d·S ≤ 4·d·S·anchor J`
        (`⟺ (Nm/S)² ≤ (σ − 1/2)·(2·anchor J − σ − 1/2)`, see `VerticalSegmentVertex`),

every mesh point `i ≤ Nm` is canonical and has `|c(i, x)| ≤ (8·anchor J − 4)/8`: the SAME radii
`Rn = 16·(8·anchor J − 4)` (over `128`), `Rp = 8·anchor J − 4` (over `8`) and the same radius
denominator `Dc = 8` as on the real segment, for which `RealSegmentVertex.fit_nonprincipal` and
`fit_principal` are the two radius inequalities of `character_margin_floor`.

* `vert_point_at`, `mirror_point_at`: the values of the programs;
* `vert_foot`: if `S(x) = S₀·m` and `a₁(x) = (a₀ ∸ j₀)·m` (`m ≥ 1` the refinement of the vertical
  mesh relative to a real mesh `meshPoint J S₀ a₀`), then
  `vertPoint J S a₁ (0, x) ≐ meshPoint J S₀ a₀ (j₀, x)`; `vert_foot_same` is the case `m = 1`;
* `mirror_foot_at`: `mirrorPoint J S a₁ (0, x) ≐ vertPoint J S a₁ (0, x)`;
* `room_mono`: the room at `Nm` gives the room at every `i ≤ Nm`;
* `vert_position`, `mirror_position`: canonical and `|c(i, x)| ≤ (8·anchor J − 4)/8`;
* `vert_step`, `mirror_step_at`: the step equations;
* `vert_schema`, `mirror_schema`: `MarginFamilyCharacterMargin.pointSchema` for the two meshes.

Not proved here (explicit hypotheses): `1 ≤ S(x)`, `2·a₁(x) = S(x) + d`, `a₁(x) ≤ 4·S(x)`, and
the room at `Nm` (`VerticalSegmentVertex.room_of_gap` gives it from `σ − 1/2 ≥ 1/m`,
`Nm ≤ U·S`, `U²·m ≤ 2047·(J+12)²`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentMesh

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (subst_centeredVertex centered_vertex_scale)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded qsub)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open MarginStepPropagation (lift)
open MarginStepClosedForm (lift_subst)
open MarginFamilyCharacterMargin (pointStage pointSchema)
open RealSegmentVertex (vertex_congr real_inner)
open RealSegmentMesh (meshPoint mesh_point_at)
open VerticalSegmentVertex (upStep downStep subst_upStep subst_downStep mirrorVertex
  subst_mirrorVertex vertical_vertex_canonical mirror_vertex_canonical vertical_step mirror_step
  mirror_foot vertical_vertex_bound mirror_vertex_bound)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- **The mesh going up**: the chart point of `a₁(x)/S(x) + (i/S(x))·√−1`, in the variables
`(i, x)`. -/
def vertPoint (J S a1 : PTm 1) : PTm 2 :=
  centeredVertex (lift J) (lift S) zero (lift a1) (var 0)

/-- **The mesh going down**: the chart point of `a₁(x)/S(x) − (i/S(x))·√−1`. -/
def mirrorPoint (J S a1 : PTm 1) : PTm 2 :=
  mirrorVertex (lift J) (lift S) (lift a1) (var 0)

theorem vert_point_at (J S a1 : PTm 1) (i x : PTm n) :
    inst2 (vertPoint J S a1) i x = centeredVertex (inst1 J x) (inst1 S x) zero (inst1 a1 x) i := by
  simp [vertPoint, inst2, subst_centeredVertex, lift_subst]

theorem mirror_point_at (J S a1 : PTm 1) (i x : PTm n) :
    inst2 (mirrorPoint J S a1) i x = mirrorVertex (inst1 J x) (inst1 S x) (inst1 a1 x) i := by
  simp [mirrorPoint, inst2, subst_mirrorVertex, lift_subst]

/-! ### The foot -/

/-- **The foot of the vertical mesh is a point of the real mesh**, for a vertical mesh `m` times
finer than the real one. -/
theorem vert_foot (J S a1 S0 a0 : PTm 1) (j0 m x : PTm n)
    (hS0 : Γ ⊢[PRAAx] le one (inst1 S0 x)) (hm : Γ ⊢[PRAAx] le one m)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m) :
    Γ ⊢[PRAAx] inst2 (vertPoint J S a1) zero x ≐ inst2 (meshPoint J S0 a0) j0 x := by
  rw [vert_point_at, mesh_point_at]
  exact (vertex_congr (.eqRefl _) eS (.eqRefl zero) ea (zero_mul m).eqSymm).eqTrans
    (centered_vertex_scale (inst1 J x) (inst1 S0 x) zero (monus (inst1 a0 x) j0) zero m hS0
      hm).eqSymm

/-- The same for equal mesh denominators. -/
theorem vert_foot_same (J S a1 a0 : PTm 1) (j0 x : PTm n)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0) :
    Γ ⊢[PRAAx] inst2 (vertPoint J S a1) zero x ≐ inst2 (meshPoint J S a0) j0 x := by
  rw [vert_point_at, mesh_point_at]
  exact vertex_congr (.eqRefl _) (.eqRefl _) (.eqRefl zero) ea (.eqRefl zero)

/-- **The two vertical meshes have the same foot.** -/
theorem mirror_foot_at (J S a1 : PTm 1) (x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x)) :
    Γ ⊢[PRAAx] inst2 (mirrorPoint J S a1) zero x ≐ inst2 (vertPoint J S a1) zero x := by
  rw [vert_point_at, mirror_point_at]
  exact mirror_foot _ _ _ hS

/-! ### The position -/

/-- The room at the last index gives the room at every earlier index. -/
theorem room_mono (J S d Nm i : PTm n) (hi : Γ ⊢[PRAAx] le i Nm)
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*S)) (num 4*(d*(S*anchor J)))) :
    Γ ⊢[PRAAx] le (num 4*(i*i)+d*d+two*(d*S)) (num 4*(d*(S*anchor J))) := by
  have h2 := Common.mul_le_mul hi hi
  ipra_le sl room + 4 * sl h2

/-- **The position of the points of the mesh going up.** -/
theorem vert_position (J S a1 : PTm 1) (Nm i x d : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
    (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] canonical (inst2 (vertPoint J S a1) i x) ⋏
      bounded (inst2 (vertPoint J S a1) i x) (monus (num 8*anchor (inst1 J x)) (num 4))
        (num 8) := by
  rw [vert_point_at]
  exact .andI (vertical_vertex_canonical _ _ _ _ hS)
    (vertical_vertex_bound _ _ _ _ d hS ed hr (room_mono _ _ _ _ _ hi room))

/-- **The position of the points of the mesh going down.** -/
theorem mirror_position (J S a1 : PTm 1) (Nm i x d : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
    (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] canonical (inst2 (mirrorPoint J S a1) i x) ⋏
      bounded (inst2 (mirrorPoint J S a1) i x) (monus (num 8*anchor (inst1 J x)) (num 4))
        (num 8) := by
  rw [mirror_point_at]
  exact .andI (mirror_vertex_canonical _ _ _ _ hS)
    (mirror_vertex_bound _ _ _ _ d hS ed hr (room_mono _ _ _ _ _ hi room))

/-! ### The step -/

/-- **The step equation of the mesh going up.** -/
theorem vert_step (J S a1 : PTm 1) (i x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x)) :
    Γ ⊢[PRAAx] qsub (inst2 (vertPoint J S a1) i x) (upStep (inst1 S x)) ≐
      inst2 (vertPoint J S a1) (succ i) x := by
  rw [vert_point_at, vert_point_at]
  exact vertical_step _ _ _ _ hS

/-- **The step equation of the mesh going down.** -/
theorem mirror_step_at (J S a1 : PTm 1) (i x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x)) :
    Γ ⊢[PRAAx] qsub (inst2 (mirrorPoint J S a1) i x) (downStep (inst1 S x)) ≐
      inst2 (mirrorPoint J S a1) (succ i) x := by
  rw [mirror_point_at, mirror_point_at]
  exact mirror_step _ _ _ _ hS

/-! ### The mesh schema -/

theorem vert_stage (J S a1 : PTm 1) (Nm i x d : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
    (hi : Γ ⊢[PRAAx] lt i Nm) :
    Γ ⊢[PRAAx] pointStage (vertPoint J S a1) (upStep (inst1 S x))
      (num 16*monus (num 8*anchor (inst1 J x)) (num 4)) (monus (num 8*anchor (inst1 J x)) (num 4))
      i x := by
  have pos := vert_position J S a1 Nm i x d hS ed hr room (le_of_lt hi)
  unfold pointStage
  exact .andI (vert_step J S a1 i x hS)
    (.andI pos.andE₁ (.andI (real_inner _ _ pos.andE₂) pos.andE₂))

theorem mirror_stage (J S a1 : PTm 1) (Nm i x d : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
    (hi : Γ ⊢[PRAAx] lt i Nm) :
    Γ ⊢[PRAAx] pointStage (mirrorPoint J S a1) (downStep (inst1 S x))
      (num 16*monus (num 8*anchor (inst1 J x)) (num 4)) (monus (num 8*anchor (inst1 J x)) (num 4))
      i x := by
  have pos := mirror_position J S a1 Nm i x d hS ed hr room (le_of_lt hi)
  unfold pointStage
  exact .andI (mirror_step_at J S a1 i x hS)
    (.andI pos.andE₁ (.andI (real_inner _ _ pos.andE₂) pos.andE₂))

/-- **The mesh going up satisfies `pointSchema`.** -/
theorem vert_schema (J S a1 : PTm 1) (Nm x d : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x))))) :
    Γ ⊢[PRAAx] pointSchema (vertPoint J S a1) (upStep (inst1 S x))
      (num 16*monus (num 8*anchor (inst1 J x)) (num 4)) (monus (num 8*anchor (inst1 J x)) (num 4))
      Nm x := by
  unfold pointSchema
  ipra_enter [hlt] with [hS, ed, hr, room] using [subst_upStep, subst_anchor]
  exact vert_stage J S a1 _ (var 0) _ _ hS ed hr room hlt

/-- **The mesh going down satisfies `pointSchema`.** -/
theorem mirror_schema (J S a1 : PTm 1) (Nm x d : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x))))) :
    Γ ⊢[PRAAx] pointSchema (mirrorPoint J S a1) (downStep (inst1 S x))
      (num 16*monus (num 8*anchor (inst1 J x)) (num 4)) (monus (num 8*anchor (inst1 J x)) (num 4))
      Nm x := by
  unfold pointSchema
  ipra_enter [hlt] with [hS, ed, hr, room] using [subst_downStep, subst_anchor]
  exact mirror_stage J S a1 _ (var 0) _ _ hS ed hr room hlt

#print axioms vert_foot
#print axioms mirror_foot_at
#print axioms vert_position
#print axioms mirror_position
#print axioms vert_step
#print axioms mirror_step_at
#print axioms vert_schema
#print axioms mirror_schema

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentMesh
