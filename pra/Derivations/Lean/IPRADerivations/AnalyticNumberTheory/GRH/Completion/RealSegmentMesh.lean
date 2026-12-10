import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacterMargin

/-!
# The mesh on the real segment

Data, programs of one datum `x`: the chart level `J(x)`, a mesh denominator `S(x) ≥ 1` and a
starting numerator `a₀(x)`. The mesh points are the chart points of the real points
`(a₀ − i)/S`:

    `meshPoint J S a₀ (i, x) = centeredVertex J(x) S(x) 0 (a₀(x) ∸ i) 0`,

so `c(i+1) = c(i) − h` with `h = radiusPoint 1 S(x)`, the chart image `1/S` of the real step `1/S`
(the chart is a translation). Let `Nm` be the number of steps and assume

    `S + 2·Nm ≤ 2·a₀`   (the last point `(a₀ − Nm)/S` is at least `1/2`),   `a₀ ≤ 4·S`.

* `mesh_point_at`: the value of the program;
* `mesh_start`: if `S(x) = (N+1)·r` and `a₀(x) = N·r` with `r ≥ 1`, then
  `c(0, x) ≐ belowOne J N`, the chart point of `1 − 1/(N+1)` (`r` is the refinement of the mesh:
  the real step is `1/((N+1)·r)`);
* `mesh_position`: for `i ≤ Nm` the point `c(i, x)` is canonical and
  `|c(i, x)| ≤ (8·anchor J − 4)/8`;
* `mesh_step`: `c(i, x) − h ≐ c(i+1, x)` for `i < a₀(x)`;
* `mesh_schema`: `MarginFamilyCharacterMargin.pointSchema` for the mesh, with the radii
  `Rn = 16·(8·anchor J − 4)` (over `128`) and `Rp = 8·anchor J − 4` (over `8`) for which
  `RealSegmentVertex.fit_nonprincipal`, `fit_principal` are the two radius inequalities at
  `Dc = 8`;
* `step_bounded`: `|h| ≤ 1/S`.

Not proved here (explicit hypotheses): `1 ≤ S(x)`, the two inequalities on `Nm`, `a₀`, `S`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentMesh

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (subst_centeredVertex centered_vertex_scale)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open MarginStepPropagation (lift)
open MarginStepClosedForm (lift_subst)
open MarginFamilyCharacterMargin (pointStage pointSchema)
open KappaLinkCollar (belowOne)
open RealSegmentVertex (vertex_congr real_vertex_canonical real_vertex_bound real_step real_inner)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- **The mesh on the real axis**: the chart point of `(a₀(x) − i)/S(x)`, in the variables
`(i, x)`. -/
def meshPoint (J S a0 : PTm 1) : PTm 2 :=
  centeredVertex (lift J) (lift S) zero (monus (lift a0) (var 0)) zero

theorem mesh_point_at (J S a0 : PTm 1) (i x : PTm n) :
    inst2 (meshPoint J S a0) i x =
      centeredVertex (inst1 J x) (inst1 S x) zero (monus (inst1 a0 x) i) zero := by
  simp [meshPoint, inst2, subst_centeredVertex, lift_subst]

/-- **The first mesh point is the chart point of `1 − 1/(N+1)`.** -/
theorem mesh_start (J S a0 : PTm 1) (N r x : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ succ N*r) (ea : Γ ⊢[PRAAx] inst1 a0 x ≐ N*r) :
    Γ ⊢[PRAAx] inst2 (meshPoint J S a0) zero x ≐ belowOne (inst1 J x) N := by
  rw [mesh_point_at]
  exact (vertex_congr (.eqRefl _) eS (.eqRefl zero) ((monus_zero _).eqTrans ea)
    (zero_mul r).eqSymm).eqTrans
      (centered_vertex_scale (inst1 J x) (succ N) zero N zero r (Common.one_le_succ N) hr).eqSymm

/-- `S ≤ 2·(a₀ ∸ i)` for `i ≤ Nm`, from `S + 2·Nm ≤ 2·a₀`. -/
theorem mesh_index (S a0 Nm i : PTm n) (cut : Γ ⊢[PRAAx] le (S+two*Nm) (two*a0))
    (hi : Γ ⊢[PRAAx] le i Nm) : Γ ⊢[PRAAx] le S (two*monus a0 i) := by
  have h2 : Γ ⊢[PRAAx] le (two*i) (two*a0) := by ipra_le sl cut + 2 * sl hi + 𝔞 S
  have e := natEq (eq_add_of_le (Common.mul_cancel_le Common.one_le_two h2))
  ipra_le sl cut + 2 * sl hi with 2 * e

theorem steps_le_start (S a0 Nm : PTm n) (cut : Γ ⊢[PRAAx] le (S+two*Nm) (two*a0)) :
    Γ ⊢[PRAAx] le Nm a0 :=
  Common.mul_cancel_le Common.one_le_two (by ipra_le sl cut + 𝔞 S)

/-- **The position of the mesh points.** -/
theorem mesh_position (J S a0 : PTm 1) (Nm i x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x)) (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] canonical (inst2 (meshPoint J S a0) i x) ⋏
      bounded (inst2 (meshPoint J S a0) i x) (monus (num 8*anchor (inst1 J x)) (num 4))
        (num 8) := by
  rw [mesh_point_at]
  exact .andI (real_vertex_canonical _ _ _ hS)
    (real_vertex_bound _ _ _ hS (mesh_index _ _ _ _ cut hi)
      (le_trans (Common.monus_le_self _ _) hr))

/-- **The step equation of the mesh.** -/
theorem mesh_step (J S a0 : PTm 1) (i x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (hi : Γ ⊢[PRAAx] lt i (inst1 a0 x)) :
    Γ ⊢[PRAAx] qsub (inst2 (meshPoint J S a0) i x) (radiusPoint one (inst1 S x)) ≐
      inst2 (meshPoint J S a0) (succ i) x := by
  rw [mesh_point_at, mesh_point_at]
  exact (qsub_congr
      (vertex_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.monus_succ_of_lt hi) (.eqRefl _))
      (.eqRefl _)).eqTrans
    (real_step _ _ (monus (inst1 a0 x) (succ i)) hS)

/-- `|h| ≤ 1/S`. -/
theorem step_bounded (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (radiusPoint one S) one S := radius_bounded one S hS

/-- The mesh hypotheses at one index `i < Nm`. -/
theorem mesh_stage (J S a0 : PTm 1) (Nm i x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x)) (hi : Γ ⊢[PRAAx] lt i Nm) :
    Γ ⊢[PRAAx] pointStage (meshPoint J S a0) (radiusPoint one (inst1 S x))
      (num 16*monus (num 8*anchor (inst1 J x)) (num 4)) (monus (num 8*anchor (inst1 J x)) (num 4))
      i x := by
  have pos := mesh_position J S a0 Nm i x hS cut hr (le_of_lt hi)
  unfold pointStage
  exact .andI (mesh_step J S a0 i x hS (lt_of_lt_of_le hi (steps_le_start _ _ _ cut)))
    (.andI pos.andE₁ (.andI (real_inner _ _ pos.andE₂) pos.andE₂))

/-- **The mesh on the real segment satisfies `pointSchema`.** -/
theorem mesh_schema (J S a0 : PTm 1) (Nm x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x)) :
    Γ ⊢[PRAAx] pointSchema (meshPoint J S a0) (radiusPoint one (inst1 S x))
      (num 16*monus (num 8*anchor (inst1 J x)) (num 4)) (monus (num 8*anchor (inst1 J x)) (num 4))
      Nm x := by
  unfold pointSchema
  ipra_enter [hlt] with [hS, cut, hr] using [subst_radiusPoint, subst_anchor]
  exact mesh_stage J S a0 _ (var 0) _ hS cut hr hlt

#print axioms mesh_start
#print axioms mesh_position
#print axioms mesh_step
#print axioms mesh_schema

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentMesh
