import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaStage

/-!
# `twoSidedSchema` on the vertical meshes from the hypotheses of the paths along them

Notation of `VerticalSchemaStage`, `VerticalSegmentSchema`, `FinePositionVertical`. ONE path from
the foot runs along the vertical mesh: its centres are the mesh points `c(t, x)`,
`c = vertPoint J S a₁` with the step vector `upVector S` (`VerticalAgreementMesh.vert_path_steps`),
resp. `c = mirrorPoint J S a₁` with `downVector S`. The datum `x` of the path is the datum of the
mesh. For the mesh point `i` the chain has `T = i` stages.

## The schema

`verticalSchema … c … μm δm q J k kp (35 scalars) U V F₀ N Dn Nm x`: for every `i < Nm`,
IF `allBelow (tableValue (familyTable …) c) μm δm i x` (the antecedent of `twoSidedSchema`,
literally) THEN `VerticalSchemaStage.verticalStage` at the index `i`. The 35 scalar parameters of
`two_sided_at_vertical_stage` other than `U`, `V` (separation, bounds, caps, the precision `P`,
the constants of the bound) are terms `PTm (n+1)` over the index variable `var 0`: they may depend
on the mesh point. A program `p : PTm 2` of `(i, x)` is used as `inst2 p (var 0) (Syn.shift x)`,
a term `t` of the outer context as `Syn.shift t`; the precision
`horizon D (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)` of `VerticalSchemaHorizon` is of
neither form in general, which is why the scalars are not programs. `U`, `V`, `F₀`, the uniform
bound `N/Dn`, `Nm` and `x` are terms of the outer context.

The schema is DOUBLY indexed: `verticalStage` at `i` contains the three schemas
`verticalInputs`, `vertRestInputs`, `clockInputs` over the stages `t < i`, at the demands
`horizon D i P (t+1) x`, and the starting agreement at the demand `horizon D i P 0 x`, with `P`
the precision at the index `i`. No substitution lemma is stated for `verticalStage` and
`verticalSchema` (none is needed: the schema is eliminated at the bound variable by
`Prf.allOpen`, `schema_apply`).

## Results

* `up_vector_bounded`, `down_vector_bounded`: `|upVector S(x)| ≤ 2/S(x)` (`U = 1·2`,
  `V = S(x)`);
* `schema_apply`: a schema `∀ i, A ⟶ B ⟶ φ` and `∀ i, A ⟶ B ⟶ φ ⟶ ψ` give `∀ i, A ⟶ B ⟶ ψ`;
* `two_sided_schema_of_vertical`: **`verticalSchema` on the mesh going up gives
  `twoSidedSchema (vertPoint J S a₁) μ δ q J k kp N Dn Nm x`** for the margin programs `μ`, `δ` of
  `FinePositionVertical.fine_vertical_margin` (closed form, `Dc = 16`), with
  `F₀ = sepDen q(x) J(x) D(x) Gn(x) U`. Derived inside, at every index: the steps of the path,
  `canonical`, the bound of the step vector, and the separation `1/F₀` of all centres `j ≤ i`
  from the untwisted list (from `allBelow`);
* `two_sided_schema_of_mirror`: the same on the mesh going down;
* `fine_vertical_margin_of_schema`, `fine_mirror_margin_of_schema`: **the margin
  `|P(c(j, x))| ≥ a/(D·2·4^(U·(G+1)))` at every point `j ≤ Nm` of the two vertical meshes**, i.e.
  `FinePositionVertical.fine_vertical_margin` / `fine_mirror_margin` with `bounds` replaced by
  `verticalSchema`.

Not proved here: `verticalSchema` (every conjunct of `verticalStage` at every mesh point, under
the margins at the earlier points); the identification
`Ru(x) ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)` (an outer hypothesis:
it does not depend on the mesh point); the hypotheses of `fine_vertical_margin` on the mesh and
the constants.
-/

set_option autoImplicit false
set_option maxHeartbeats 6400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_append)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product_one_right bounded_negative)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open FarRightSums (ordinals untwistedRoots)
open MarginStepInduction (allBelow)
open MarginStepPropagation (tableValue)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (familyTable transferNum transferDen)
open MarginFamilyCharacters (charTableF charData charCap subst_charCap)
open MarginFamilyCharacterMargin (characterTable)
open RealSegmentMargin (closeNum)
open VerticalSegmentVertex (up_step_bounded down_step_bounded)
open VerticalSegmentMesh (vertPoint mirrorPoint)
open VerticalSegmentSchema (twoSidedStage twoSidedSchema)
open VerticalAgreementMesh (meshVector upVector downVector up_vector_at down_vector_at
  vert_path_steps mirror_path_steps)
open FinePositionMesh (fine_vert_position fine_mirror_position)
open FinePositionVertical (fine_mesh_positive fine_vertical_margin fine_mirror_margin)
open VerticalSchemaApart (sepDen subst_sepDen sep_den_positive vert_path_apart mirror_path_apart)
open VerticalSchemaStage (verticalStage two_sided_stage_of_vertical)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The step vectors -/

/-- `|upVector S(x)| ≤ 2/S(x)`. -/
theorem up_vector_bounded (S : PTm 1) (x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x)) :
    Γ ⊢[PRAAx] bounded (inst1 (upVector S) x) (one*two) (inst1 S x) := by
  rw [up_vector_at]; unfold meshVector
  exact bounded_product_one_right hS (bounded_negative _ _ _ hS (up_step_bounded _ hS))
    (radius_bounded two one (le_refl one))

/-- `|downVector S(x)| ≤ 2/S(x)`. -/
theorem down_vector_bounded (S : PTm 1) (x : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x)) :
    Γ ⊢[PRAAx] bounded (inst1 (downVector S) x) (one*two) (inst1 S x) := by
  rw [down_vector_at]; unfold meshVector
  exact bounded_product_one_right hS (bounded_negative _ _ _ hS (down_step_bounded _ hS))
    (radius_bounded two one (le_refl one))

/-! ### Schemas -/

/-- A schema `∀ i, A ⟶ B ⟶ φ` and a derivation of `∀ i, A ⟶ B ⟶ φ ⟶ ψ` give the schema with the
body `ψ`. No substitution lemma for `φ` is used. -/
theorem schema_apply {A B φ ψ : Fm PTm (n+1)} (H : Γ ⊢[PRAAx] .all (A ⟶ B ⟶ φ))
    (K : Γ ⊢[PRAAx] .all (A ⟶ B ⟶ φ ⟶ ψ)) : Γ ⊢[PRAAx] .all (A ⟶ B ⟶ ψ) :=
  .allI (.impI (.impI (.impE (.impE (.impE K.allOpen.wk.wk Prf.hyp1) Prf.hyp0)
    (.impE (.impE H.allOpen.wk.wk Prf.hyp1) Prf.hyp0))))

/-- **The hypotheses of the paths that end at the mesh points.** For every `i < Nm`: the margins
of the product table at all mesh points `j ≤ i` give `verticalStage` at the index `i`. The scalar
parameters are terms over the index variable; `U`, `V`, `F0`, `N`, `Dn` do not depend on `i`. -/
def verticalSchema (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (μm δm : PTm 2) (q J k kp : PTm 1)
    (e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm (n+1))
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm (n+1))
    (U V F0 N Dn Nm x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q))) c) μm δm (var 0) (Syn.shift x) ⟶
    verticalStage Wv a Nw K rb q0 r0 Ru Wu Rt Wt μ κ c wp ap wm am Nh Kp lam Aw Aq D e F M
      (Syn.shift U) (Syn.shift V) Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld
      Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd (Syn.shift F0) (Syn.shift N) (Syn.shift Dn) (var 0)
      (Syn.shift x))

/-! ### The two vertical meshes -/

/-- **`twoSidedSchema` on the mesh going up from the hypotheses of the paths that end at its
points.** -/
theorem two_sided_schema_of_vertical
    (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt κ : PTm 1) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (q J k kp ma Dm Gn B Ek S a1 : PTm 1)
    (e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm (n+1))
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm (n+1))
    (N Dn Nm x t Uh d : PTm n)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 Dm x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (ha : Γ ⊢[PRAAx] le one (inst1 ma x)) (hU : Γ ⊢[PRAAx] le one Uh)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(Uh*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 Dm x*
        pw two (two*(Uh*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (Uh*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (Uh*Uh) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 Dm x*(two*pw two (two*(Uh*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn)
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
    (H : Γ ⊢[PRAAx] verticalSchema Wv a Nw K rb q0 r0 Ru Wu Rt Wt (upVector S) κ
      (vertPoint J S a1) wp ap wm am Nh Kp lam Aw Aq D
      (closedNum ma Dm (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen Dm (transferDen S Ek S) S)
      q J k kp e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn
      Bmd kl kv Bcn Bcd Btn Btd (one*two) (inst1 S x)
      (sepDen (inst1 q x) (inst1 J x) (inst1 Dm x) (inst1 Gn x) Uh) N Dn Nm x) :
    Γ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
      (closedNum ma Dm (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen Dm (transferDen S Ek S) S) q J k kp N Dn Nm x := by
  have hS := fine_mesh_positive q J Dm Gn S x t Uh hD hU eS ht
  unfold verticalSchema at H
  unfold twoSidedSchema
  refine schema_apply H ?_
  ipra_enter [hlt, below, st] with [hq, hk, hsp, hD, hEk, ha, hU, eS, ht, hNmS, hS, ed, hr, hUJ,
    hEk1, hEk2, hBfloor, small, hEkN, hDn, eRu]
    using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      GeneratedExponentTables.subst_count, PrincipalTaylorSplit.subst_roots,
      RealSegmentMargin.subst_untwistedRoots, subst_append, subst_sepDen]
  have hi := le_of_lt hlt
  have pos := fine_vert_position J S a1 (Syn.shift Nm) (var 0) (Syn.shift x) (Syn.shift d)
    (Syn.shift Uh) hS ed hr hNmS hUJ hi
  have hμ := up_vector_bounded S (Syn.shift x) hS
  have steps := vert_path_steps J S a1 (var 0) (Syn.shift x) hS
  have far := vert_path_apart Ru q J k kp ma Dm Gn B Ek S a1 (Syn.shift Nm) (Syn.shift x) (var 0)
    (Syn.shift t) (Syn.shift Uh) (Syn.shift d) hi hq hk hsp hD hEk ha hU eS ht hNmS hS ed hr hUJ
    hEk1 hEk2 hBfloor small hEkN eRu below
  have hF0 := sep_den_positive (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x))
    (inst1 Dm (Syn.shift x)) (inst1 Gn (Syn.shift x)) (Syn.shift Uh) hD
  exact two_sided_stage_of_vertical Wv a Nw K rb q0 r0 Ru Wu Rt Wt (upVector S) κ (vertPoint J S a1)
    wp ap wm am Nh Kp lam Aw Aq D e F M (one*two) (inst1 S (Syn.shift x)) Jg R qd Wnw Wdw Wp Wm Wd Λ
    Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd
    (sepDen (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x)) (inst1 Dm (Syn.shift x))
      (inst1 Gn (Syn.shift x)) (Syn.shift Uh)) (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x))
    (inst1 k (Syn.shift x)) (inst1 kp (Syn.shift x)) (Syn.shift N) (Syn.shift Dn) (var 0)
    (Syn.shift x) hS hμ steps pos.andE₁ hF0 far hDn eRu st

/-- **`twoSidedSchema` on the mesh going down from the hypotheses of the paths that end at its
points.** -/
theorem two_sided_schema_of_mirror
    (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt κ : PTm 1) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (q J k kp ma Dm Gn B Ek S a1 : PTm 1)
    (e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm (n+1))
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm (n+1))
    (N Dn Nm x t Uh d : PTm n)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 Dm x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (ha : Γ ⊢[PRAAx] le one (inst1 ma x)) (hU : Γ ⊢[PRAAx] le one Uh)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(Uh*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 Dm x*
        pw two (two*(Uh*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (Uh*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (Uh*Uh) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 Dm x*(two*pw two (two*(Uh*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn)
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
    (H : Γ ⊢[PRAAx] verticalSchema Wv a Nw K rb q0 r0 Ru Wu Rt Wt (downVector S) κ
      (mirrorPoint J S a1) wp ap wm am Nh Kp lam Aw Aq D
      (closedNum ma Dm (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen Dm (transferDen S Ek S) S)
      q J k kp e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn
      Bmd kl kv Bcn Bcd Btn Btd (one*two) (inst1 S x)
      (sepDen (inst1 q x) (inst1 J x) (inst1 Dm x) (inst1 Gn x) Uh) N Dn Nm x) :
    Γ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
      (closedNum ma Dm (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen Dm (transferDen S Ek S) S) q J k kp N Dn Nm x := by
  have hS := fine_mesh_positive q J Dm Gn S x t Uh hD hU eS ht
  unfold verticalSchema at H
  unfold twoSidedSchema
  refine schema_apply H ?_
  ipra_enter [hlt, below, st] with [hq, hk, hsp, hD, hEk, ha, hU, eS, ht, hNmS, hS, ed, hr, hUJ,
    hEk1, hEk2, hBfloor, small, hEkN, hDn, eRu]
    using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      GeneratedExponentTables.subst_count, PrincipalTaylorSplit.subst_roots,
      RealSegmentMargin.subst_untwistedRoots, subst_append, subst_sepDen]
  have hi := le_of_lt hlt
  have pos := fine_mirror_position J S a1 (Syn.shift Nm) (var 0) (Syn.shift x) (Syn.shift d)
    (Syn.shift Uh) hS ed hr hNmS hUJ hi
  have hμ := down_vector_bounded S (Syn.shift x) hS
  have steps := mirror_path_steps J S a1 (var 0) (Syn.shift x) hS
  have far := mirror_path_apart Ru q J k kp ma Dm Gn B Ek S a1 (Syn.shift Nm) (Syn.shift x) (var 0)
    (Syn.shift t) (Syn.shift Uh) (Syn.shift d) hi hq hk hsp hD hEk ha hU eS ht hNmS hS ed hr hUJ
    hEk1 hEk2 hBfloor small hEkN eRu below
  have hF0 := sep_den_positive (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x))
    (inst1 Dm (Syn.shift x)) (inst1 Gn (Syn.shift x)) (Syn.shift Uh) hD
  exact two_sided_stage_of_vertical Wv a Nw K rb q0 r0 Ru Wu Rt Wt (downVector S) κ
    (mirrorPoint J S a1) wp ap wm am Nh Kp lam Aw Aq D e F M (one*two) (inst1 S (Syn.shift x)) Jg R
    qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd
    (sepDen (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x)) (inst1 Dm (Syn.shift x))
      (inst1 Gn (Syn.shift x)) (Syn.shift Uh)) (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x))
    (inst1 k (Syn.shift x)) (inst1 kp (Syn.shift x)) (Syn.shift N) (Syn.shift Dn) (var 0)
    (Syn.shift x) hS hμ steps pos.andE₁ hF0 far hDn eRu st

/-! ### The margin on the two vertical meshes -/

/-- **The margin on the vertical mesh going up, for every real part in `[1/2, 4]`, from the
margin at its foot and the hypotheses of the paths that end at the mesh points**:
`|P(c(j, x))| ≥ a/(D·2·4^(U·(G+1)))` for every `j ≤ Nm`. -/
theorem fine_vertical_margin_of_schema
    (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt κ : PTm 1) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (q J k kp ma Dm Gn B Ek S a1 : PTm 1)
    (e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm (n+1))
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm (n+1))
    (N Dn Nm x j t Uh d : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 Dm x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (ha : Γ ⊢[PRAAx] le one (inst1 ma x)) (hU : Γ ⊢[PRAAx] le one Uh)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(Uh*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 Dm x*
        pw two (two*(Uh*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (Uh*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (Uh*Uh) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 Dm x*(two*pw two (two*(Uh*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn)
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
    (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (vertPoint J S a1) zero x)) (inst1 ma x) (inst1 Dm x))
    (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (H : Γ ⊢[PRAAx] verticalSchema Wv a Nw K rb q0 r0 Ru Wu Rt Wt (upVector S) κ
      (vertPoint J S a1) wp ap wm am Nh Kp lam Aw Aq D
      (closedNum ma Dm (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen Dm (transferDen S Ek S) S)
      q J k kp e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn
      Bmd kl kv Bcn Bcd Btn Btd (one*two) (inst1 S x)
      (sepDen (inst1 q x) (inst1 J x) (inst1 Dm x) (inst1 Gn x) Uh) N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (vertPoint J S a1) j x)) (inst1 ma x)
      (inst1 Dm x*(two*pw two (two*(Uh*succ (inst1 Gn x))))) :=
  fine_vertical_margin q J k kp ma Dm Gn B Ek S a1 Nm x j t Uh d N Dn hj hq hk hsp hD hEk hB ha hU
    eS ht hNmS ed hr hUJ start hEk1 hEk2 hBfloor small hEkN hDn hN
    (two_sided_schema_of_vertical Wv a Nw K rb q0 r0 Ru Wu Rt Wt κ wp ap wm am Nh Kp lam Aw Aq D q J
      k kp ma Dm Gn B Ek S a1 e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld
      Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd N Dn Nm x t Uh d hq hk hsp hD hEk ha hU eS ht hNmS ed hr
      hUJ hEk1 hEk2 hBfloor small hEkN hDn eRu H)

/-- **The margin on the vertical mesh going down, from the margin at its foot and the hypotheses
of the paths that end at the mesh points.** -/
theorem fine_mirror_margin_of_schema
    (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt κ : PTm 1) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (q J k kp ma Dm Gn B Ek S a1 : PTm 1)
    (e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm (n+1))
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm (n+1))
    (N Dn Nm x j t Uh d : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 Dm x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (ha : Γ ⊢[PRAAx] le one (inst1 ma x)) (hU : Γ ⊢[PRAAx] le one Uh)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(Uh*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 Dm x*
        pw two (two*(Uh*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (Uh*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (Uh*Uh) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 Dm x*(two*pw two (two*(Uh*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn)
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
    (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (mirrorPoint J S a1) zero x)) (inst1 ma x) (inst1 Dm x))
    (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (H : Γ ⊢[PRAAx] verticalSchema Wv a Nw K rb q0 r0 Ru Wu Rt Wt (downVector S) κ
      (mirrorPoint J S a1) wp ap wm am Nh Kp lam Aw Aq D
      (closedNum ma Dm (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen Dm (transferDen S Ek S) S)
      q J k kp e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn
      Bmd kl kv Bcn Bcd Btn Btd (one*two) (inst1 S x)
      (sepDen (inst1 q x) (inst1 J x) (inst1 Dm x) (inst1 Gn x) Uh) N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (mirrorPoint J S a1) j x)) (inst1 ma x)
      (inst1 Dm x*(two*pw two (two*(Uh*succ (inst1 Gn x))))) :=
  fine_mirror_margin q J k kp ma Dm Gn B Ek S a1 Nm x j t Uh d N Dn hj hq hk hsp hD hEk hB ha hU eS
    ht hNmS ed hr hUJ start hEk1 hEk2 hBfloor small hEkN hDn hN
    (two_sided_schema_of_mirror Wv a Nw K rb q0 r0 Ru Wu Rt Wt κ wp ap wm am Nh Kp lam Aw Aq D q J k
      kp ma Dm Gn B Ek S a1 e F M Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld
      Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd N Dn Nm x t Uh d hq hk hsp hD hEk ha hU eS ht hNmS ed hr
      hUJ hEk1 hEk2 hBfloor small hEkN hDn eRu H)

#print axioms up_vector_bounded
#print axioms down_vector_bounded
#print axioms schema_apply
#print axioms two_sided_schema_of_vertical
#print axioms two_sided_schema_of_mirror
#print axioms fine_vertical_margin_of_schema
#print axioms fine_mirror_margin_of_schema

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaLift
