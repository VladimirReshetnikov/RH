import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentPositivityStage

/-!
# The positivity schema of the real segment from per-mesh-point one-sided bounds

Notation of `RealSegmentMargin`: the product table `P` of the `count q + 1` scheduled tables of
the characters modulo `q`, mesh points `c(i, x)`, the untwisted list
`L = append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)` of the model,
`Σ_u(z) = rootSum L z`, the antecedent `allBelow (tableValue (familyTable …) c) μ δ i x` (the
margins `|P(c(j, x))| ≥ μ(j, x)/δ(j, x)` at all `j ≤ i`), and the target

    `positivitySchema c μ δ q J k kp h Gn Gd Nm x`:
       for every `i < Nm`, `allBelow … i x` gives `Re (h·Σ_u(c(i, x))) ≤ Gn/Gd`.

## The hypothesis schema

`St` is a program of `(i, x)` with Gaussian rational values, the comparison value at the `i`-th
mesh point (in the application the twisted root sum `Σ_t(c(i, x))`); `Num`, `Den`, `Btn`, `Btd`
are terms of the outer context, hence independent of the index `i`.

* `boundStage c St q J k kp Num Den Btn Btd i x`:

      `re Σ_u(c(i, x)) ≤ re St(i, x) + Num/Den`   and   `|St(i, x)| ≤ Btn/Btd`;

* `boundSchema c St μ δ q J k kp Num Den Btn Btd Nm x`: for every `i < Nm`, IF
  `allBelow (tableValue (familyTable …) c) μ δ i x` THEN `boundStage … i x`. The antecedent is
  the antecedent of `positivitySchema`, literally: whatever supplies the bounds at the mesh point
  `i` may use the margins of `P` at all mesh points `j ≤ i`;
* `twistedSum Rt z = rootSum Rt (length Rt) z` as a program of `(i, x)`, for programs `Rt`
  (a list) and `z` (a point), with `twisted_sum_at`;
* `modelStage`, `modelSchema`: the form supplied by a continuation that ends at the mesh point:
  programs `Ru`, `Rt`, `z` of `(i, x)` (the two lists of its model and its last centre) with

      `Ru(i, x) ≐ L`,   `z(i, x) ≐ c(i, x)`,
      `re rootSum Ru(i, x) z(i, x) ≤ re rootSum Rt(i, x) z(i, x) + Num/Den`
          (the conclusion format of `PositivityBoundHeaded.headed_centre_upper`),
      `|rootSum Rt(i, x) z(i, x)| ≤ Btn/Btd`,

  under the same antecedent.

## Results (arbitrary terms, arbitrary context)

* `bound_at`, `model_at`: the schemas at one index;
* `bound_schema_of_model`: `modelSchema` gives `boundSchema` with `St = twistedSum Rt z`;
* `positivity_schema`: `boundSchema`, a nonnegative real `h` with `|h| ≤ A/E` and
  `(A/E)·(Btn/Btd + Num/Den) ≤ Gn/Gd` (cleared: `stepNum·Gd ≤ Gn·stepDen`,
  `stepNum = (Num·Btd + Btn·Den)·A`, `stepDen = Den·Btd·E`) give `positivitySchema … h Gn Gd`;
* `positivity_schema_mesh`: for the step `h = radiusPoint 1 S` of the mesh and any `Gn` with
  `Num·Btd + Btn·Den ≤ Gn·(Den·Btd)` (`G₀ = Btn/Btd + Num/Den ≤ Gn`):
  `positivitySchema … (radiusPoint 1 S) Gn S`;
* `positivity_schema_ceiling`: the same with `Gn = rowCeiling Num Den Btn Btd = ⌊G₀⌋ + 1`.

Not proved here (explicit hypotheses): `boundSchema` (resp. `modelSchema`) itself, i.e. the
one-sided bound and the bound of the comparison value at every mesh point, uniformly in `i`;
positivity of the denominators; `1 ≤ S`; and the inequality between `Gn/Gd` and the row constant.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentPositivitySchema

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_append subst_length)
open RationalValueBounds (upper upper_congr subst_upper)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalMetric (bounded)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open GaussianPositiveRealArithmetic (positive)
open GeneratedExponentTables (count)
open FarRightConcat (root_sum_congr)
open FarRightSums (ordinals untwistedRoots)
open MarginStepInduction (allBelow)
open MarginStepPropagation (tableValue)
open MarginFamilyPropagation (familyTable)
open MarginFamilyCharacters (charTableF charData)
open RealSegmentMargin (positivityStage positivitySchema subst_untwistedRoots)
open PositivityBoundStep (stepNum stepDen)
open SegmentPositivityStage (stage_of_bounds stage_weaken mesh_step_positive rowCeiling
  row_ceiling_bound)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The hypothesis schema -/

/-- `re Σ_u(c(i, x)) ≤ re St(i, x) + Num/Den` and `|St(i, x)| ≤ Btn/Btd`. -/
def boundStage (c St : PTm 2) (q J k kp Num Den Btn Btd i x : PTm n) : Fm PTm n :=
  upper
    (fstT (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
      (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
      (inst2 c i x)))
    (fstT (inst2 St i x)) Num Den ⋏
  bounded (inst2 St i x) Btn Btd
ipra_subst boundStage [subst_untwistedRoots, subst_append, PrincipalTaylorSplit.subst_roots]

/-- **The per-mesh-point bounds.** For every `i < Nm`: the margins of the product table at all
`j ≤ i` give `boundStage` at the `i`-th mesh point, with constants independent of `i`. -/
def boundSchema (c St μ δ : PTm 2) (q J k kp : PTm 1) (Num Den Btn Btd Nm x : PTm n) :
    Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q))) c) μ δ (var 0) (Syn.shift x) ⟶
    boundStage c St (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x)) (inst1 k (Syn.shift x))
      (inst1 kp (Syn.shift x)) (Syn.shift Num) (Syn.shift Den) (Syn.shift Btn) (Syn.shift Btd)
      (var 0) (Syn.shift x))
ipra_subst boundSchema [Syn.subst_shift, Syn.shift_subst]

theorem bound_at (c St μ δ : PTm 2) (q J k kp : PTm 1) {Num Den Btn Btd Nm x i : PTm n}
    (H : Γ ⊢[PRAAx] boundSchema c St μ δ q J k kp Num Den Btn Btd Nm x)
    (hi : Γ ⊢[PRAAx] lt i Nm)
    (below : Γ ⊢[PRAAx] allBelow (tableValue (familyTable charTableF (ordinals (succ (count q)))
      (charData q J k kp) (succ (count q))) c) μ δ i x) :
    Γ ⊢[PRAAx] boundStage c St (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) Num Den Btn Btd
      i x := by
  ipra_elim H at i with [hi, below] using [boundSchema]

/-! ### The form supplied by a continuation that ends at the mesh point -/

/-- The root sum of the list `Rt(i, x)` at the point `z(i, x)`, as a program of `(i, x)`. -/
def twistedSum (Rt z : PTm 2) : PTm 2 := rootSum Rt (length Rt) z

theorem twisted_sum_at (Rt z : PTm 2) (i x : PTm n) :
    inst2 (twistedSum Rt z) i x =
      rootSum (inst2 Rt i x) (length (inst2 Rt i x)) (inst2 z i x) := by
  simp [twistedSum, inst2, subst_rootSum, subst_length]

/-- At the `i`-th mesh point: the untwisted list `Ru(i, x)` and the last centre `z(i, x)` of a
continuation are the list of the model and the mesh point, and the one-sided bound and the bound
of the twisted root sum hold there. -/
def modelStage (c Ru Rt z : PTm 2) (q J k kp Num Den Btn Btd i x : PTm n) : Fm PTm n :=
  ((inst2 Ru i x ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) ⋏
    (inst2 z i x ≐ inst2 c i x)) ⋏
  (upper (fstT (rootSum (inst2 Ru i x) (length (inst2 Ru i x)) (inst2 z i x)))
      (fstT (rootSum (inst2 Rt i x) (length (inst2 Rt i x)) (inst2 z i x))) Num Den ⋏
    bounded (rootSum (inst2 Rt i x) (length (inst2 Rt i x)) (inst2 z i x)) Btn Btd)
ipra_subst modelStage [subst_untwistedRoots, subst_append, PrincipalTaylorSplit.subst_roots]

/-- For every `i < Nm`: the margins of the product table at all `j ≤ i` give `modelStage` at the
`i`-th mesh point. -/
def modelSchema (c Ru Rt z μ δ : PTm 2) (q J k kp : PTm 1) (Num Den Btn Btd Nm x : PTm n) :
    Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q))) c) μ δ (var 0) (Syn.shift x) ⟶
    modelStage c Ru Rt z (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x)) (inst1 k (Syn.shift x))
      (inst1 kp (Syn.shift x)) (Syn.shift Num) (Syn.shift Den) (Syn.shift Btn) (Syn.shift Btd)
      (var 0) (Syn.shift x))
ipra_subst modelSchema [Syn.subst_shift, Syn.shift_subst]

theorem model_at (c Ru Rt z μ δ : PTm 2) (q J k kp : PTm 1) {Num Den Btn Btd Nm x i : PTm n}
    (H : Γ ⊢[PRAAx] modelSchema c Ru Rt z μ δ q J k kp Num Den Btn Btd Nm x)
    (hi : Γ ⊢[PRAAx] lt i Nm)
    (below : Γ ⊢[PRAAx] allBelow (tableValue (familyTable charTableF (ordinals (succ (count q)))
      (charData q J k kp) (succ (count q))) c) μ δ i x) :
    Γ ⊢[PRAAx] modelStage c Ru Rt z (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) Num Den Btn
      Btd i x := by
  ipra_elim H at i with [hi, below] using [modelSchema]

/-- One mesh point: `modelStage` gives `boundStage` for the twisted root sum. -/
theorem bound_stage_of_model (c Ru Rt z : PTm 2) (q J k kp Num Den Btn Btd i x : PTm n)
    (st : Γ ⊢[PRAAx] modelStage c Ru Rt z q J k kp Num Den Btn Btd i x) :
    Γ ⊢[PRAAx] boundStage c (twistedSum Rt z) q J k kp Num Den Btn Btd i x := by
  unfold boundStage
  rw [twisted_sum_at]
  exact .andI
    (upper_congr
      (congrFst (root_sum_congr st.andE₁.andE₁ (congrFst st.andE₁.andE₁) st.andE₁.andE₂))
      (.eqRefl _) (.eqRefl _) (.eqRefl _) st.andE₂.andE₁)
    st.andE₂.andE₂

/-- **`boundSchema` from the form supplied by a continuation.** -/
theorem bound_schema_of_model (c Ru Rt z μ δ : PTm 2) (q J k kp : PTm 1)
    {Num Den Btn Btd Nm x : PTm n}
    (model : Γ ⊢[PRAAx] modelSchema c Ru Rt z μ δ q J k kp Num Den Btn Btd Nm x) :
    Γ ⊢[PRAAx] boundSchema c (twistedSum Rt z) μ δ q J k kp Num Den Btn Btd Nm x := by
  unfold boundSchema
  ipra_enter [hlt, below] with [model]
  exact bound_stage_of_model c Ru Rt z _ _ _ _ _ _ _ _ _ _
    (model_at c Ru Rt z μ δ q J k kp model hlt below)

/-! ### The positivity schema -/

/-- **`positivitySchema` from the per-mesh-point bounds**, for a nonnegative real step `h` with
`|h| ≤ A/E` and `(A/E)·(Btn/Btd + Num/Den) ≤ Gn/Gd`. -/
theorem positivity_schema (c St μ δ : PTm 2) (q J k kp : PTm 1)
    {h Num Den Btn Btd A E Gn Gd Nm x : PTm n}
    (hDen : Γ ⊢[PRAAx] le one Den) (hBt : Γ ⊢[PRAAx] le one Btd) (hE : Γ ⊢[PRAAx] le one E)
    (hpos : Γ ⊢[PRAAx] positive h) (hh : Γ ⊢[PRAAx] bounded h A E)
    (hG : Γ ⊢[PRAAx] le (stepNum Num Den Btn Btd A*Gd) (Gn*stepDen Den Btd E))
    (bounds : Γ ⊢[PRAAx] boundSchema c St μ δ q J k kp Num Den Btn Btd Nm x) :
    Γ ⊢[PRAAx] positivitySchema c μ δ q J k kp h Gn Gd Nm x := by
  unfold positivitySchema
  ipra_enter [hlt, below] with [hDen, hBt, hE, hpos, hh, hG, bounds]
  have st := bound_at c St μ δ q J k kp bounds hlt below
  exact stage_weaken c _ _ _ _ _ _ _ _ _ _ _
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hDen hBt) hE) hG
    (stage_of_bounds c _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBt hE hpos hh st.andE₁ st.andE₂)

/-- **`positivitySchema` on the mesh, in the form `Gn/S`**: for the step `radiusPoint 1 S` and
any natural `Gn ≥ G₀ = Btn/Btd + Num/Den`. -/
theorem positivity_schema_mesh (c St μ δ : PTm 2) (q J k kp : PTm 1)
    {Num Den Btn Btd S Gn Nm x : PTm n}
    (hS : Γ ⊢[PRAAx] le one S) (hDen : Γ ⊢[PRAAx] le one Den) (hBt : Γ ⊢[PRAAx] le one Btd)
    (hG : Γ ⊢[PRAAx] le (Num*Btd+Btn*Den) (Gn*(Den*Btd)))
    (bounds : Γ ⊢[PRAAx] boundSchema c St μ δ q J k kp Num Den Btn Btd Nm x) :
    Γ ⊢[PRAAx] positivitySchema c μ δ q J k kp (radiusPoint one S) Gn S Nm x :=
  positivity_schema c St μ δ q J k kp hDen hBt hS (mesh_step_positive S hS)
    (radius_bounded one S hS) (by ipra_le 𝔞 S * sl hG) bounds

/-- **`positivitySchema` on the mesh with the explicit integer bound** `⌊G₀⌋ + 1`. -/
theorem positivity_schema_ceiling (c St μ δ : PTm 2) (q J k kp : PTm 1)
    {Num Den Btn Btd S Nm x : PTm n}
    (hS : Γ ⊢[PRAAx] le one S) (hDen : Γ ⊢[PRAAx] le one Den) (hBt : Γ ⊢[PRAAx] le one Btd)
    (bounds : Γ ⊢[PRAAx] boundSchema c St μ δ q J k kp Num Den Btn Btd Nm x) :
    Γ ⊢[PRAAx] positivitySchema c μ δ q J k kp (radiusPoint one S) (rowCeiling Num Den Btn Btd) S
      Nm x :=
  positivity_schema_mesh c St μ δ q J k kp hS hDen hBt (row_ceiling_bound Num Den Btn Btd hDen hBt)
    bounds

#print axioms bound_at
#print axioms model_at
#print axioms bound_schema_of_model
#print axioms positivity_schema
#print axioms positivity_schema_mesh
#print axioms positivity_schema_ceiling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentPositivitySchema
