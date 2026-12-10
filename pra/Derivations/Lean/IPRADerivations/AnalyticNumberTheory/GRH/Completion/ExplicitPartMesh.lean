import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalChart

/-!
# The explicit part of the model at the real vertices of the chart and on the mesh

The chart of level `J` is the translation by `anchor J`: `r0 = WeightedContourRH.chartOrigin J`
is the chart coordinate of `s = 0`, and the real vertex `centeredVertex J S 0 a 0` is the chart
coordinate of the real point `a/S` (`FarRightPrincipalChart.chart_vertex_point`). The mesh of the
real segment is `c(i, x) = meshPoint J S a₀ (i, x) = centeredVertex J(x) S(x) 0 (a₀(x) ∸ i) 0`
(`RealSegmentMesh`), the chart coordinate of `(a₀ − i)/S`.

## A real vertex: `c ≐ centeredVertex J S 0 a 0`, `r0 ≐ chartOrigin J`, `1 ≤ S`

* `vertex_point`: `c − r0 ≐ point a S 0 (S·0)`, the Gaussian rational `a/S`;
* `vertex_positive`: `c − r0` is a nonnegative real;
* `vertex_lower`: `|c − r0| ≥ A₀/B₀` if `A₀·S ≤ B₀·a` (the format `far0`);
* `vertex_reflected_positive`: `1 − (c − r0)` is a nonnegative real if `a ≤ S`;
* `vertex_one_lower`: `|c − chartOne r0| ≥ g/S` if `a + g ≤ S` (the format `far1`);
* `vertex_barrier_lower`: `|c − rb| ≥ gb/S` if `rb ≐ centeredVertex J S 0 ib 0` is a real vertex
  of the same mesh denominator with `ib + gb ≤ a` (the format of the third part of `polarApart`:
  a real barrier point `β = ib/S` to the left of the centre);
* `vertex_regular_bounded`, `vertex_weight_positive`, `vertex_weight_lower`,
  `vertex_weight_upper`: the three hypotheses on the explicit part (and `weightUpper`) at the
  vertex, with

      `Bcn/Bcd = regularNum Kn Kd kn kd fl fv A₀ B₀ g S eb Fb / regularDen Kd kd fl A₀ g eb`
               `= Kn·Fb/(Kd·eb) + fv·B₀·S/(fl·A₀·g) + kn·S/(kd·g)`,
      `kl/kv = fd/fn`,   `ku/kv' = fv·(B₀·S)/(fl·(A₀·g))`.

## The mesh: `i ≤ Nm`, `A₀·S + B₀·Nm ≤ B₀·a₀`, `a₀ + g ≤ S` (values at the datum `x`)

The first inequality says that the last mesh point `(a₀ − Nm)/S` is at least `A₀/B₀` (for
`A₀/B₀ = 1/2` it is the hypothesis `cut` of `RealSegmentMesh`; `1/4` is `A₀ = 1`, `B₀ = 4`), the
second that the first mesh point `a₀/S` is at most `1 − g/S`. The centre is a term `c` with a
derived equation `hc : c ≐ meshPoint J S a₀ (i, x)` (`.eqRefl _` for the mesh point itself; for the
last centre `ctr(T(x), x)` of a stage path, the equation of that centre with a mesh point).

* `mesh_index_lower`: `A₀·S ≤ B₀·(a₀ ∸ i)`;
* `mesh_real_point`: the four facts on the position, as one formula:
  `c − r0 ≥ 0`, `|c − r0| ≥ A₀/B₀`, `1 − (c − r0) ≥ 0`, `|c − chartOne r0| ≥ g/S`;
* `mesh_barrier_lower`: `|c(i, x) − rb| ≥ gb/S` for a real barrier vertex with
  `ib + gb + Nm ≤ a₀`;
* `mesh_regular_bounded`, `mesh_weight_positive`, `mesh_weight_lower`, `mesh_weight_upper`: the
  hypotheses on the explicit part at `c = c(i, x)`, with the constants above (`S = S(x)`). **The
  constants do not depend on `i`.**

`i` is an arbitrary term and the context is arbitrary, so the statements can be used under the
bound variable of a schema over the mesh index.

Not proved here (explicit hypotheses): `1 ≤ S`, the two inequalities of the mesh, `1 ≤ g`,
`1 ≤ A₀`, `1 ≤ B₀`; `r0 ≐ chartOrigin J`; the separation `farb` of the mesh points from the
chart coordinate `rb` of `β` (derived by `mesh_barrier_lower` only when `rb` is a real vertex of
the same denominator to the left of the mesh); the bounds of `K`, `κ` and the data of `f`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ExplicitPartMesh

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale oneCode eval_re_code eval_im_code)
open RationalGaussianEmbedding (native)
open GaussianRationalHorner (canonical represents represents_congr ofGaussian_canonical
  ofGaussian_represents positive_product)
open GaussianRationalMetric (qsub qsub_canonical qsub_represents bounded)
open GaussianRationalReciprocal (qone qone_represents_scaled)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianPositiveRealArithmetic (positive positive_congr)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedHorizontalContourGeometry (point)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open WeightedContourTables (chartOne chartPoint)
open WeightedContourRH (chartOrigin)
open FarRightPrincipalChart (chart_vertex_point)
open ReferenceModelAlgebra (factor regular lower_reflect)
open RealSegmentMesh (meshPoint mesh_point_at)
open ExplicitPartRegular (regularNum regularDen)
open ExplicitPartFactor (lower_of_native positive_of_native)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The real point `a/S` -/

/-- `point a S 0 (S·0)` is the Gaussian rational `a/S`. -/
theorem real_point_represents (a S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents (point a S zero (S*zero)) (native (ZT.ofNat a)) S := by
  unfold point
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (ofGaussian_represents _ S hS)
  apply GaussianRootAlgebra.equal_of_values
  · simp only [native, eval_re_code]
  · simp only [native, eval_im_code, ZT.toZ_ofNat]; simp only [ZT.toZ]; ipra_lc

/-- `1 − a/S = (S − a)/S` for `a ≤ S`. -/
theorem reflected_point_represents (a S : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (ha : Γ ⊢[PRAAx] le a S) :
    Γ ⊢[PRAAx] represents (qsub qone (point a S zero (S*zero)))
      (native (ZT.ofNat (monus S a))) S := by
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _)
    (qsub_represents _ _ _ _ S hS (qone_represents_scaled S) (real_point_represents a S hS))
  have e := natEq (eq_add_of_le ha)
  apply GaussianRootAlgebra.equal_of_values
  · simp only [GaussianRootAlgebra.re_sub, GaussianRootAlgebra.re_scale,
      GaussianRootAlgebra.re_one, native, eval_re_code, ZT.toZ_ofNat]
    ipra_lc e
  · simp only [GaussianRootAlgebra.im_sub, GaussianRootAlgebra.im_scale,
      GaussianRootAlgebra.im_one, native, eval_im_code, ZT.toZ_ofNat]
    ipra_lc

/-- The difference of two real vertices of one mesh: `a/S − ib/S = (a − ib)/S` for `ib ≤ a`. -/
theorem vertex_difference_represents (J S a ib : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] le ib a) :
    Γ ⊢[PRAAx] represents
      (qsub (centeredVertex J S zero a zero) (centeredVertex J S zero ib zero))
      (native (ZT.ofNat (monus a ib))) S := by
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _)
    (qsub_represents _ _ _ _ S hS (centered_vertex_represents J S zero a zero hS)
      (centered_vertex_represents J S zero ib zero hS))
  have e := natEq (eq_add_of_le h)
  apply GaussianRootAlgebra.equal_of_values
  · simp only [GaussianRootAlgebra.re_sub, vertexNumerator, native, eval_re_code, ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_lc e
  · simp only [GaussianRootAlgebra.im_sub, vertexNumerator, native, eval_im_code, ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_lc

/-! ### A real vertex of the chart -/

section Vertex

variable (c r0 J S a : PTm n)

/-- **The point of the plane at a real vertex**: `c − r0 ≐ a/S`. -/
theorem vertex_point (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] c ≐ centeredVertex J S zero a zero)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin J) :
    Γ ⊢[PRAAx] qsub c r0 ≐ point a S zero (S*zero) :=
  (qsub_congr hc hr0).eqTrans (chart_vertex_point J a S zero zero hS)

/-- `c − r0` is a nonnegative real. -/
theorem vertex_positive (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] c ≐ centeredVertex J S zero a zero)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin J) : Γ ⊢[PRAAx] positive (qsub c r0) :=
  positive_congr (vertex_point c r0 J S a hS hc hr0).eqSymm
    (positive_of_native _ a S (ofGaussian_canonical _ _ hS) hS (real_point_represents a S hS))

/-- `|c − r0| ≥ A₀/B₀` for `A₀·S ≤ B₀·a`. -/
theorem vertex_lower (A0 B0 : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hB0 : Γ ⊢[PRAAx] le one B0)
    (hc : Γ ⊢[PRAAx] c ≐ centeredVertex J S zero a zero)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin J) (hl : Γ ⊢[PRAAx] le (A0*S) (B0*a)) :
    Γ ⊢[PRAAx] lower (qsub c r0) A0 B0 :=
  lower_congr (vertex_point c r0 J S a hS hc hr0).eqSymm (.eqRefl _) (.eqRefl _)
    (lower_of_native _ a S A0 B0 hS hB0 (real_point_represents a S hS) hl)

/-- `1 − (c − r0)` is a nonnegative real for `a ≤ S`. -/
theorem vertex_reflected_positive (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] c ≐ centeredVertex J S zero a zero)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin J) (ha : Γ ⊢[PRAAx] le a S) :
    Γ ⊢[PRAAx] positive (qsub qone (qsub c r0)) :=
  positive_congr (qsub_congr (.eqRefl _) (vertex_point c r0 J S a hS hc hr0).eqSymm)
    (positive_of_native _ (monus S a) S (qsub_canonical _ _) hS
      (reflected_point_represents a S hS ha))

/-- `g ≤ S ∸ a` from `a + g ≤ S`. -/
theorem gap_le_monus (g : PTm n) (hg : Γ ⊢[PRAAx] le (a+g) S) : Γ ⊢[PRAAx] le g (monus S a) := by
  have e := natEq (eq_add_of_le (le_trans (le_add_right a g) hg))
  ipra_le sl hg with e

/-- `|c − chartOne r0| ≥ g/S` for `a + g ≤ S`: the separation `far1` at a real vertex left of
`s = 1`. -/
theorem vertex_one_lower (g : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] c ≐ centeredVertex J S zero a zero)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin J) (hg : Γ ⊢[PRAAx] le (a+g) S) :
    Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) g S :=
  have ha : Γ ⊢[PRAAx] le a S := le_trans (le_add_right a g) hg
  have l : Γ ⊢[PRAAx] lower (qsub qone (point a S zero (S*zero))) g S :=
    lower_of_native _ (monus S a) S g S hS hS (reflected_point_represents a S hS ha)
      (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left S (gap_le_monus S a g hg)))
  lower_congr
    ((qsub_congr (vertex_point c r0 J S a hS hc hr0).eqSymm (.eqRefl qone)).eqTrans
      (by ipra_gauss_eq using [chartOne]))
    (.eqRefl _) (.eqRefl _) (lower_reflect qone _ g S l)

/-- `|c − rb| ≥ gb/S` for a real barrier vertex `rb ≐ centeredVertex J S 0 ib 0` with
`ib + gb ≤ a`. -/
theorem vertex_barrier_lower (rb ib gb : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] c ≐ centeredVertex J S zero a zero)
    (hrb : Γ ⊢[PRAAx] rb ≐ centeredVertex J S zero ib zero)
    (hb : Γ ⊢[PRAAx] le (ib+gb) a) : Γ ⊢[PRAAx] lower (qsub c rb) gb S :=
  have hba : Γ ⊢[PRAAx] le ib a := le_trans (le_add_right ib gb) hb
  lower_congr (qsub_congr hc hrb).eqSymm (.eqRefl _) (.eqRefl _)
    (lower_of_native _ (monus a ib) S gb S hS hS (vertex_difference_represents J S a ib hS hba)
      (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left S (gap_le_monus a ib gb hb))))

end Vertex

/-! ### The explicit part at a real vertex -/

/-- **`explicitPart` at a real vertex `a/S` with `A₀/B₀ ≤ a/S ≤ 1 − g/S`.** -/
theorem vertex_regular_bounded (K rb κ f c r0 J S a g A0 B0 Kn Kd kn kd fl fv eb Fb : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hg : Γ ⊢[PRAAx] le one g)
    (hA0 : Γ ⊢[PRAAx] le one A0) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (heb : Γ ⊢[PRAAx] le one eb) (hFb : Γ ⊢[PRAAx] le one Fb)
    (hc : Γ ⊢[PRAAx] c ≐ centeredVertex J S zero a zero)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin J)
    (hl : Γ ⊢[PRAAx] le (A0*S) (B0*a)) (hr : Γ ⊢[PRAAx] le (a+g) S)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (farb : Γ ⊢[PRAAx] lower (qsub c rb) eb Fb)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκ : Γ ⊢[PRAAx] bounded κ kn kd) :
    Γ ⊢[PRAAx] bounded (regular K (qsub rb r0) κ f (qsub c r0))
      (regularNum Kn Kd kn kd fl fv A0 B0 g S eb Fb) (regularDen Kd kd fl A0 g eb) :=
  ExplicitPartCentre.centre_regular_bounded K rb κ f r0 c Kn Kd kn kd fl fv A0 B0 g S eb Fb hKd hkd
    hfl hfv hA0 hB0 hg hS heb hFb lf (vertex_lower c r0 J S a A0 B0 hS hB0 hc hr0 hl)
    (vertex_one_lower c r0 J S a g hS hc hr0 hr) farb hK hκ

/-- **`weightPos` at a real vertex `a/S` with `A₀/B₀ ≤ a/S ≤ 1 − g/S`.** -/
theorem vertex_weight_positive (f c r0 J S a g A0 B0 fl fv : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hg : Γ ⊢[PRAAx] le one g)
    (hA0 : Γ ⊢[PRAAx] le one A0) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hc : Γ ⊢[PRAAx] c ≐ centeredVertex J S zero a zero)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin J)
    (hl : Γ ⊢[PRAAx] le (A0*S) (B0*a)) (hr : Γ ⊢[PRAAx] le (a+g) S)
    (hfc : Γ ⊢[PRAAx] canonical f) (pf : Γ ⊢[PRAAx] positive f)
    (lf : Γ ⊢[PRAAx] lower f fl fv) :
    Γ ⊢[PRAAx] positive (factor f (qsub c r0)) :=
  ExplicitPartCentre.centre_weight_positive f r0 c fl fv A0 B0 g S hfl hfv hA0 hB0 hg hS hfc pf lf
    (vertex_positive c r0 J S a hS hc hr0) (vertex_lower c r0 J S a A0 B0 hS hB0 hc hr0 hl)
    (vertex_reflected_positive c r0 J S a hS hc hr0 (le_trans (le_add_right a g) hr))
    (vertex_one_lower c r0 J S a g hS hc hr0 hr)

/-- **`weightLower` at a real vertex `a/S` with `A₀/B₀ ≤ a/S ≤ 1 − g/S`**: `kl/kv = fd/fn`. -/
theorem vertex_weight_lower (f c r0 J S a g A0 B0 fl fv fn fd : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hg : Γ ⊢[PRAAx] le one g)
    (hA0 : Γ ⊢[PRAAx] le one A0) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hfn : Γ ⊢[PRAAx] le one fn) (hfd : Γ ⊢[PRAAx] le one fd)
    (hc : Γ ⊢[PRAAx] c ≐ centeredVertex J S zero a zero)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin J)
    (hl : Γ ⊢[PRAAx] le (A0*S) (B0*a)) (hr : Γ ⊢[PRAAx] le (a+g) S)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (uf : Γ ⊢[PRAAx] bounded f fn fd) :
    Γ ⊢[PRAAx] lower (factor f (qsub c r0)) fd fn :=
  ExplicitPartCentre.centre_weight_lower f r0 c fl fv A0 B0 g S fn fd hfl hfv hA0 hB0 hg hS hfn hfd
    lf uf (vertex_positive c r0 J S a hS hc hr0) (vertex_lower c r0 J S a A0 B0 hS hB0 hc hr0 hl)
    (vertex_reflected_positive c r0 J S a hS hc hr0 (le_trans (le_add_right a g) hr))
    (vertex_one_lower c r0 J S a g hS hc hr0 hr)

/-- **`weightUpper` at a real vertex `a/S` with `A₀/B₀ ≤ a/S ≤ 1 − g/S`**:
`|c(s)| ≤ fv·(B₀·S)/(fl·(A₀·g))`. -/
theorem vertex_weight_upper (f c r0 J S a g A0 B0 fl fv : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hg : Γ ⊢[PRAAx] le one g)
    (hA0 : Γ ⊢[PRAAx] le one A0) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hc : Γ ⊢[PRAAx] c ≐ centeredVertex J S zero a zero)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin J)
    (hl : Γ ⊢[PRAAx] le (A0*S) (B0*a)) (hr : Γ ⊢[PRAAx] le (a+g) S)
    (lf : Γ ⊢[PRAAx] lower f fl fv) :
    Γ ⊢[PRAAx] bounded (factor f (qsub c r0)) (fv*(B0*S)) (fl*(A0*g)) :=
  ExplicitPartCentre.centre_weight_upper f r0 c fl fv A0 B0 g S hfl hfv hA0 hB0 hg hS lf
    (vertex_lower c r0 J S a A0 B0 hS hB0 hc hr0 hl) (vertex_one_lower c r0 J S a g hS hc hr0 hr)

/-! ### The mesh of the real segment -/

/-- `A₀·S ≤ B₀·(a₀ ∸ i)` for `i ≤ Nm`, from `A₀·S + B₀·Nm ≤ B₀·a₀`. -/
theorem mesh_index_lower (S a0 Nm i A0 B0 : PTm n) (hB0 : Γ ⊢[PRAAx] le one B0)
    (cut : Γ ⊢[PRAAx] le (A0*S+B0*Nm) (B0*a0)) (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] le (A0*S) (B0*monus a0 i) := by
  have h2 : Γ ⊢[PRAAx] le (B0*i) (B0*a0) := by ipra_le sl cut + 𝔞 B0 * sl hi + 𝔞 A0 * 𝔞 S
  have e := natEq (eq_add_of_le (Common.mul_cancel_le hB0 h2))
  ipra_le sl cut + 𝔞 B0 * sl hi with 𝔞 B0 * e

/-- `(a₀ ∸ i) + g ≤ S` from `a₀ + g ≤ S`. -/
theorem mesh_index_upper (S a0 i g : PTm n) (hg : Γ ⊢[PRAAx] le (a0+g) S) :
    Γ ⊢[PRAAx] le (monus a0 i+g) S := by
  have h := Common.monus_le_self (Γ := Γ) a0 i
  ipra_le sl hg + sl h

section Mesh

variable (J S a0 : PTm 1) (Nm i x c r0 g A0 B0 : PTm n)

/-- **The position of the mesh points in the plane**: `s = c(i, x) − r0` is a nonnegative real
with `|s| ≥ A₀/B₀`, `1 − s` is a nonnegative real, and `|c(i, x) − chartOne r0| ≥ g/S`. -/
theorem mesh_real_point (hS : Γ ⊢[PRAAx] le one (inst1 S x)) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hc : Γ ⊢[PRAAx] c ≐ inst2 (meshPoint J S a0) i x)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin (inst1 J x))
    (cut : Γ ⊢[PRAAx] le (A0*inst1 S x+B0*Nm) (B0*inst1 a0 x))
    (hg : Γ ⊢[PRAAx] le (inst1 a0 x+g) (inst1 S x)) (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] positive (qsub c r0) ⋏
      lower (qsub c r0) A0 B0 ⋏
      positive (qsub qone (qsub c r0)) ⋏
      lower (qsub c (chartOne r0)) g (inst1 S x) := by
  have hl := mesh_index_lower (inst1 S x) (inst1 a0 x) Nm i A0 B0 hB0 cut hi
  have hu := mesh_index_upper (inst1 S x) (inst1 a0 x) i g hg
  rw [mesh_point_at] at hc
  exact .andI (vertex_positive c r0 _ _ _ hS hc hr0)
    (.andI (vertex_lower c r0 _ _ _ A0 B0 hS hB0 hc hr0 hl)
      (.andI (vertex_reflected_positive c r0 _ _ _ hS hc hr0
          (le_trans (le_add_right _ g) hu))
        (vertex_one_lower c r0 _ _ _ g hS hc hr0 hu)))

/-- **The separation of the mesh points from a real barrier vertex to the left of the mesh**:
`|c(i, x) − rb| ≥ gb/S` for `rb ≐ centeredVertex J(x) S(x) 0 ib 0`, `ib + gb + Nm ≤ a₀`. -/
theorem mesh_barrier_lower (rb ib gb : PTm n) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (hc : Γ ⊢[PRAAx] c ≐ inst2 (meshPoint J S a0) i x)
    (hrb : Γ ⊢[PRAAx] rb ≐ centeredVertex (inst1 J x) (inst1 S x) zero ib zero)
    (hb : Γ ⊢[PRAAx] le (ib+gb+Nm) (inst1 a0 x)) (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] lower (qsub c rb) gb (inst1 S x) := by
  have hia : Γ ⊢[PRAAx] le i (inst1 a0 x) := by ipra_le sl hb + sl hi + 𝔞 ib + 𝔞 gb
  have e := natEq (eq_add_of_le hia)
  have hb' : Γ ⊢[PRAAx] le (ib+gb) (monus (inst1 a0 x) i) := by ipra_le sl hb + sl hi with e
  rw [mesh_point_at] at hc
  exact vertex_barrier_lower c _ _ _ rb ib gb hS hc hrb hb'

/-- **`explicitPart` at the mesh points, with constants independent of the index.** -/
theorem mesh_regular_bounded (K rb κ f Kn Kd kn kd fl fv eb Fb : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x)) (hg1 : Γ ⊢[PRAAx] le one g)
    (hA0 : Γ ⊢[PRAAx] le one A0) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (heb : Γ ⊢[PRAAx] le one eb) (hFb : Γ ⊢[PRAAx] le one Fb)
    (hc : Γ ⊢[PRAAx] c ≐ inst2 (meshPoint J S a0) i x)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin (inst1 J x))
    (cut : Γ ⊢[PRAAx] le (A0*inst1 S x+B0*Nm) (B0*inst1 a0 x))
    (hg : Γ ⊢[PRAAx] le (inst1 a0 x+g) (inst1 S x)) (hi : Γ ⊢[PRAAx] le i Nm)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (farb : Γ ⊢[PRAAx] lower (qsub c rb) eb Fb)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκ : Γ ⊢[PRAAx] bounded κ kn kd) :
    Γ ⊢[PRAAx] bounded
      (regular K (qsub rb r0) κ f (qsub c r0))
      (regularNum Kn Kd kn kd fl fv A0 B0 g (inst1 S x) eb Fb) (regularDen Kd kd fl A0 g eb) :=
  have pos := mesh_real_point J S a0 Nm i x c r0 g A0 B0 hS hB0 hc hr0 cut hg hi
  ExplicitPartCentre.centre_regular_bounded K rb κ f r0 c Kn Kd kn kd fl fv A0 B0 g (inst1 S x) eb
    Fb hKd hkd hfl hfv hA0 hB0 hg1 hS heb hFb lf pos.andE₂.andE₁ pos.andE₂.andE₂.andE₂ farb hK hκ

/-- **`weightPos` at the mesh points.** -/
theorem mesh_weight_positive (f fl fv : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x)) (hg1 : Γ ⊢[PRAAx] le one g)
    (hA0 : Γ ⊢[PRAAx] le one A0) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hc : Γ ⊢[PRAAx] c ≐ inst2 (meshPoint J S a0) i x)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin (inst1 J x))
    (cut : Γ ⊢[PRAAx] le (A0*inst1 S x+B0*Nm) (B0*inst1 a0 x))
    (hg : Γ ⊢[PRAAx] le (inst1 a0 x+g) (inst1 S x)) (hi : Γ ⊢[PRAAx] le i Nm)
    (hfc : Γ ⊢[PRAAx] canonical f) (pf : Γ ⊢[PRAAx] positive f)
    (lf : Γ ⊢[PRAAx] lower f fl fv) :
    Γ ⊢[PRAAx] positive (factor f (qsub c r0)) :=
  have pos := mesh_real_point J S a0 Nm i x c r0 g A0 B0 hS hB0 hc hr0 cut hg hi
  ExplicitPartCentre.centre_weight_positive f r0 c fl fv A0 B0 g (inst1 S x) hfl hfv hA0 hB0 hg1 hS
    hfc pf lf pos.andE₁ pos.andE₂.andE₁ pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂

/-- **`weightLower` at the mesh points**: `kl/kv = fd/fn`. -/
theorem mesh_weight_lower (f fl fv fn fd : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x)) (hg1 : Γ ⊢[PRAAx] le one g)
    (hA0 : Γ ⊢[PRAAx] le one A0) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hfn : Γ ⊢[PRAAx] le one fn) (hfd : Γ ⊢[PRAAx] le one fd)
    (hc : Γ ⊢[PRAAx] c ≐ inst2 (meshPoint J S a0) i x)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin (inst1 J x))
    (cut : Γ ⊢[PRAAx] le (A0*inst1 S x+B0*Nm) (B0*inst1 a0 x))
    (hg : Γ ⊢[PRAAx] le (inst1 a0 x+g) (inst1 S x)) (hi : Γ ⊢[PRAAx] le i Nm)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (uf : Γ ⊢[PRAAx] bounded f fn fd) :
    Γ ⊢[PRAAx] lower (factor f (qsub c r0)) fd fn :=
  have pos := mesh_real_point J S a0 Nm i x c r0 g A0 B0 hS hB0 hc hr0 cut hg hi
  ExplicitPartCentre.centre_weight_lower f r0 c fl fv A0 B0 g (inst1 S x) fn fd hfl hfv hA0 hB0 hg1
    hS hfn hfd lf uf pos.andE₁ pos.andE₂.andE₁ pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂

/-- **`weightUpper` at the mesh points**: `|c(s)| ≤ fv·(B₀·S)/(fl·(A₀·g))`. -/
theorem mesh_weight_upper (f fl fv : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x)) (hg1 : Γ ⊢[PRAAx] le one g)
    (hA0 : Γ ⊢[PRAAx] le one A0) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hc : Γ ⊢[PRAAx] c ≐ inst2 (meshPoint J S a0) i x)
    (hr0 : Γ ⊢[PRAAx] r0 ≐ chartOrigin (inst1 J x))
    (cut : Γ ⊢[PRAAx] le (A0*inst1 S x+B0*Nm) (B0*inst1 a0 x))
    (hg : Γ ⊢[PRAAx] le (inst1 a0 x+g) (inst1 S x)) (hi : Γ ⊢[PRAAx] le i Nm)
    (lf : Γ ⊢[PRAAx] lower f fl fv) :
    Γ ⊢[PRAAx] bounded (factor f (qsub c r0))
      (fv*(B0*inst1 S x)) (fl*(A0*g)) :=
  have pos := mesh_real_point J S a0 Nm i x c r0 g A0 B0 hS hB0 hc hr0 cut hg hi
  ExplicitPartCentre.centre_weight_upper f r0 c fl fv A0 B0 g (inst1 S x) hfl hfv hA0 hB0 hg1 hS lf
    pos.andE₂.andE₁ pos.andE₂.andE₂.andE₂

end Mesh

#print axioms vertex_point
#print axioms vertex_one_lower
#print axioms vertex_barrier_lower
#print axioms vertex_regular_bounded
#print axioms vertex_weight_positive
#print axioms vertex_weight_lower
#print axioms vertex_weight_upper
#print axioms mesh_real_point
#print axioms mesh_barrier_lower
#print axioms mesh_regular_bounded
#print axioms mesh_weight_positive
#print axioms mesh_weight_lower
#print axioms mesh_weight_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ExplicitPartMesh
