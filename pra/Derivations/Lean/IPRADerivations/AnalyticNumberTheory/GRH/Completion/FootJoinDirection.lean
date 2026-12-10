import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementTurn

/-!
# The direction that turns the last real step into the step of the vertical mesh

## The two steps

The stage charts of the real continuation on a base grid `g` have the step vector
`μ = joinScale g = −(u/v')` (`ModelJoinPath`: `s = σ_t − (u/v')·ζ`, the centres move to the left by
`u/(2v')` per stage; `u = shiftNumerator`, `v' = shiftDenominator`). The vertical mesh with the
denominator `S` has the step vector `upVector S = −2·upStep S = 2·√−1/S`
(`VerticalAgreementMesh`: the centres move up by `1/S` per stage). The direction `v` with

    `upVector S ≐ μ·v`

is therefore `v = −2·v'·√−1/(S·u)`, of modulus `2v'/(S·u)`: the ratio of the vertical step `1/S`
to the real step `u/(2v')`.

## Results (arbitrary terms, arbitrary context)

* `turnDirection u v' S`: the Gaussian rational `−2v'·√−1/(S·u)`;
* `direction_step`: **`stageScale u v'·turnDirection u v' S ≐ meshVector (upStep S)`** from
  `1 ≤ u`, `1 ≤ v'`, `1 ≤ S`;
* `direction_imaginary`: `turnDirection u v' S` is purely imaginary;
* `direction_modulus`: `|turnDirection u v' S| ≤ 2v'/(S·u)`;
* `direction_bounded`: **`|turnDirection u v' S| ≤ 1` from `2·v' ≤ S·u`**: the vertical mesh is at
  least as fine as the last real step;
* `turnProgram g S`: the direction as a program of the datum; `direction_up_vector`:
  **`joinScale g (x)·turnProgram g S (x) ≐ upVector S (x)`**;
* `turned_chart_congr`: the first chart of `VerticalAgreementTurn.turnedChart` may be replaced by an
  equal coefficient list; `polar_chart_congr`: the centre and the step of a chart of the pole sum
  may be replaced by equal terms;
* `polar_foot_turned`: **the chart of the pole sum at the first centre of the vertical path, with
  the step `μ'`, is the chart at the last real centre with the step `μ` read in the direction
  `v`**, from `c' ≐ c` and `μ' ≐ μ·v`;
* `anchor_foot_turned`: **the scaled anchor germ with the rate `κ'` and the scalar `lam'` is the
  scaled anchor germ with the rate `κ` and the scalar `lam` read in the direction `v`**, from
  `κ' ≐ κ·v` and `lam' ≐ lam`.

## When `|v| ≤ 1` fails

`|v| ≤ 1` is equivalent to `2·v' ≤ S·u` (`direction_bounded` proves the direction that is used).
If the vertical mesh is coarser than the last real step the turning lemma
`VerticalAgreementTurn.turned_inner` does not apply: the turned charts are read on the disk
`|ζ·v| ≤ |v|/8`, larger than the inner disk of the real agreement. The option taken here is the
hypothesis `2·v' ≤ S·u`, a lower bound on the denominator `S` of the vertical mesh. The other
option, an agreement on a larger disk of the real chart, is not available: the real continuation
concludes the agreement on the inner disk only.

Not proved here (named hypotheses): `1 ≤ u`, `1 ≤ v'`, `1 ≤ S`, `2·v' ≤ S·u`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinDirection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianExponentialImaginaryAxis (imaginary imaginary_of_code)
open GaussianRationalCoefficientScaling (scaled subst_scaled)
open GaussianRationalHorner (evaluate qmul subst_qmul ofGaussian ofGaussian_represents
  positive_product)
open GaussianRationalMetric (bounded bounded_of_cleared qnegative)
open GaussianRationalTranslation (evaluate_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ChartDictionaryAffine (stageScale)
open ModelJoinPath (joinScale join_scale_at)
open AnchorGermTable (anchorGerm subst_anchorGerm)
open PoleSumChart (polarChart subst_polarChart)
open VerticalSegmentVertex (upStep upNumerator)
open VerticalAgreementMesh (meshVector upVector up_vector_at)
open VerticalAgreementTurn (turnedChart subst_turnedChart turned_at polar_turned anchor_turned
  scaled_turned)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The direction -/

/-- The numerator `−2v'·√−1`. -/
def turnNumerator (v' : PTm n) : PTm n := code (ZT.ofNat zero) ⟨zero, two*v'⟩

/-- **The direction** `−2v'·√−1/(S·u)`. -/
def turnDirection (u v' S : PTm n) : PTm n := ofGaussian (turnNumerator v') (S*u)

ipra_subst turnNumerator [ZT.subst, ZT.ofNat]
ipra_subst turnDirection

theorem turn_numerator_norm (v' : PTm n) :
    Γ ⊢[PRAAx] normSq (turnNumerator v') ≐ (two*v')*(two*v') := by
  apply deriveNat; rw [turnNumerator, normSq_code]; simp only [ZT.toZ, ZT.ofNat]; ipra_simps; ring

/-- **The real step turned by the direction is the step of the vertical mesh.** -/
theorem direction_step (u v' S : PTm n) (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v')
    (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qmul (stageScale u v') (turnDirection u v' S) ≐ meshVector (upStep S) := by
  have hSu : Γ ⊢[PRAAx] le one (S*u) := positive_product S u hS hu
  ipra_gauss_eq with [hu, hv, hS, hSu] using [stageScale, turnDirection, turnNumerator, meshVector,
    upStep, upNumerator, radiusPoint, radiusNumerator]

/-- The direction is purely imaginary. -/
theorem direction_imaginary (u v' S : PTm n) (hu : Γ ⊢[PRAAx] le one u)
    (hS : Γ ⊢[PRAAx] le one S) : Γ ⊢[PRAAx] imaginary (turnDirection u v' S) :=
  imaginary_of_code ⟨zero, two*v'⟩ (S*u) (positive_product S u hS hu)

/-- `|v| ≤ 2v'/(S·u)`. -/
theorem direction_modulus (u v' S : PTm n) (hu : Γ ⊢[PRAAx] le one u)
    (hS : Γ ⊢[PRAAx] le one S) : Γ ⊢[PRAAx] bounded (turnDirection u v' S) (two*v') (S*u) :=
  let hSu : Γ ⊢[PRAAx] le one (S*u) := positive_product S u hS hu
  bounded_of_cleared _ _ _ _ _ hSu hSu (ofGaussian_represents _ _ hSu)
    (le_congr ((congrMul (.eqRefl _) (turn_numerator_norm v')).eqTrans (by ipra_ring)).eqSymm
      (.eqRefl _) (le_refl _))

/-- **`|v| ≤ 1` if the vertical mesh is at least as fine as the last real step**: `2·v' ≤ S·u`. -/
theorem direction_bounded (u v' S : PTm n) (hu : Γ ⊢[PRAAx] le one u) (hS : Γ ⊢[PRAAx] le one S)
    (fine : Γ ⊢[PRAAx] le (two*v') (S*u)) : Γ ⊢[PRAAx] bounded (turnDirection u v' S) one one :=
  bounded_radius_mono _ (two*v') (S*u) one one (positive_product S u hS hu) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm fine)
    (direction_modulus u v' S hu hS)

/-! ### The direction as a program of the datum -/

/-- The direction for the base grid `g` and the vertical mesh of the denominator `S`. -/
def turnProgram (g : Grid) (S : PTm 1) : PTm 1 :=
  turnDirection (scalarAt g.shiftNumerator (var 0)) (scalarAt g.shiftDenominator (var 0))
    (inst1 S (var 0))

theorem turn_program_at (g : Grid) (S : PTm 1) (x : PTm n) :
    inst1 (turnProgram g S) x =
      turnDirection (scalarAt g.shiftNumerator x) (scalarAt g.shiftDenominator x) (inst1 S x) := by
  change Syn.subst ![x] (turnProgram g S) = _
  simp only [turnProgram, subst_turnDirection, subst_scalarAt, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero]

/-- **The step of the vertical mesh is the last real step turned by the direction.** -/
theorem direction_up_vector (g : Grid) (S : PTm 1) (x : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hS : Γ ⊢[PRAAx] le one (inst1 S x)) :
    Γ ⊢[PRAAx] qmul (inst1 (joinScale g) x) (inst1 (turnProgram g S) x) ≐ inst1 (upVector S) x := by
  rw [join_scale_at, turn_program_at, up_vector_at]
  exact direction_step _ _ _ hu hv hS

theorem turn_program_imaginary (g : Grid) (S : PTm 1) (x : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hS : Γ ⊢[PRAAx] le one (inst1 S x)) : Γ ⊢[PRAAx] imaginary (inst1 (turnProgram g S) x) := by
  rw [turn_program_at]; exact direction_imaginary _ _ _ hu hS

theorem turn_program_bounded (g : Grid) (S : PTm 1) (x : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (fine : Γ ⊢[PRAAx] le (two*scalarAt g.shiftDenominator x)
      (inst1 S x*scalarAt g.shiftNumerator x)) :
    Γ ⊢[PRAAx] bounded (inst1 (turnProgram g S) x) one one := by
  rw [turn_program_at]; exact direction_bounded _ _ _ hu hS fine

/-! ### The factors of the model in the direction -/

/-- The first chart of `turnedChart` may be replaced by an equal coefficient list. -/
theorem turned_chart_congr (New New' Old v : PTm n) (e : Γ ⊢[PRAAx] New' ≐ New)
    (h : Γ ⊢[PRAAx] turnedChart New Old v) : Γ ⊢[PRAAx] turnedChart New' Old v := by
  unfold turnedChart
  ipra_enter with [e, h] using [subst_turnedChart, subst_qmul]
  exact (evaluate_congr e (.eqRefl _)).eqTrans (turned_at _ _ _ (var 0) h)

/-- The centre and the step of a chart of the pole sum may be replaced by equal terms. -/
theorem polar_chart_congr (K rb q0 r0 Ru Wu Rt Wt c μ d c' μ' : PTm n)
    (hc : Γ ⊢[PRAAx] c' ≐ c) (hμ : Γ ⊢[PRAAx] μ' ≐ μ) :
    Γ ⊢[PRAAx] polarChart K rb q0 r0 Ru Wu Rt Wt c' μ' d ≐ polarChart K rb q0 r0 Ru Wu Rt Wt c μ d := by
  ipra_congr (polarChart (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : PTm 11)
    with [.eqRefl K, .eqRefl rb, .eqRefl q0, .eqRefl r0, .eqRefl Ru, .eqRefl Wu, .eqRefl Rt,
      .eqRefl Wt, hc, hμ, .eqRefl d]
    using [subst_polarChart]

/-- **The chart of the pole sum at the first centre of the vertical path is the chart at the last
real centre read in the direction `v`.** -/
theorem polar_foot_turned (K rb q0 r0 Ru Wu Rt Wt c μ d c' μ' v : PTm n)
    (hc : Γ ⊢[PRAAx] c' ≐ c) (hμ : Γ ⊢[PRAAx] μ' ≐ qmul μ v) :
    Γ ⊢[PRAAx] turnedChart (polarChart K rb q0 r0 Ru Wu Rt Wt c' μ' d)
      (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) v :=
  turned_chart_congr _ _ _ v (polar_chart_congr K rb q0 r0 Ru Wu Rt Wt c (qmul μ v) d c' μ' hc hμ)
    (polar_turned K rb q0 r0 Ru Wu Rt Wt c μ d v)

/-- **The scaled anchor germ of the vertical path is the scaled anchor germ of the real path read
in the direction `v`.** -/
theorem anchor_foot_turned (κ lam K κ' lam' v : PTm n)
    (hκ : Γ ⊢[PRAAx] κ' ≐ qmul κ v) (hlam : Γ ⊢[PRAAx] lam' ≐ lam) :
    Γ ⊢[PRAAx] turnedChart (scaled (anchorGerm κ' K) lam') (scaled (anchorGerm κ K) lam) v := by
  refine turned_chart_congr _ _ _ v ?_ (scaled_turned _ _ lam v (anchor_turned κ K v))
  ipra_congr (scaled (anchorGerm (var 0) (var 1)) (var 2) : PTm 3) with [hκ, .eqRefl K, hlam]
    using [subst_scaled, subst_anchorGerm]

#print axioms direction_step
#print axioms direction_imaginary
#print axioms direction_bounded
#print axioms direction_up_vector
#print axioms turn_program_bounded
#print axioms polar_foot_turned
#print axioms anchor_foot_turned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinDirection
