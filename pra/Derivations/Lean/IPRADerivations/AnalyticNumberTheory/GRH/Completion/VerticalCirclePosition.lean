import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexTranslation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets

/-!
# Room for continuation circles at the vertical RH grid vertices

The report grid has real parts between `1/2` and `4` and heights at most `J + 2`.
Its chart is translated by `anchor J = 1024·(J+12)^2`. On this grid a centre is
within `anchor J − 15/32`, leaving `1/32` for a circle in the fine disk
of radius `anchor J − 7/16`. The same cleared square bound applies below
and above the axis, since it only uses the square of the height.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCirclePosition

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code eval_re_code eval_im_code normSq normSq_code)
open GaussianRationalHorner (represents scalar_congr)
open GaussianRationalMetric (bounded bounded_of_cleared)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_at_least_1024)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RightGridVertexTranslation (centered_vertex_represents vertexNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

/-- The numerator of `anchor J − 15/32`. -/
def radiusNumerator (J : PTm n) : PTm n := monus (num 32*anchor J) (num 15)

private theorem radius_eq (J : PTm n) :
    Γ ⊢[PRAAx] num 32*anchor J ≐ num 15+radiusNumerator J := by
  have hA := anchor_at_least_1024 (Γ := Γ) J
  exact eq_add_of_le (by ipra_le 32 * sl hA + 32753)

private theorem abscissa_le_anchor (J S i : PTm n) (hi : Γ ⊢[PRAAx] le i (num 4*S)) :
    Γ ⊢[PRAAx] le i (S*anchor J) := by
  have hA := anchor_at_least_1024 (Γ := Γ) J
  ipra_le sl hi + 𝔞 S * (sl hA + 1020)

/-- At an RH-grid vertex the cleared squared distance is bounded by the square
of `anchor J − 15/32`. -/
theorem cleared_bound (J S i j d N : PTm n)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hi : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j ((J+two)*S))
    (hN : Γ ⊢[PRAAx] N ≐ monus (S*anchor J) i*monus (S*anchor J) i+j*j) :
    Γ ⊢[PRAAx] le ((num 32*num 32)*N) ((radiusNumerator J*radiusNumerator J)*(S*S)) := by
  let A := anchor J
  let R := radiusNumerator J
  let X := monus (S*A) i
  have hA := anchor_at_least_1024 (Γ := Γ) J
  have eA : Γ ⊢[PRAAx] A ≐ num 1024*((J+num 12)*(J+num 12)) :=
    congrMul (pw_numeral 2 10) (Common.pw_two _)
  have hR : Γ ⊢[PRAAx] le A R := by
    ipra_le 31 * sl hA + 31729 with -natEq (radius_eq (Γ := Γ) J)
  have hJ : Γ ⊢[PRAAx] le (J+two) (J+num 12) := by ipra_le 10
  have hHeight : Γ ⊢[PRAAx] le (num 1024*(j*j)) (R*(S*S)) := by
    ipra_le 1024 * sl (Common.mul_le_mul hj hj) +
      1024 * 𝔞 S * 𝔞 S * sl (Common.mul_le_mul hJ hJ) + 𝔞 S * 𝔞 S * sl hR
      with 𝔞 S * 𝔞 S * natEq eA
  have hX : Γ ⊢[PRAAx] num 32*X+(S+num 16*d) ≐ R*S := by
    ipra_lc -32 * natEq (eq_add_of_le (abscissa_le_anchor J S i hi)) +
      𝔞 S * natEq (radius_eq (Γ := Γ) J) - 16 * natEq ed
  ipra_le sl hHeight + 16 * 𝔞 d * 𝔞 R * 𝔞 S + 32 * 𝔞 X * (𝔞 S + 16 * 𝔞 d) with
    -1024 * natEq hN - (32 * 𝔞 X + 𝔞 R * 𝔞 S) * natEq hX

/-- The closed disk about a vertex within `anchor J − 15/32` stays in the fine
position disk when its radius is at most `1/32`. This is the `fit` guard of
`CircleDataJoin.circle_data_of_centre`, with `Pn = radiusNumerator J`, `Pd = 32`. -/
theorem circle_fit (J U V r : PTm n)
    (hr : Γ ⊢[PRAAx] le (two*(num 16*(U*r))) V) :
    Γ ⊢[PRAAx] le ((radiusNumerator J*V+U*r*num 32)*num 16)
      (monus (num 16*anchor J) (num 7)*(num 32*V)) := by
  have hA := anchor_at_least_1024 (Γ := Γ) J
  have h7 : Γ ⊢[PRAAx] le (num 7) (num 16*anchor J) := by ipra_le 16 * sl hA + 16377
  ipra_le 16 * sl hr with
    -32 * 𝔞 V * natEq (eq_add_of_le h7) + 16 * 𝔞 V * natEq (radius_eq (Γ := Γ) J)

/-- Either sign of the ordinate gives the same radius bound from the exact
Gaussian numerator and denominator of the vertex. -/
theorem vertex_of_representation (J S i j d z a : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hi : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j ((J+two)*S)) (hz : Γ ⊢[PRAAx] represents z a S)
    (hN : Γ ⊢[PRAAx] normSq a ≐ monus (S*anchor J) i*monus (S*anchor J) i+j*j) :
    Γ ⊢[PRAAx] bounded z (radiusNumerator J) (num 32) :=
  bounded_of_cleared _ _ _ _ _ hS (Common.one_le_succ (num 31)) hz
    (cleared_bound J S i j d _ ed hi hj hN)

/-- A vertex above the real axis on the actual RH report grid. -/
theorem vertex (J S i j d : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hi : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j ((J+two)*S)) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S zero i j) (radiusNumerator J) (num 32) := by
  refine vertex_of_representation J S i j d _ _ hS ed hi hj (centered_vertex_represents J S zero i j hS) ?_
  have ex := natEq (eq_add_of_le (abscissa_le_anchor J S i hi))
  apply deriveNat
  ipra_simps
  simp only [vertexNumerator, normSq_code, ZT.toZ]
  ipra_simps
  rw [ex]
  ring

/-- The lower vertex, in the literal `VerticalSegmentVertex.mirrorVertex` representation. -/
theorem mirror_vertex (J S i j d : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hi : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j ((J+two)*S)) :
    Γ ⊢[PRAAx] bounded
      (pairT (normalize (⟨i, S*anchor J⟩ : ZT n) S) (normalize (⟨zero, j⟩ : ZT n) S))
      (radiusNumerator J) (num 32) := by
  let a : PTm n := code ⟨i, S*anchor J⟩ ⟨zero, j⟩
  refine vertex_of_representation J S i j d _ a hS ed hi hj ?_ ?_
  · refine .andI
      (scalar_congr (fst_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
      (scalar_congr (snd_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
    · apply ZT.derive
      simp only [a, eval_re_code]
    · apply ZT.derive
      simp only [a, eval_im_code]
  · have ex := natEq (eq_add_of_le (abscissa_le_anchor J S i hi))
    apply deriveNat
    ipra_simps
    simp only [a, normSq_code, ZT.toZ]
    ipra_simps
    rw [ex]
    ring

#print axioms cleared_bound
#print axioms circle_fit
#print axioms vertex
#print axioms mirror_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCirclePosition
