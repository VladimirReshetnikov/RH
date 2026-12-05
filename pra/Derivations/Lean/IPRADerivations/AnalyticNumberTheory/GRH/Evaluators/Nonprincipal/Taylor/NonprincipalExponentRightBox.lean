import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula

/-!
# Exact right-box tests for arbitrary nonprincipal characters

The same bounded rational mesh tests the actual exponent-based table
for any positive modulus. The derivative and disk bounds transfer the
vertex margins to the actual analytic function.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentRightBox

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open DirichletCharacter Polynomial StandardArithmetic
open StandardGaussianFiniteFolds (eval_numeral)
open RationalIntegerNormalization (normalize)
open RationalArgmin (rationalLE)
open QuadraticRightBoxGrid (centeredVertex normSquare read_centeredVertex read_vertexGuard_iff
  re_box_lower norm_box_change mesh_payment)
open PrincipalRightBoxGrid (denominator meshBase first vertex box_margin_of_vertices)
open PrincipalRightRationalGrid (samplingPrecision sampling_payment)
open PrincipalRightGridFormula (denominatorT samplingPrecisionT read_denominatorT read_samplingPrecisionT)
open PrincipalApproximantBounds (derivativeCap)
open ComplexQuarticBoxCover (InBox)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorTable (scheduledTable computedApproximant read_scheduled computedApproximant_error)
open QuarticTaylorApproximation (anchor innerRadius mem_inner_disk_of_rectangle)
open scoped Fm

variable {n : ℕ}

/-- A rational squared-norm test on one actual scheduled Horner value. -/
def vertexGuard (C q h J k D S H i j : PTm n) : Fm PTm n :=
  rationalLE (normalize (ZT.ofNat one) (D*D))
    (normSquare (GaussianRationalHorner.evaluate (scheduledTable C q h J k) (centeredVertex J S H i j)))

/-- All active finite rational tests for the given exponent table. -/
def GridCertified (C q h J L H D : PTm n) (e : Fin n → ℕ) : Prop :=
  let S := denominator (termValue q e) (termValue L e) (termValue H e) (termValue D e)
  ∀ i : Fin (4*S+1), ∀ j : Fin (2*termValue H e*S+1),
    first (termValue q e) (termValue L e) (termValue H e) (termValue D e) ≤ i.val →
      naturalTerms.Holds (vertexGuard C q h J (samplingPrecisionT D) D
        (denominatorT q L H D) H (num i.val) (num j.val)) e

theorem vertexGuard_iff (C q h J k D S H i j : PTm n) (e : Fin n → ℕ)
    (hD : 0 < termValue D e) (hS : 0 < termValue S e) :
    naturalTerms.Holds (vertexGuard C q h J k D S H i j) e ↔
      1/(termValue D e : ℝ) ≤ ‖(computedApproximant C q h J k e).eval
        (vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e))‖ := by
  rw [vertexGuard,read_vertexGuard_iff _ _ _ hD,read_scheduled,
    read_centeredVertex _ _ _ _ _ _ hS,sub_add_cancel]

/-- The actual rational mesh tests give the report margin on the whole box. -/
theorem LFunction_box_margin (C q h J L H D : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified C q h J L H D e) {z : ℂ} (hz : InBox (termValue L e) (termValue H e) z) :
    1/(2*(termValue D e : ℝ)) ≤ ‖χ.LFunction z‖ := by
  let Q := termValue q e
  let L' := termValue L e
  let H' := termValue H e
  let D' := termValue D e
  let J' := termValue J e
  let S := denominator Q L' H' D'
  let k := samplingPrecisionT D
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hS : 0 < S := by unfold S denominator meshBase derivativeCap; positivity
  have hS' : 0 < termValue (denominatorT q L H D) e := by rw [read_denominatorT]; exact hS
  refine box_margin_of_vertices Q L' H' D' hL hD χ.LFunction (computedApproximant C q h J k e).eval
    (fun w hw => (computedApproximant_error C q h J k e χ hχ hh hrows
      (mem_inner_disk_of_rectangle J' (re_box_lower hw) hw.2.1 (hw.2.2.trans (by exact_mod_cast hHJ)))).trans
      (by rw [show termValue k e = samplingPrecision D' from read_samplingPrecisionT D e]; exact sampling_payment D' hD))
    (fun z w hz hw hdist =>
      (norm_box_change χ hχ L' H' hz hw).trans
        ((mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)).trans (mesh_payment Q L' H' D' hQ hL hD)))
    (fun i j hi => by
      have hv := (vertexGuard_iff C q h J k D (denominatorT q L H D) H (num i.val) (num j.val) e hD hS').1 (hc i j hi)
      simpa only [S,Q,L',H',D',eval_numeral,read_denominatorT] using hv) hz

/-- Literal rational certification gives the comparison for any common
split approximation to the same analytic character. -/
theorem log_derivative_error_of_certified_box (C q h J L H D : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified C q h J L H D e)
    (P : Polynomial ℂ) {ε : ℝ} (hε : ε ≤ 1/(4*(termValue D e : ℝ)))
    (happrox : ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖P.eval z-χ.LFunction z‖ ≤ ε) {z : ℂ} (hz : InBox (termValue L e) (termValue H e) z) :
    1/(4*(termValue D e : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv χ.LFunction z/χ.LFunction z‖ ≤
        (1024*(termValue D e : ℝ)+8*(termValue D e : ℝ)^2*
          (QuarticSplitLogDerivative.derivativeCap (termValue q e) (termValue J e) : ℝ))*ε := by
  let μ : ℝ := 1/(2*(termValue D e : ℝ))
  have hD' : (0 : ℝ) < termValue D e := Nat.cast_pos.2 hD
  have hμ : 0 < μ := by unfold μ; positivity
  have hhalf : μ/2 = 1/(4*(termValue D e : ℝ)) := by unfold μ; ring
  have hheight : |z.im| ≤ (termValue J e : ℝ)+8 := hz.2.2.trans (by exact_mod_cast hHJ)
  obtain ⟨hP,hcomp⟩ := QuarticSplitLogDerivative.log_derivative_error_of_nonprincipal_disk_approximation
    χ hχ (termValue J e) P hμ (by rwa [hhalf]) happrox (re_box_lower hz) hz.2.1 hheight
    (LFunction_box_margin C q h J L H D e χ hχ hh hrows hL hD hHJ hc hz)
  rw [hhalf] at hP
  refine ⟨hP,hcomp.trans_eq ?_⟩
  unfold μ
  field_simp [hD'.ne']
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentRightBox
