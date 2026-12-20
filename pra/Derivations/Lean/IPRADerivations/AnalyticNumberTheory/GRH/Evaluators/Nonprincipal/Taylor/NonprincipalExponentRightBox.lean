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
  nonprincipal_box_margin_of_vertices)
open PrincipalRightBoxGrid (denominator first vertex mesh_pos)
open PrincipalRightRationalGrid (sampling_payment)
open PrincipalRightGridFormula (denominatorT samplingPrecisionT read_denominatorT read_samplingPrecisionT)
open ComplexQuarticBoxCover (InBox)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorTable (pack scheduledTable computedApproximant read_scheduled computedApproximant_error)
open QuarticTaylorApproximation (anchor innerRadius)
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

/-- Reading the mesh as a family of inequalities depends only on the natural input values. -/
theorem gridAt_values {k : ℕ} (C q h J L H D : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e) :
    let S := denominator (termValue q e) (termValue L e) (termValue H e) (termValue D e)
    GridCertified C q h J L H D e ↔
      ∀ i j : ℕ, i < 4*S+1 → j < 2*termValue H e*S+1 →
        first (termValue q e) (termValue L e) (termValue H e) (termValue D e) ≤ i →
        1/(termValue D e : ℝ) ≤ ‖(computedApproximant C q h J (samplingPrecisionT D) e).eval
          (vertex S (termValue H e) i j)‖ := by
  have hS : 0 < termValue (denominatorT q L H D) e := by
    rw [read_denominatorT]
    exact mesh_pos _ _ _ _ hq hL hD
  have check (i j : ℕ) := vertexGuard_iff C q h J (samplingPrecisionT D) D
    (denominatorT q L H D) H (num i) (num j) e hD hS
  simp only [eval_numeral, read_denominatorT] at check
  exact ⟨fun cert i j hi hj ha => (check i j).1 (cert ⟨i,hi⟩ ⟨j,hj⟩ ha),
    fun cert i j ha => (check i.val j.val).2 (cert i.val j.val i.isLt j.isLt ha)⟩

/-- The same table and schedule values give the same grid certificate,
even in environments of different arities. -/
theorem gridAt_congr {k l : ℕ} {C q h J L H D : PTm k} {e : Fin k → ℕ}
    {C' q' h' J' L' H' D' : PTm l} {e' : Fin l → ℕ}
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e)
    (c : termValue C e = termValue C' e') (a : termValue q e = termValue q' e')
    (b : termValue h e = termValue h' e') (j : termValue J e = termValue J' e')
    (l₁ : termValue L e = termValue L' e') (r : termValue H e = termValue H' e')
    (d : termValue D e = termValue D' e') :
    GridCertified C q h J L H D e ↔ GridCertified C' q' h' J' L' H' D' e' := by
  have x := gridAt_values C q h J L H D e hq hL hD
  have y := gridAt_values C' q' h' J' L' H' D' e' (a ▸ hq) (l₁ ▸ hL) (d ▸ hD)
  dsimp only at x y
  rw [x,y]
  simp only [computedApproximant, pack, pairT, eval_add, eval_mul, read_samplingPrecisionT,
    c, a, b, j, l₁, r, d]

/-- The scheduled approximation error throughout the box is at most a
quarter of the margin tested at each vertex. -/
theorem grid_sample_error (C q h J L H D : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    {z : ℂ} (hz : InBox (termValue L e) (termValue H e) z) :
    ‖(computedApproximant C q h J (samplingPrecisionT D) e).eval z-χ.LFunction z‖ ≤
      1/(4*(termValue D e : ℝ)) := by
  refine (computedApproximant_error C q h J (samplingPrecisionT D) e χ hχ hh hrows
    (hz.mem_inner_disk hHJ)).trans ?_
  rw [read_samplingPrecisionT]
  exact sampling_payment _ hD

/-- The actual rational mesh tests give the report margin on the whole box. -/
theorem LFunction_box_margin (C q h J L H D : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified C q h J L H D e) {z : ℂ} (hz : InBox (termValue L e) (termValue H e) z) :
    1/(2*(termValue D e : ℝ)) ≤ ‖χ.LFunction z‖ := by
  have checks := (gridAt_values C q h J L H D e (NeZero.pos _) hL hD).1 hc
  exact nonprincipal_box_margin_of_vertices χ hχ (termValue L e) (termValue H e) (termValue D e)
    hL hD (computedApproximant C q h J (samplingPrecisionT D) e).eval
    (fun _ hw => grid_sample_error C q h J L H D e χ hχ hh hrows hD hHJ hw)
    (fun i j hi => checks i.val j.val i.isLt j.isLt hi) hz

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
          (QuarticSplitLogDerivative.derivativeCap (termValue q e) (termValue J e) : ℝ))*ε :=
  QuarticSplitLogDerivative.log_derivative_error_of_nonprincipal_box χ hχ hD hHJ P hε happrox hz
    (LFunction_box_margin C q h J L H D e χ hχ hh hrows hL hD hHJ hc hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentRightBox
