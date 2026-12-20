import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentGridFormula

/-!
# Standard-model existence of nonprincipal mesh certificates

An explicit analytic margin supplies every comparison of the literal
exponent-based polynomial. For a fixed nonvanishing box, compactness
supplies such a margin at some denominator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalRightGridCompleteness

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open DirichletCharacter Polynomial
open StandardGaussianFiniteFolds (eval_numeral)
open PrincipalRightBoxGrid (denominator first vertex mesh_pos vertex_in_box)
open PrincipalRightGridFormula (denominatorT samplingPrecisionT read_denominatorT read_samplingPrecisionT)
open PrincipalRightRationalGrid (samplingPrecision sampling_payment)
open PrincipalRightGridCompleteness (vertex_margin_of_approx exists_certificate_iff_zero_free)
open NonprincipalExponentRightBox (GridCertified vertexGuard_iff LFunction_box_margin)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorTable (computedApproximant computedApproximant_error)
open NonprincipalExponentGridFormula (gridFormula holds_gridFormula_iff)
open ComplexQuarticBoxCover (InBox)

variable {n : ℕ}

/-- A margin of twice the target precision suffices for every rational test. -/
theorem gridCertified_of_margin (C q h J L H D : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hmargin : ∀ z, InBox (termValue L e) (termValue H e) z →
      2/(termValue D e : ℝ) ≤ ‖χ.LFunction z‖) : GridCertified C q h J L H D e := by
  let Q := termValue q e
  let L' := termValue L e
  let H' := termValue H e
  let D' := termValue D e
  let S := denominator Q L' H' D'
  let k := samplingPrecisionT D
  let P := computedApproximant C q h J k e
  have hQ : 0 < Q := NeZero.pos Q
  have hS : 0 < S := mesh_pos Q L' H' D' hQ hL hD
  change ∀ i : Fin (4*S+1), ∀ j : Fin (2*H'*S+1), first Q L' H' D' ≤ i.val → _
  intro i j hi
  have hw := vertex_in_box Q L' H' D' hQ hL hD hi (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  let w := vertex S H' i.val j.val
  have he : ‖P.eval w-χ.LFunction w‖ ≤ 1/(4*(D' : ℝ)) := by
    refine (computedApproximant_error C q h J k e χ hχ hh hrows (hw.mem_inner_disk hHJ)).trans ?_
    rw [show termValue k e = samplingPrecision D' from read_samplingPrecisionT D e]
    exact sampling_payment D' hD
  have hpay := vertex_margin_of_approx (hmargin w hw) he
  have hS' : 0 < termValue (denominatorT q L H D) e := by rw [read_denominatorT]; exact hS
  apply (vertexGuard_iff C q h J k D (denominatorT q L H D) H (num i.val) (num j.val) e hD hS').2
  simpa only [P,w,S,Q,L',H',D',eval_numeral,read_denominatorT] using hpay

/-- On a fixed closed box a passing rational certificate exists exactly
when this character's analytic function has no zero on that box. -/
theorem exists_gridFormula_iff_zero_free (C q h J L H : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hHJ : termValue H e ≤ termValue J e+8) :
    (∃ D : ℕ, 0 < D ∧ naturalTerms.Holds (gridFormula C q h J L H (num D)) e) ↔
      ∀ z, InBox (termValue L e) (termValue H e) z → χ.LFunction z ≠ 0 := by
  have hQ := NeZero.pos (termValue q e)
  refine exists_certificate_iff_zero_free
    (fun D => naturalTerms.Holds (gridFormula C q h J L H (num D)) e)
    (differentiable_LFunction hχ).continuous ?_ ?_
  · intro D hD hc z hz
    have hD' : 0 < termValue (num D : PTm n) e := by rwa [eval_numeral]
    have hg := (holds_gridFormula_iff C q h J L H (num D) e hQ hL hD').1 hc
    simpa only [eval_numeral] using
      LFunction_box_margin C q h J L H (num D) e χ hχ hh hrows hL hD' hHJ hg hz
  · intro D hD hm
    have hD' : 0 < termValue (num D : PTm n) e := by rwa [eval_numeral]
    apply (holds_gridFormula_iff C q h J L H (num D) e hQ hL hD').2
    refine gridCertified_of_margin C q h J L H (num D) e χ hχ hh hrows hL hD' hHJ ?_
    simpa only [eval_numeral] using hm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalRightGridCompleteness
