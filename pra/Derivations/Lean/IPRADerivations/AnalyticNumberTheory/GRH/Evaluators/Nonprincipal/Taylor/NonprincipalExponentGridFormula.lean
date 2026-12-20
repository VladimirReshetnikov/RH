import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentRightBox

/-!
# Bounded iPRA formula for the arbitrary nonprincipal mesh

The original finite grid for a supplied exponent table is one bounded
object formula. Its reading is the exact rational certificate consumed
by the selected nonprincipal contour, at the given positive modulus.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentGridFormula

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open PrincipalRightBoxGrid (mesh_pos)
open PrincipalRightGridFormula (denominatorT samplingPrecisionT read_denominatorT allActive first_index second_index holds_allActive)
open NonprincipalExponentRightBox (vertexGuard vertexGuard_iff GridCertified gridAt_values)
open NonprincipalExponentTaylorTable (pack subst_pack computedApproximant)
open scoped Fm

variable {n : ℕ}

/-- The exact bounded formula checking the literal nonprincipal Horner values. -/
def gridFormula (C q h J L H D : PTm n) : Fm PTm n :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  allActive q L H D (vertexGuard (up C) (up q) (up h) (up J) (up (samplingPrecisionT D)) (up D)
    (up (denominatorT q L H D)) (up H) (var 1) (var 0))

/-- The bounded object formula is exactly the finite certificate in the
arbitrary-modulus nonprincipal right-box theorem. -/
theorem holds_gridFormula_iff (C q h J L H D : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e) :
    naturalTerms.Holds (gridFormula C q h J L H D) e ↔ GridCertified C q h J L H D e := by
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let S := denominatorT q L H D
  let k := samplingPrecisionT D
  let B := vertexGuard (up C) (up q) (up h) (up J) (up k) (up D) (up S) (up H) (var 1) (var 0)
  refine (holds_allActive q L H D B e).trans ?_
  refine Iff.trans ?_ (gridAt_values C q h J L H D e hq hL hD).symm
  refine forall₂_congr fun i j => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  let v : Fin (n+2) → ℕ := Fin.cases j (Fin.cases i e)
  have hS : 0 < termValue (up S) v := by
    simp only [v, up, eval_shift, S, read_denominatorT]
    exact mesh_pos _ _ _ _ hq hL hD
  have hpack : up (pack C q h) = pack (up C) (up q) (up h) := by
    simp only [up, Syn.shift, subst_pack]
  have guard := vertexGuard_iff (up C) (up q) (up h) (up J) (up k) (up D) (up S) (up H)
    (var 1) (var 0) v (by simpa only [v, up, eval_shift] using hD) hS
  rw [computedApproximant, ← hpack] at guard
  simpa only [B, S, k, up, v, eval_shift, first_index, second_index, read_denominatorT,
    computedApproximant] using guard

/-- A closed object proof of the formula supplies the finite analytic guard at its valuation. -/
theorem gridCertified_of_proof (C q h J L H D : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e)
    (hc : ([] : List (Fm PTm n)) ⊢[PRAAx] gridFormula C q h J L H D) :
    GridCertified C q h J L H D e :=
  (holds_gridFormula_iff C q h J L H D e hq hL hD).1 (naturalTerms_sound hc e (by simp))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentGridFormula
