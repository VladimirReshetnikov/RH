import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselBudget

/-! The normalized error across two equal steps is the
midpoint of the two normalized errors. Compare squared norms
by expanding the square of the distance to this midpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd canonical)
open GaussianRationalMetric (bounded distanceBounded qsub subst_qsub subst_bounded)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add subst_positive)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalFiniteSum (sum sum_canonical)
open SpreadGramError (centered quotient centered_at sub_congr subst_centered subst_quotient)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadPairingFlat (slot data body expand body_at subst_slot subst_data)
open SpreadClassMass (price add_prices pay subst_price)
open SpreadProjectionPairing (gap sum_gap subst_gap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr point_sub point_add)
open SpreadGramError (unitFraction)
open GaussianRationalHorner (qmul_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mean_value (t x y z : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] qadd (quotient t x y) (quotient t y z) ≐
      qadd (quotient (t+t) x z) (quotient (t+t) x z) := by
  have ht2 := le_trans ht (le_add_right _ t)
  unfold quotient unitFraction
  ipra_gauss_eq with [ht,ht2]

private theorem expand_square (a c : PTm n) :
    let b := qsub (qadd c c) a
    let u := square (qsub a c)
    Γ ⊢[PRAAx] qadd u u ≐ gap (square a) (square c) (square c) (square b) := by
  intro b u
  have f := qmul_congr (point_sub (Γ := Γ) a c) (.eqRefl (qsub a c))
  have h := (point_sub (Γ := Γ) (qadd c c) a).eqTrans (sub_congr (point_add c c) (.eqRefl _))
  have g := qmul_congr h (.eqRefl b)
  refine (qadd_congr f f).eqTrans (Prf.eqTrans ?_
    (sub_congr (qadd_congr (.eqRefl _) g.eqSymm) (.eqRefl _)))
  unfold b square
  ipra_gauss_eq

theorem midpoint (a b c : PTm n) (hb : Γ ⊢[PRAAx] canonical b)
    (e : Γ ⊢[PRAAx] qadd a b ≐ qadd c c) :
    Γ ⊢[PRAAx] positive (gap (square a) (square c) (square c) (square b)) := by
  have id := (sub_congr e.eqSymm (.eqRefl a)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel a b hb)
  have h := square_positive (Γ := Γ) (qsub a c)
  have p := positive_congr (expand_square a c) (positive_add _ _ h h)
  have copy := qmul_congr (point_congr id) id
  exact positive_congr (sub_congr (qadd_congr (.eqRefl _) copy) (.eqRefl _)) p

theorem midpoint_quotient (t x y z : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    let c := square (quotient (t+t) x z)
    Γ ⊢[PRAAx] positive (gap (square (quotient t x y)) c c (square (quotient t y z))) :=
  midpoint _ _ _ (qmul_canonical _ _) (mean_value _ _ _ _ ht)

#print axioms mean_value
#print axioms midpoint
#print axioms midpoint_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
