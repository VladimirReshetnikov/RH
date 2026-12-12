import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselWeights

/-! The raw error is the difference of the amplitude
coefficient and the unnormalized Bessel translate. Evaluate its
finite sum using the same weights on the two families. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr point_mul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (combination subst_combination entries combination_at coeff coeff_at)
open SpreadGramError (mixed_at real_natural centered subst_centered centered_at quotient unitFraction sub_congr)
open SpreadMatrixTrace (same subst_same read)
open SpreadLevelScale (coefficient)
open SpreadRamifiedBudget (accuracy)
open SpreadOrthogonalProjector (gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errors (A U T : PTm 2) (G d a z y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    let L := Syn.shift d
    let B := dilate (inst2 U (var 0) (Syn.shift z)) L L
    same (inst2 T (var 0) (Syn.shift y))
      (centered (inst2 A (var 0) (Syn.shift a)) B L one) L L)

ipra_subst errors [Syn.subst_shift,Syn.shift_subst]

private theorem distribute (w d x y : PTm n) :
    Γ ⊢[PRAAx] qmul w (quotient one x (qmul (naturalPoint d) y)) ≐
      qsub (qmul w x) (qmul (naturalPoint d) (qmul w y)) := by
  have h : Γ ⊢[PRAAx] le one one := le_refl _
  unfold quotient unitFraction
  ipra_gauss_eq with [h]

theorem weighted_error (A U T : PTm 2) (G P d a z y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (h : Γ ⊢[PRAAx] errors A U T G d a z y) :
    Γ ⊢[PRAAx] cell (combination firstRow T G d P y) i j ≐
      qsub (cell (combination firstRow A G d P a) i j)
        (qmul (naturalPoint d) (cell (combination firstRow U G d P z) i j)) := by
  refine (combination_at _ _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (sub_congr (combination_at _ _ _ _ _ _ _ _ hi hj).eqSymm
      (qmul_congr (.eqRefl _) (combination_at _ _ _ _ _ _ _ _ hi hj).eqSymm)))
  unfold SpreadGramError.inner
  ipra_qsum_congr [hg] with [hi,hj] using [subst_naturalPoint]
  have raw := read (h.allOpen.wk.impE hg) hi hj
  have e := raw.eqTrans (centered_at _ _ _ _ _ _ hi hj)
  have f := dilate_at (inst2 U (var 0) (Syn.shift z)) _ (Syn.shift d) _ _ hi hj
  refine (combo_at _ _ _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans ?_)
  ipra_rw [f] using [subst_qmul,SpreadGramError.subst_quotient]
  exact (distribute _ _ _ _).eqTrans (sub_congr (combo_at _ _ _ _ _ _ _).eqSymm
    (qmul_congr (.eqRefl _) (combo_at _ _ _ _ _ _ _).eqSymm))

#print axioms weighted_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
