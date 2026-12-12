import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeRetained

/-! Use the unused part of the b^12 moment gain for the test
matrix. A fixed allowance of four already works from b = 2. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_congr
  positive_natural subst_positive)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadMatrixTrace (same subst_same read chain pre post flip tr subst_tr trace_eq)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadClassPairing (combination subst_combination character character_at coeff symmetrize)
open SpreadGramError (inner subst_inner)
open SpreadLevelScale (coefficient share)
open SpreadClassMass (price)
open SpreadGramError (natural_order)
open SpreadPairingPositive (energy_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem probe_room (b L : PTm n) (hl : Γ ⊢[PRAAx] le (num 4*L) (pw b (num 4))) :
    Γ ⊢[PRAAx] le (L*coefficient b*coefficient b) (pw b (num 12)) := by
  have e : Γ ⊢[PRAAx] L*coefficient b*coefficient b ≐ num 4*L*pw b (num 8) := by
    unfold coefficient
    ipra_rw [pw_succ b (num 7),pw_succ b (num 6),pw_succ b (num 5),pw_succ b (num 4),
      pw_succ b (num 3),pw_succ b (num 2),pw_succ b (num 1),pw_succ b (num 0),pw_zero b]
    ipra_ring
  have t : Γ ⊢[PRAAx] num 12 ≐ num 4+num 8 := by ipra_ring
  exact le_congr e.eqSymm ((congrAp2 powF t (.eqRefl b)).eqTrans
    (pw_add _ _ _)).eqSymm (mul_le_mul_right _ hl)

theorem probe_four (b : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] le (num 4*num 4) (pw b (num 4)) := by
  have h := pw_le_pw (num 4) hb
  ipra_rw [pw_numeral 2 4] at h
  ipra_le sl h

theorem probe_budget (F N l A b L : PTm n)
    (hl : Γ ⊢[PRAAx] le (num 4*L) (pw b (num 4)))
    (h : Γ ⊢[PRAAx] price A (pw b (num 12)) (massSq F N l)) :
    Γ ⊢[PRAAx] price A (L*coefficient b*coefficient b) (massSq F N l) := by
  have a := natural_order _ _ (probe_room b L hl)
  have e := positive_multiply _ _ a (energy_positive (Γ := Γ) F N l)
  refine positive_congr ?_ (positive_add _ _ h e)
  ipra_gauss_eq

#print axioms probe_room
#print axioms probe_four
#print axioms probe_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
