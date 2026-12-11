import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorFubini

/-! The detector's per-candidate score is the unmasked time fold. Applying
the original mask to these rows reads the exchanged rational total. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorScoreReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalFiniteFubini (row rowFirst rowSumBody row_sum_at)
open TwistChoiceSelection (markedBody)
open TwistThetaDetectorFubini (markedEntries weightedEntries marked_row_at)
open TwistThetaMarkedFirstMoment (firstMoment first_moment_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The chart returns the number of columns and the score-matrix data. -/
def matrixScoreRows (values : PTm 3) (chart : PTm 1) : PTm 2 :=
  inst2 (rowSumBody values) (var 0) (inst1 chart (var 1))

theorem matrix_score_at (values : PTm 3) (chart : PTm 1) (i y L d : PTm n)
    (read : Γ ⊢[PRAAx] inst1 chart y ≐ pairT L d) :
    Γ ⊢[PRAAx] inst2 (matrixScoreRows values chart) i y ≐ row values i L d := by
  change Γ ⊢[PRAAx] Syn.subst ![i,y] (matrixScoreRows values chart) ≐ _
  simp only [matrixScoreRows, subst_inst2, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (congrInst2 _ (.eqRefl _) read).eqTrans (row_sum_at _ i L d)

/-- Read the candidate-first marked matrix as the first moment of the
same per-candidate score that the detector evaluates. -/
theorem matrix_marked_total_eq (detector : PTm 2) (values : PTm 3) (chart : PTm 1)
    (X L y d : PTm n) (read : Γ ⊢[PRAAx] inst1 chart y ≐ pairT L d) :
    Γ ⊢[PRAAx] rowFirst (markedEntries detector values) X L (pairT y d) ≐
      firstMoment detector (matrixScoreRows values chart) X y y := by
  apply first_moment_congr
  ipra_enter [_hi] with [read] using [subst_inst1, subst_pairT]
  let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let Y := Syn.shift y
  let L' := Syn.shift L
  let D := Syn.shift d
  have total := (row_sum_at (Γ := Δ) (markedEntries detector values) i L' (pairT Y D)).eqTrans
    (marked_row_at detector values i L' Y D)
  have score := matrix_score_at (Γ := Δ) values chart i Y L' D read
  exact total.eqTrans (multiply_congr (.eqRefl (natCode (inst2 (markedBody detector) (succ i) Y))) score.eqSymm)

/-- The chart stores the panel count and time-family data read by the
unmasked candidate score. -/
def scoreRows (f : PTm 3) (weight : PTm 2) (chart : PTm 1) : PTm 2 :=
  matrixScoreRows (weightedEntries f weight) chart

theorem score_at (f : PTm 3) (weight : PTm 2) (chart : PTm 1) (i y P d : PTm n)
    (read : Γ ⊢[PRAAx] inst1 chart y ≐ pairT P d) :
    Γ ⊢[PRAAx] inst2 (scoreRows f weight chart) i y ≐ row (weightedEntries f weight) i P d :=
  matrix_score_at (weightedEntries f weight) chart i y P d read

/-- The candidate-first exchange sum is exactly the marked first moment
of the scores that the rational detector can test. -/
theorem marked_score_total_eq (detector weight : PTm 2) (f : PTm 3) (chart : PTm 1)
    (X P y d : PTm n) (read : Γ ⊢[PRAAx] inst1 chart y ≐ pairT P d) :
    Γ ⊢[PRAAx] rowFirst (markedEntries detector (weightedEntries f weight)) X P (pairT y d) ≐
      firstMoment detector (scoreRows f weight chart) X y y :=
  matrix_marked_total_eq detector (weightedEntries f weight) chart X P y d read

#print axioms matrix_marked_total_eq
#print axioms marked_score_total_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorScoreReadback
