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
open TwistThetaDetectorFubini (markedEntries weightedEntries marked_score_at)
open TwistThetaMarkedFirstMoment (firstMoment first_moment_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The chart stores the panel count and time-family data read by the
unmasked candidate score. -/
def scoreRows (f : PTm 3) (weight : PTm 2) (chart : PTm 1) : PTm 2 :=
  inst2 (rowSumBody (weightedEntries f weight)) (var 0) (inst1 chart (var 1))

theorem score_at (f : PTm 3) (weight : PTm 2) (chart : PTm 1) (i y P d : PTm n)
    (read : Γ ⊢[PRAAx] inst1 chart y ≐ pairT P d) :
    Γ ⊢[PRAAx] inst2 (scoreRows f weight chart) i y ≐ row (weightedEntries f weight) i P d := by
  change Γ ⊢[PRAAx] Syn.subst ![i,y] (scoreRows f weight chart) ≐ _
  simp only [scoreRows, subst_inst2, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (congrInst2 _ (.eqRefl _) read).eqTrans (row_sum_at _ i P d)

/-- The candidate-first exchange sum is exactly the marked first moment
of the scores that the rational detector can test. -/
theorem marked_score_total_eq (detector weight : PTm 2) (f : PTm 3) (chart : PTm 1)
    (X P y d : PTm n) (read : Γ ⊢[PRAAx] inst1 chart y ≐ pairT P d) :
    Γ ⊢[PRAAx] rowFirst (markedEntries detector (weightedEntries f weight)) X P (pairT y d) ≐
      firstMoment detector (scoreRows f weight chart) X y y := by
  apply first_moment_congr
  ipra_enter [_hi] with [read] using [subst_inst1, subst_pairT]
  let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let Y := Syn.shift y
  let P' := Syn.shift P
  let D := Syn.shift d
  have total := (row_sum_at (Γ := Δ) (markedEntries detector (weightedEntries f weight)) i P' (pairT Y D)).eqTrans
    (marked_score_at detector weight f i P' Y D)
  have score := score_at (Γ := Δ) f weight chart i Y P' D read
  exact total.eqTrans (multiply_congr (.eqRefl (natCode (inst2 (markedBody detector) (succ i) Y))) score.eqSymm)

#print axioms marked_score_total_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorScoreReadback
