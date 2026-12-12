import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTracePullCombination

/-! Evaluate an arbitrary linear observation on a shell.
Its value is the same linear combination of the target codes. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborSquareShell (shell subst_shell component)
open SpreadNeighborTraceForm (pull)

def actual (T : PTm 2) : PTm 2 := trace T (var 0) (var 1)
def expected (V W : PTm 2) : PTm 2 := qmul W V

theorem actual_at (T : PTm 2) (ℓ z : PTm n) : inst2 (actual T) ℓ z = trace T ℓ z := by
  change Syn.subst ![ℓ,z] (actual T) = _
  simp only [actual,subst_trace,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem expected_at (V W : PTm 2) (ℓ z : PTm n) :
    inst2 (expected V W) ℓ z = qmul (inst2 W ℓ z) (inst2 V ℓ z) := by
  simp only [expected,inst2,subst_qmul]

theorem observed_value (T V W : PTm 2) (O X d f z : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero d) (e : Γ ⊢[PRAAx] observes (actual T) W O d f z)
    (h : Γ ⊢[PRAAx] shell T V f d X z) :
    Γ ⊢[PRAAx] cell (pull O X d) zero zero ≐ sum (expected V W) f z := by
  refine (read (pulled _ _ _ X _ _ _ e) hd hd).eqTrans ?_
  unfold combination
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [hl] with [h] using [subst_pos,subst_inputs,subst_shell]
  rw [expected_at]
  refine (pulled_at _ _ _ _ _ _ _ _).eqTrans (qmul_congr (.eqRefl _) ?_)
  rw [actual_at]
  exact component h hl

#print axioms observed_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
