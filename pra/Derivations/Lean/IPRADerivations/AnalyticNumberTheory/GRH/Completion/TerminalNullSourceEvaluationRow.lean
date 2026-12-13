import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationGrid

/-! Exchange the sum over retained words with the sum over interpolation points. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFubini (row column rowBody rowSumBody columnBody columnSumBody row_entry
  column_entry row_sum_at column_sum_at columnFirst rowFirst fubini)
open GaussianRationalFiniteSum (sum sum_multiply multiply_body_at)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open MinorLift (weight subst_weight points subst_points square fullData subst_fullData)
open MinorSite (wordValue subst_wordValue sumTerm subst_sumTerm)
open MinorSource (words subst_words)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exchange (x y z : PTm n) : Γ ⊢[PRAAx] qmul x (qmul y z) ≐ qmul y (qmul x z) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

theorem row_value (X D Q d F m v : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row grid v (pw m Q) (parameters X D Q d F m) ≐
      qmul (MinorSite.wordWeight X D Q (retainedBase D Q) v)
        (columnFirst square (pw F Q) (pw m Q) (fullData d D (retainedBase D Q) v m Q)) := by
  refine Prf.eqTrans ?_ (sum_multiply (columnSumBody square) _ (pw m Q)
    (pairT (pw F Q) (fullData d D (retainedBase D Q) v m Q)))
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody grid) _ _ _ _ ?_
  ipra_enter [_hu] using [subst_parameters,subst_fullData,subst_pairT,MinorSite.subst_wordWeight,
    subst_retainedBase]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry grid _ _ _).eqTrans ((grid_at _ _ _ _ _ _ _ _).eqTrans ?_)
  refine (exchange _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (multiply_body_at (columnSumBody square) _ _ _).eqSymm
  exact qmul_congr (.eqRefl _) (MinorLift.column_at _ _ _ _ _ _ _ _).eqSymm

def contraction (X D Q d F m : PTm n) :=
  columnFirst grid (words D Q) (pw m Q) (parameters X D Q d F m)

theorem summand (X D Q d F m u : PTm n) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    Γ ⊢[PRAAx] inst2 (columnSumBody grid) u (pairT (words D Q) (parameters X D Q d F m)) ≐
      qmul (MinorLift.weight d F Q u) (MinorSite.product X D (points m Q u) Q) :=
  (column_sum_at _ _ _ _).eqTrans (column_value _ _ _ _ _ _ _ ok)

#print axioms exchange
#print axioms row_value
#print axioms summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
