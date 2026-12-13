import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisSurvival

/-! Concatenating column lists multiplies their values at a shared Kronecker point. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length append subst_append
  append_left append_right append_length empty subst_empty empty_length)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_zero product_succ)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingPolynomialProduct (scalarBody scalar_column_at fillingValue subst_fillingValue
  fillingPolynomial subst_fillingPolynomial filling_polynomial_value)
open GaussianRationalHorner (evaluate subst_evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_column (F G b z j k : PTm n) (e : Γ ⊢[PRAAx] entry F j ≐ entry G k) :
    Γ ⊢[PRAAx] inst2 scalarBody j (pairT F (pairT b z)) ≐
      inst2 scalarBody k (pairT G (pairT b z)) := by
  refine (scalar_column_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (scalar_column_at _ _ _ _).eqSymm)
  ipra_rw [e] using [GaussianScalarDeterminant.subst_scalarDet,
    TerminalFillingPolynomialMinor.subst_scalarTable]

theorem append_value (F G b z : PTm n) :
    Γ ⊢[PRAAx] fillingValue (append F G) b (length F + length G) z ≐
      qmul (fillingValue F b (length F) z) (fillingValue G b (length G) z) := by
  refine (GaussianRationalFiniteProduct.product_split scalarBody _ _ _).eqTrans (qmul_congr ?_ ?_)
  · refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj] using [subst_pairT,subst_length,subst_append]
    exact same_column _ _ _ _ _ _ (append_left hj)
  · refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj] using [subst_pairT,subst_length,subst_append]
    exact (GaussianRationalFiniteProduct.offset_at _ _ _ _).eqTrans
      (same_column _ _ _ _ _ _ (append_right hj))

#print axioms same_column
#print axioms append_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
