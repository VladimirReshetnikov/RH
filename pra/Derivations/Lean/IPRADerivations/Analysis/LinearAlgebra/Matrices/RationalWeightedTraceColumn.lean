import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCharacters
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectorRow
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Pairing weighted matrices with a fixed trace functional

Store the traces of the individual products in a column. Applying a
coefficient matrix to this column evaluates all its rows of weights. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalDivision (rationalEq_of_eq multiply_rationalEq_congr)
open RationalGaussianRealPart (rational_sum_zero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalProjectedEnergy (isRow subst_isRow row_at)
open RationalRowSpanGaussianEmbedding (combinationAt subst_combinationAt)
open private empty_trace trace_step from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCharacters

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def traceColumnBody (U : PTm 2) : PTm 3 :=
  let m := fstT (sndT (var 2))
  matTrace (matMul (inst2 U (var 0) (sndT (sndT (var 2)))) (fstT (var 2)) m m m) m

def traceColumn (U : PTm 2) (N E m y : PTm n) : PTm n :=
  table (traceColumnBody U) N one (pairT E (pairT m y))

ipra_subst traceColumn [subst_table]

theorem traceColumn_at (U : PTm 2) (E m y : PTm n) {N j : PTm n}
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (traceColumn U N E m y) j zero ≐ matTrace (matMul (inst2 U j y) E m m m) m := by
  ipra_table hj (le_refl one) [traceColumnBody,subst_matTrace,subst_matMul,subst_inst2]

private theorem trace_prefix (c U : PTm 2) (w y E m : PTm n) {A N i k : PTm n}
    (h : Γ ⊢[PRAAx] isRow c A N i w) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] matTrace (matMul (weighted c U k w y m) E m m m) m ≐
      combinationAt (traceColumn U N E m y) k (entry A i) zero := by
  ipra_induct_upto k using [subst_matTrace,subst_matMul,subst_weighted,subst_combinationAt,
    subst_traceColumn,subst_entry]
  · exact (empty_trace c U E w y m).eqTrans (rational_sum_zero _ _).eqSymm
  · ipra_step [ih,hj] with [h,hk] using [subst_matTrace,subst_matMul,subst_weighted,
      subst_combinationAt,subst_traceColumn,subst_entry,subst_isRow]
    have hjN := lt_of_lt_of_le hj hk
    refine (trace_step c U _ _ _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (RationalFiniteSum.sum_succ _ _ _).eqSymm
    refine RationalAlgebra.add_congr ih (Prf.eqTrans ?_ (matMul_term _ _ _ _ _).eqSymm)
    exact multiply_rationalEq_congr (row_at h hjN)
      (rationalEq_of_eq (traceColumn_at U _ _ _ hjN).eqSymm)

theorem weighted_trace_column (c U : PTm 2) (w y E m : PTm n) {A N r i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (h : Γ ⊢[PRAAx] isRow c A N i w) :
    Γ ⊢[PRAAx] matTrace (matMul (weighted c U N w y m) E m m m) m ≐
      cell (matMul A (traceColumn U N E m y) r N one) i zero :=
  (trace_prefix c U w y E m h (le_refl N)).eqTrans
    (matMul_cell A _ r N one i zero hi (le_refl one)).eqSymm

#print axioms traceColumn_at
#print axioms weighted_trace_column

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
