import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorColumns
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Core.InductTactics

/-! # Trace pairings for a list of operators

A block of m summands in the flattened dot product gives one diagonal
entry of F(k,x) X. Sum those entries and rotate the factors. The two
sums agree as codes, including for an empty square matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalOperatorColumns

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalAlgebra (add_congr multiply_congr multiply_commutative)
open RationalArgmin (rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace diagSumBody inst2_diagSumBody
  matTrace_mul_cyclic)
open RationalRowSpanGaussianEmbedding (columnBody combinationAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m N i k : PTm n}

/-- Group consecutive summands into blocks giving the diagonal of A. -/
theorem trace_of_blocks (f : PTm 2) (x A m b : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      sum (offB f) (Syn.shift b) (pairT (var 0 * Syn.shift b) (Syn.shift x)) ≐
        cell (Syn.shift A) (var 0) (var 0))) :
    Γ ⊢[PRAAx] sum f (m*b) x ≐ matTrace A m := by
  ipra_induct_upto m using [subst_sum,subst_matTrace]
  · exact (RationalSumSegments.sum_congr f (zero_mul _) (.eqRefl _)).eqTrans
      ((RationalFiniteSum.sum_zero f _).eqTrans (RationalFiniteSum.sum_zero diagSumBody _).eqSymm)
  · ipra_step [ih,hi] using [subst_sum,subst_matTrace]
    refine (RationalSumSegments.sum_congr f (succ_mul _ _) (.eqRefl _)).eqTrans
      ((RationalSumSegments.split f _ _ _).eqTrans
        (Prf.eqTrans ?_ (RationalFiniteSum.sum_succ diagSumBody _ _).eqSymm))
    rw [RationalFiniteSum.term,inst2_diagSumBody]
    exact add_congr ih (rows.allOpen.wk.wk.impE hi)

private theorem block_at (F : PTm 2) (X x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] sum (offB columnBody) m
        (pairT (i*m) (columnData (pack F m N x) (entry (traceRow X m) zero) k)) ≐
      cell (matMul (inst2 F k x) X m m m) i i := by
  refine Prf.eqSymm (matMul_cell_eq_sum (offB columnBody) _ hi hi ?_)
  ipra_enter [hj] with [hi,hk] using [subst_columnData,subst_pairT,subst_pack,subst_entry,
    subst_traceRow,subst_cell,subst_multiply,subst_inst2]
  exact (offset_at _ _ _ _).eqTrans ((matMul_term _ _ _ _ _).eqTrans
    ((multiply_congr (traceRow_at _ hi hj) (pack_at F _ hi hj hk)).eqTrans
      (multiply_commutative _ _)))

theorem trace_exact (F : PTm 2) (X m x : PTm n) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell (matMul (traceRow X m) (pack F m N x) one (m*m) N) zero k ≐
      matTrace (matMul X (inst2 F k x) m m m) m := by
  refine (matMul_cell _ _ _ _ _ _ _ (le_refl one) hk).eqTrans
    (Prf.eqTrans ?_ (matTrace_mul_cyclic (inst2 F k x) X m m))
  unfold combinationAt
  refine trace_of_blocks columnBody _ _ _ _ ?_
  ipra_enter [hi] with [hk] using [subst_columnData,subst_pairT,subst_pack,subst_entry,
    subst_traceRow,subst_cell,subst_matMul,subst_inst2,subst_sum]
  exact block_at F _ _ hi hk

theorem trace_at (F : PTm 2) (X m x : PTm n) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (traceRow X m) (pack F m N x) one (m*m) N) zero k)
      (matTrace (matMul X (inst2 F k x) m m m) m) :=
  rationalEq_of_eq (trace_exact F X m x hk)

#print axioms trace_of_blocks
#print axioms trace_exact
#print axioms trace_at

end LeanProofs.IPRA.Analysis.RationalOperatorColumns
