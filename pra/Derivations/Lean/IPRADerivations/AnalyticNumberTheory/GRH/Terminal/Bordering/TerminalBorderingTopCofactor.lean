import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLaplace

/-!
# The top cofactor as an object-level determinant specialization

When positions below the final one in the restored row are zero,
the literal Laplace expansion leaves the last cofactor with positive
sign. Its entries are exactly the original prefix block.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingTopCofactor

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot_before)
open GaussianRationalHorner (qzero qmul canonical qmul_canonical subst_qzero)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right qadd_zero_right qadd_commutative)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantLastRowProduct (minorTable minor_lookup cell_congr)
open GaussianScalarDeterminantLaplace (expansion summand expansionBody expansion_body_at rowWeight
  unitSign sign_bit_even last_row_expansion)
open GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open GaussianRationalFiniteSum (sum_succ)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 160000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- All entries before the last entry of the final row have been set to zero. -/
def earlier_row_zero (A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift A) (Syn.shift m) (var 0) ≐ qzero)

ipra_subst earlier_row_zero [Syn.subst_shift, Syn.shift_subst, subst_cell, subst_qzero]

private theorem earlier_entry_at (A m j : PTm n) (h : Γ ⊢[PRAAx] earlier_row_zero A m)
    (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] cell A m j ≐ qzero := by
  ipra_elim h at j with [hj] using [earlier_row_zero, subst_cell, subst_qzero]

private theorem last_unit_sign (m : PTm n) : Γ ⊢[PRAAx] unitSign (m + m) ≐ qone :=
  sign_bit_even _ ((congrAp1 parF (by ipra_ring)).eqTrans (par_double m))

/-- This cofactor is the literal unchanged prefix block. -/
theorem last_cofactor_at (A m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (minorTable A m m) i j ≐ cell A i j :=
  (minor_lookup A m m i j hi hj).eqTrans (cell_congr (.eqRefl _) (.eqRefl _) (slot_before m j hj))

/-- Isolate the final-position cofactor using the actual scalar
determinant and its arithmetized Laplace expansion. -/
theorem last_position_cofactor_specialization (A m : PTm n)
    (earlier : Γ ⊢[PRAAx] earlier_row_zero A m)
    (last : Γ ⊢[PRAAx] canonical (cell A m m)) :
    Γ ⊢[PRAAx] scalarDet A (succ m) ≐ qmul (cell A m m) (scalarDet (minorTable A m m) m) := by
  let K := qmul (cell A m m) (scalarDet (minorTable A m m) m)
  have old : Γ ⊢[PRAAx] zeroTerms expansionBody m (pairT A m) := by
    unfold zeroTerms
    ipra_enter [hi] with [earlier] using [subst_earlier_row_zero, subst_pairT]
    exact (expansion_body_at _ _ (var 0)).eqTrans
      ((qmul_congr ((qmul_congr (.eqRefl _) (earlier_entry_at _ _ (var 0) earlier hi)).eqTrans (qmul_zero_right _)) (.eqRefl _)).eqTrans (qmul_zero_left _))
  refine (last_row_expansion A m).eqTrans ?_
  unfold expansion
  exact (GaussianRationalFiniteSum.sum_succ expansionBody m (pairT A m)).eqTrans
    ((qadd_congr (sum_zero_of_terms _ _ _ old)
      ((expansion_body_at A m m).eqTrans (qmul_congr ((qmul_congr (last_unit_sign m) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right _ last))) (.eqRefl _)))).eqTrans
      ((qadd_commutative qzero K).eqTrans (qadd_zero_right K (qmul_canonical _ _))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingTopCofactor
