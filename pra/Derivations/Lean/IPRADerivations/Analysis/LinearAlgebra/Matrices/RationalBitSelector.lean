import IPRADerivations.Foundations.BitEnumeration
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalElementaryMatrices

/-! # The rational selector matrix of a binary sequence

A row has a single one at the position given by `nthBitPos`.
Right multiplication embeds columns into the selected positions.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBitSelector

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.BitEnumeration
  (bitSum subst_bitSum bitSum_congr nthBitPos subst_nthBitPos nthBitPos_spec)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell table subst_table table_lookup)
open RationalArgmin (rationalEq)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalMatrixAlgebra
  (condVal condVal_one condVal_zero isEq isEq_of_eq isEq_of_ne integral_choice integral_congr
   integral_one integral_zero integralRect integralRectRow matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def bitSelectorBody (B : PTm 2) : PTm 3 :=
  condVal (isEq (var 1) (nthBitPos B (fstT (var 2)) (sndT (var 2)) (var 0))) scalarOne scalarZero

/-- For a binary input, row `a` is the coordinate row of the `a`-th set bit in the first `N` positions. -/
def bitSelector (B : PTm 2) (param N : PTm n) : PTm n :=
  table (bitSelectorBody B) (bitSum B param N) N (pairT param N)

@[simp] theorem subst_bitSelector {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param N : PTm n) :
    Syn.subst σ (bitSelector B param N) = bitSelector B (Syn.subst σ param) (Syn.subst σ N) := by
  simp only [bitSelector, subst_table, subst_bitSum, subst_pairT]

theorem bitSelector_at (B : PTm 2) (param N a j : PTm n)
    (ha : Γ ⊢[PRAAx] lt a (bitSum B param N)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (bitSelector B param N) a j ≐
      condVal (isEq j (nthBitPos B param N a)) scalarOne scalarZero := by
  refine (table_lookup (bitSelectorBody B) _ _ (pairT param N) _ _ ha hj).eqTrans ?_
  ipra_eval [bitSelectorBody, subst_nthBitPos]

theorem integralRect_bitSelector (B : PTm 2) (p param N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (bitSelector B param N) (bitSum B param N) N := by
  unfold integralRect integralRectRow
  ipra_enter [ha, hj] with [hp] using [subst_cell, subst_integral, subst_bitSelector, subst_bitSum, subst_prime]
  exact integral_congr (.eqRefl _) (bitSelector_at B _ _ _ _ ha hj).eqSymm
    (integral_choice (integral_one _ hp) (integral_zero _ hp))

/-- After right multiplication by the selector, reading the column at the
selected position recovers column `a` of the original matrix.
Counting earlier set bits recovers the index, so distinct indices select distinct positions. -/
theorem matMul_bitSelector_at (B : PTm 2) (param A M N i a : PTm n)
    (hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 B (var 0) (Syn.shift param) ≐ zero) ⋎ (inst2 B (var 0) (Syn.shift param) ≐ one)))
    (hi : Γ ⊢[PRAAx] lt i M) (ha : Γ ⊢[PRAAx] lt a (bitSum B param N)) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul A (bitSelector B param N) M (bitSum B param N) N) i (nthBitPos B param N a))
      (cell A i a) := by
  have spec := nthBitPos_spec B param N a hbits ha
  refine RationalElementaryMatrices.matMul_copy_col hi spec.andE₁ ha ?_ ?_
  · exact (bitSelector_at B _ _ _ _ ha spec.andE₁).eqTrans (condVal_one (isEq_of_eq (.eqRefl _)))
  ipra_enter [hb, hne] with [sa := spec, hbits] using
    [subst_cell, subst_bitSelector, subst_bitSum, subst_nthBitPos, subst_inst2, Syn.subst_subst, Syn.up_succ]
  have sb := nthBitPos_spec B _ _ _
    (by simpa only [Syn.shift, Syn.subst_subst, Syn.subst_var, one] using hbits) hb
  refine (bitSelector_at B _ _ _ _ hb sa.andE₁).eqTrans (condVal_zero (isEq_of_ne ?_))
  refine .impI (hne.wk.impE ?_)
  exact sb.andE₂.andE₁.wk.eqSymm.eqTrans
    ((bitSum_congr B (.eqRefl _) Prf.hyp0.eqSymm).eqTrans sa.andE₂.andE₁.wk)

#print axioms bitSelector_at
#print axioms integralRect_bitSelector
#print axioms matMul_bitSelector_at

end LeanProofs.IPRA.Analysis.RationalBitSelector
