import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndividualRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNormalizedTotals

/-! # Row normalization for a matrix of finite counts

A row of E sums H count rows, each of which sends G to the
corresponding row of W divided by H. The number of count rows
and their individual masses may all depend on the source.
Consequently W = E G. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (reciprocal subst_reciprocal rationalEq_of_eq rationalEq_trans)
open RationalInnerInverse (nextRow_entry)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_reciprocal)
open RationalMatrixValuation (nextRow_mul)
open RationalNaturalScaling (nat_nonzero)
open RationalRowSampling (ones subst_ones)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f d h y : PTm 2}
  {E G W U i H M r K x : PTm n}

theorem count_row_total
    (row : Γ ⊢[PRAAx] matEq (nextRow E i r) (matMul (ones H) (naturalRows f d H r x) one H r) one r)
    (values : Γ ⊢[PRAAx] normalizedOnRows f d G U H r K x) :
    Γ ⊢[PRAAx] matEq (matMul (nextRow E i r) G one r K) (scaleMat (natCode H) U one K) one K :=
  matEq_trans (matMul_congr_left G one r K row) (naturalRows_normalized_total values)

def normalizedCountRow (f d : PTm 2) (E G W i H r K x : PTm n) :=
  le one H ⋏
  matEq (nextRow E i r) (matMul (ones H) (naturalRows f d H r x) one H r) one r ⋏
  normalizedOnRows f d G (scaleMat (reciprocal (natCode H)) (nextRow W i K) one K) H r K x

ipra_subst normalizedCountRow [subst_matEq,subst_nextRow,subst_matMul,subst_ones,subst_naturalRows,
  subst_normalizedOnRows,subst_scaleMat,subst_reciprocal,subst_natCode]

theorem normalizedCountRow.value (hi : Γ ⊢[PRAAx] lt i M)
    (c : Γ ⊢[PRAAx] normalizedCountRow f d E G W i H r K x) :
    Γ ⊢[PRAAx] matEq (nextRow W i K) (nextRow (matMul E G M r K) i K) one K := by
  have t := count_row_total c.andE₂.andE₁ c.andE₂.andE₂
  have e := scaleMat_reciprocal (nat_nonzero H c.andE₁)
    (matEq_refl (Γ := Γ) (scaleMat (reciprocal (natCode H)) (nextRow W i K) one K) one K)
  exact matEq_trans (matEq_symm (matEq_trans t e)) (nextRow_mul _ _ _ _ hi)

def normalizedCounts (f d h y : PTm 2) (E G W M r K x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    normalizedCountRow f d (Syn.shift E) (Syn.shift G) (Syn.shift W) (var 0)
      (inst2 h (var 0) (Syn.shift x)) (Syn.shift r) (Syn.shift K) (inst2 y (var 0) (Syn.shift x)))

ipra_subst normalizedCounts [Syn.subst_shift,Syn.shift_subst,subst_normalizedCountRow,subst_inst2]

theorem normalizedCounts.row (c : Γ ⊢[PRAAx] normalizedCounts f d h y E G W M r K x)
    (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] normalizedCountRow f d E G W i (inst2 h i x) r K (inst2 y i x) := by
  ipra_elim c at i with [hi] using [normalizedCounts,subst_normalizedCountRow,subst_inst2]

theorem normalizedCounts.product (c : Γ ⊢[PRAAx] normalizedCounts f d h y E G W M r K x) :
    Γ ⊢[PRAAx] matEq W (matMul E G M r K) M K := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [c] using [subst_normalizedCounts,subst_cell,subst_rationalEq,subst_matMul]
  have row := normalizedCountRow.value hi (normalizedCounts.row c hi)
  exact rationalEq_trans (rationalEq_of_eq (nextRow_entry _ _ hj).eqSymm)
    (rationalEq_trans (matEq_at row (zero_lt_succ zero) hj) (rationalEq_of_eq (nextRow_entry _ _ hj)))

#print axioms count_row_total
#print axioms normalizedCountRow.value
#print axioms normalizedCounts.row
#print axioms normalizedCounts.product

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
