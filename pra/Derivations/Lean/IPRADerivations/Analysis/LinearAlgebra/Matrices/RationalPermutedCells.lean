import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoordinateEmbedding

/-! # Simultaneous reindexing of both matrix coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q : PTm 2} {A B h z i j : PTm n}

def permutedRow (P : PTm 2) (A B h z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    rationalEq (cell (Syn.shift A) (inst2 P (Syn.shift i) (Syn.shift z))
      (inst2 P (var 0) (Syn.shift z))) (cell (Syn.shift B) (Syn.shift i) (var 0)))

def permutedCells (P : PTm 2) (A B h z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    permutedRow P (Syn.shift A) (Syn.shift B) (Syn.shift h) (Syn.shift z) (var 0))

ipra_subst permutedRow [Syn.subst_shift,Syn.shift_subst,subst_rationalEq,subst_cell,subst_inst2]
ipra_subst permutedCells [Syn.subst_shift,Syn.shift_subst,subst_permutedRow]

theorem permuted_at (a : Γ ⊢[PRAAx] permutedCells P A B h z)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell A (inst2 P i z) (inst2 P j z)) (cell B i j) := by
  have row : Γ ⊢[PRAAx] permutedRow P A B h z i := by
    ipra_elim a at i with [hi] using [permutedCells,subst_permutedRow]
  ipra_elim row at j with [hj] using [permutedRow,subst_rationalEq,subst_cell,subst_inst2]

theorem contract_embeds (c : Γ ⊢[PRAAx] contract P Q h z) : Γ ⊢[PRAAx] embeds P Q h h z := by
  unfold embeds
  ipra_enter [hi] with [c] using [subst_contract,subst_inst2]
  exact .andI (range_at _ _ _ _ c.andE₁ hi) (inverse_at _ _ _ _ _ c.andE₂.andE₂.andE₁ hi)

theorem restriction_permuted (c : Γ ⊢[PRAAx] contract P Q h z)
    (a : Γ ⊢[PRAAx] permutedCells P A B h z) :
    Γ ⊢[PRAAx] matEq (restriction P A h h z) B h h := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [c,a] using [subst_contract,subst_permutedCells,subst_restriction,
    subst_rationalEq,subst_cell]
  exact rationalEq_trans (restriction_at _ (contract_embeds c) hi hj) (permuted_at a hi hj)

#print axioms permuted_at
#print axioms contract_embeds
#print axioms restriction_permuted

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
