import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScheduledRows

/-! # Computing the first sum of a common list

For unit weights, combining the row tables gives exactly the
matrix sum over the original list. This equality holds on the
entry codes, even for noncanonical input entries. -/

set_option autoImplicit false
set_option maxHeartbeats 2030000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowSpan (subst_columnData)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_multiply_one_left)
open RationalFiniteSum (sum_ext termwiseEq subst_term)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_at matSumCellBody)
open RationalMatrixAlgebra
open RationalRowSpanGaussianEmbedding (combinationAt columnBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M i j s r : PTm n}

def sameTerms (F Q : PTm 2) (N y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 F (var 0) (Syn.shift y) ≐ inst2 Q (var 0) (Syn.shift z))

ipra_subst sameTerms [Syn.subst_shift,Syn.shift_subst,subst_inst2]

private theorem summand (F : PTm 2) (t y i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (matSumCellBody F) t (pairT y (pairT i j)) ≐ cell (inst2 F t y) i j := by
  ipra_eval! [matSumCellBody,subst_cell,subst_inst2]

theorem scheduled_sum_at (F Q : PTm 2) (N y z : PTm n) (width : Γ ⊢[PRAAx] le r M)
    (eq : Γ ⊢[PRAAx] sameTerms F Q N y z)
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (combine count units (slices F) s r (schedule N M y)) i j ≐
      cell (matSum Q N z (s+r)) i j := by
  have e := combine_at count units (slices F) (schedule N M y) hi hj
  ipra_rw [count_at i N M y] at e using [subst_cell,subst_matMul]
  refine e.eqTrans ((matMul_cell _ _ _ _ _ _ _ (zero_lt_succ zero) hj).eqTrans ?_)
  refine Prf.eqTrans ?_ (matSum_at Q N z (s+r) i j (lt_of_lt_of_le hi (le_add_right _ _))
    (lt_of_lt_of_le hj (le_add_left _ _))).eqSymm
  unfold combinationAt
  refine sum_ext columnBody (matSumCellBody Q) N _ _ ?_
  unfold termwiseEq
  ipra_enter [ht] with [hj,width] using [subst_term,subst_rationalEq,subst_columnData,subst_entry,
    subst_inst2,subst_schedule,subst_pairT]
  ipra_scope t sh Δ shifting [i,j,N,M,y,z]
  have left := (matMul_term (Γ := Δ) (inst2 units i' (schedule N' M' y'))
    (inst2 (slices F) i' (schedule N' M' y')) zero j' t).eqTrans
    (multiply_congr (units_at i' M' y' ht) (slices_at F i' y' ht (lt_of_lt_of_le hj width)))
  exact rationalEq_trans (rationalEq_of_eq left)
    (rationalEq_trans (rationalEq_multiply_one_left _) (rationalEq_of_eq ((summand Q t z' i' j').eqTrans
      (cell_congr (eq.allOpen.wk.impE ht).eqSymm (.eqRefl _) (.eqRefl _))).eqSymm))

theorem scheduled_sum (F Q : PTm 2) (N s y z : PTm n) (width : Γ ⊢[PRAAx] le r M)
    (eq : Γ ⊢[PRAAx] sameTerms F Q N y z) :
    Γ ⊢[PRAAx] matEq (combine count units (slices F) s r (schedule N M y))
      (matSum Q N z (s+r)) s r := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [width,eq] using [subst_sameTerms,subst_inst2,subst_combine,subst_schedule,subst_matSum,
    subst_cell,subst_rationalEq]
  exact rationalEq_of_eq (scheduled_sum_at F Q _ _ _ width eq hi hj)

#print axioms scheduled_sum_at
#print axioms scheduled_sum

end LeanProofs.IPRA.Analysis.RationalRowProducts
