import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianValueRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramChange
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowSubspaceSupport

/-!
# Pull the filling Gram matrix back to the marked coordinates

Compute the weighted Gram matrix on the original filling rows. Its
pullback along the marked input coordinates equals the actual Gram
matrix of the resulting value rows at each cell.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGramTransport

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell right_map_row_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition (right_map_assoc_at)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalConjugation (point subst_point)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (scalarDot subst_scalarData scalar_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (rowCombination)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalRowSubspaceSupport (sameColumnPrefix same_column_prefix_at generated_sequence_eq)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet scalar_det_congr subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (value_equal_of_code)
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalRowGramChange (weighted_gram_right_map_at)
open TerminalFillingValueRows (valueRows)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def adjointBody : PTm 3 := point (cell (var 2) (var 1) (var 0))

/-- The actual Gaussian conjugate transpose of the coded coordinate table. -/
def adjoint (X N k : PTm n) : PTm n := table adjointBody k N X

ipra_subst adjoint [subst_table]

private theorem adjoint_at (X N k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (adjoint X N k) i j ≐ point (cell X j i) := by
  simpa only [adjoint, adjointBody, subst_point, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    table_lookup adjointBody k N X i j hi hj

private theorem map_left_congr_at (A B T M N K i j : PTm n)
    (h : Γ ⊢[PRAAx] sameColumnPrefix A B M N) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (rightMap A T M N K) i j ≐ cell (rightMap B T M N K) i j := by
  refine (right_map_cell A T M N K i j hi hj).eqTrans
    ((?_ : Γ ⊢[PRAAx] scalarDot A T N i j ≐ scalarDot B T N i j).eqTrans
      (right_map_cell B T M N K i j hi hj).eqSymm)
  have h' := h.shift; have hi' := hi.shift
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp [Fm.shift, Syn.shift] at h' hi' ⊢
  exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
    ((qmul_congr (same_column_prefix_at h'.wk hi'.wk Prf.hyp0) (.eqRefl _)).eqTrans
      (scalar_body_at _ _ _ _ (var 0)).eqSymm)

private theorem adjoint_cells (X N k : PTm n) :
    Γ ⊢[PRAAx] sameColumnPrefix (TerminalRowGramChange.adjoint X N k) (adjoint X N k) k N := by
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift]
  exact (TerminalRowGramChange.adjoint_at _ _ _ _ _ Prf.hyp1 Prf.hyp0).eqTrans
    (adjoint_at _ _ _ _ _ Prf.hyp1 Prf.hyp0).eqSymm

/-- Pull back the Gram of the filling map along the original marked coordinate table. -/
def coordinateGram (w : PTm 2) (F X b N k x : PTm n) : PTm n :=
  rightMap (rightMap (adjoint X N k) (weightedGram w F b N x) k N N) X k N k

ipra_subst coordinateGram [subst_rightMap, subst_adjoint, subst_weightedGram]

/-- The actual value-row Gram cells agree with the pullback of the Gram of the filling matrix. -/
theorem value_gram_at (w : PTm 2) (F X b N k x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (valueRows F X b N k) b k x) i j ≐
      cell (coordinateGram w F X b N k x) i j := by
  let G := weightedGram w F b N x
  let R := rightMap G X N N k
  exact (weighted_gram_right_map_at w F X b N k x i j hi hj).eqTrans
    ((map_left_congr_at (TerminalRowGramChange.adjoint X N k) (adjoint X N k) R k N k i j
      (adjoint_cells X N k) hi hj).eqTrans
      (right_map_assoc_at (adjoint X N k) G X k N N k i j hi hj).eqSymm)

/-- The pullback and the original value-row Gram determinant are the same literal Gaussian value. -/
theorem value_gram_det (w : PTm 2) (F X b N k x : PTm n) :
    Γ ⊢[PRAAx] scalarDet (weightedGram w (valueRows F X b N k) b k x) k ≐
      scalarDet (coordinateGram w F X b N k x) k := by
  refine scalar_det_congr _ _ k (.allI (.impI (.allI (.impI ?_))))
  simp [Fm.shift, Syn.shift]
  exact value_equal_of_code (value_gram_at w _ _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)

private theorem composed_row_eq (A B C M N K L i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] rowCombination C K L (entry (rightMap A B M N K) i) ≐
      rowCombination (rightMap B C N K L) N L (entry A i) := by
  have hi' := hi.shift
  unfold rowCombination
  refine generated_sequence_eq _ _ L _ _ (.allI (.impI ?_))
  change _ ⊢[PRAAx] entry (Syn.shift (rowCombination C K L (entry (rightMap A B M N K) i))) (var 0) ≐
    entry (Syn.shift (rowCombination (rightMap B C N K L) N L (entry A i))) (var 0)
  simp [Fm.shift, Syn.shift] at hi' ⊢
  exact (entry_congr (right_map_row_at _ _ _ _ _ _ hi'.wk) (.eqRefl (var 0))).eqSymm.eqTrans
    ((right_map_assoc_at _ _ _ _ _ _ _ _ _ hi'.wk Prf.hyp0).eqTrans
      (entry_congr (right_map_row_at _ _ _ _ _ _ hi'.wk) (.eqRefl (var 0))))

/-- The two literal compositions have the same generated table code. -/
theorem right_map_compose (A B C M N K L : PTm n) :
    Γ ⊢[PRAAx] rightMap (rightMap A B M N K) C M K L ≐ rightMap A (rightMap B C N K L) M N L := by
  unfold rightMap
  refine generated_sequence_eq _ _ M _ _ (.allI (.impI ?_))
  change _ ⊢[PRAAx] entry (Syn.shift (rightMap (rightMap A B M N K) C M K L)) (var 0) ≐
    entry (Syn.shift (rightMap A (rightMap B C N K L) M N L)) (var 0)
  simp [Syn.shift]
  exact (right_map_row_at _ _ _ _ _ _ Prf.hyp0).eqTrans
    ((composed_row_eq _ _ _ _ _ _ _ _ Prf.hyp0).eqTrans
      (right_map_row_at _ _ _ _ _ _ Prf.hyp0).eqSymm)

/-- Restricting the actual value rows gives the Gram determinant of the corresponding marked coordinates. -/
theorem restricted_value_gram_det (w : PTm 2) (F X T b N V k x : PTm n) :
    Γ ⊢[PRAAx] scalarDet (weightedGram w (rightMap (valueRows F X b N V) T b V k) b k x) k ≐
      scalarDet (coordinateGram w F (rightMap X T N V k) b N k x) k := by
  let X₀ := rightMap X T N V k
  have same : Γ ⊢[PRAAx] rightMap (valueRows F X b N V) T b V k ≐ valueRows F X₀ b N k :=
    right_map_compose F X T b N V k
  have h : Γ ⊢[PRAAx] scalarDet (weightedGram w (rightMap (valueRows F X b N V) T b V k) b k x) k ≐
      scalarDet (weightedGram w (valueRows F X₀ b N k) b k x) k := by
    ipra_congr (scalarDet (weightedGram w (var 0) (var 1) (var 2) (var 3)) (var 2) : PTm 4)
      with [same, .eqRefl b, .eqRefl k, .eqRefl x] using [subst_scalarDet, subst_weightedGram]
  exact h.eqTrans (value_gram_det w F X₀ b N k x)

theorem restricted_value_gram_det_closed (w : PTm 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (scalarDet (weightedGram w
      (rightMap (valueRows (var 0) (var 1) (var 3) (var 4) (var 5)) (var 2) (var 3) (var 5) (var 6))
      (var 3) (var 6) (var 7)) (var 6) ≐
      scalarDet (coordinateGram w (var 0) (rightMap (var 1) (var 2) (var 4) (var 5) (var 6))
        (var 3) (var 4) (var 6) (var 7)) (var 6)) :=
  closeUniv 8 (restricted_value_gram_det w _ _ _ _ _ _ _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGramTransport

namespace LeanProofs.IPRA.Analysis.GaussianFillingGramTransport

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGramTransport
  (adjoint subst_adjoint coordinateGram subst_coordinateGram value_gram_at value_gram_det
    right_map_compose restricted_value_gram_det restricted_value_gram_det_closed)

end LeanProofs.IPRA.Analysis.GaussianFillingGramTransport
