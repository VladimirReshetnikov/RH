import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMatrix
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSpecialization

/-! A single column of evaluations on all increasing fillings.
Multiplying it by the operator composes each original matrix with
the corresponding table of evaluated labels. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount compact_dot compactFactors compactLeft compactRight
  subst_compactLeft subst_compactRight)
open TerminalFillingDiagramRows (increasingFillings subst_increasingFillings increasing_filling_at
  diagramRowValid subst_diagramRowValid decodedFilling subst_decodedFilling decoded_valid)

open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials diagram_polynomial_at)
open TerminalNullFrame.MinorSubst (fillingValue subst_fillingValue)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def target (D d : PTm n) := sequence (var 1) one (columns D d)
ipra_subst target

private theorem target_at (D d : PTm n) :
    Γ ⊢[PRAAx] entry (target D d) zero ≐ columns D d := by
  simpa only [target,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.head_cons] using
    sequence_decode (Γ := Γ) (var 1) (x := columns D d) (i := zero) (N := one)
      (Order.lt_succ_of_le (le_refl zero))

def vector (D A d : PTm n) :=
  matrix D A d (increasingFillings D d) (target D d) (retainedFillingCount D d) one

def samples (D w d : PTm n) := vector D (matrices D w d) d

ipra_subst vector
ipra_subst samples

theorem vector_at (D A d : PTm n) {i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (vector D A d) i zero ≐ value D A (decodedFilling D d i) (columns D d) d := by
  refine (matrix_at D A d _ _ hi (Order.lt_succ_of_le (le_refl zero))).eqTrans ?_
  ipra_rw [increasing_filling_at D d i hi,target_at D d]

theorem samples_at (D w d : PTm n) {i : PTm n}
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let R := diagramPolynomials D (increasingFillings D d) d (retainedFillingCount D d)
    Γ ⊢[PRAAx] cell (samples D w d) i zero ≐ fillingValue w (entry R i) d := by
  intro R
  refine (vector_at D _ d hi).eqTrans ?_
  unfold R
  ipra_rw [diagram_polynomial_at _ _ _ _ i hi,increasing_filling_at D d i hi]
  exact (specialized_value D w _ d hd (decoded_valid _ _ _ hd)).eqSymm

theorem vector_mul (D A B d : PTm n) {i : PTm n}
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] scalarDot (operator D A d) (vector D B d) (retainedFillingCount D d) i zero ≐
      value D (composition D A B d) (decodedFilling D d i) (columns D d) d := by
  have hz : Γ ⊢[PRAAx] lt zero one := Order.lt_succ_of_le (le_refl _)
  have hq : Γ ⊢[PRAAx] diagramRowValid D (entry (target D d) zero) d := by
    ipra_rw [target_at D d]
    exact columns_valid D d hd
  have e := matrix_mul D A B d _ _ hi hz (increasing_valid D d hd hi) hq
  exact (right_map_cell _ _ _ _ _ _ _ hi hz).eqSymm.eqTrans
    (e.eqSymm.eqTrans (vector_at D _ d hi))

#print axioms samples_at
#print axioms vector_mul

end LeanProofs.IPRA.Analysis.GaussianFillingAction
