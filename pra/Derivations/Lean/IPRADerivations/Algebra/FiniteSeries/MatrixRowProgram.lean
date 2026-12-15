import IPRADerivations.Algebra.FiniteSeries.MatrixPrograms

/-! # Matrix substitutions with all parameters supplied at runtime

Packing the matrix and the ring data as one parameter allows the same
row program to be used under additional arithmetic binders. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def representsMatrix (g : PTm 2) (q F R S d L M x : PTm n) :=
  Fm.all (inst2 g (var 0) (Syn.shift x) ≐ networkForm (Syn.shift q) (Syn.shift F)
    (Syn.shift R) (Syn.shift S) (Syn.shift d) (Syn.shift L) (Syn.shift M) (var 0))
omit [Coefficients] in
ipra_subst representsMatrix [subst_inst2,subst_networkForm,Syn.subst_shift,Syn.shift_subst]

theorem represents_matrix_at (g : PTm 2) (q F R S d L M x i : PTm n)
    (rows : Γ ⊢[PRAAx] representsMatrix g q F R S d L M x) :
    Γ ⊢[PRAAx] inst2 g i x ≐ networkForm q F R S d L M i := by
  ipra_elim rows at i using [representsMatrix,subst_inst2,subst_networkForm]

theorem matrix_program_rows {Δ : List (Fm PTm 1)} (q F R S d L M : PTm 1) :
    Δ ⊢[PRAAx] representsMatrix (matrixProgram q F R S d L M) q F R S d L M (var 0) := by
  unfold representsMatrix
  ipra_enter
  rw [inst2_vars]
  exact .eqRefl _

def matrixRowBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  networkForm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (fstT (sndT c)) (sndT (sndT c)) (var 0)

theorem matrix_row_at (q F R S d L M i : PTm n) :
    Γ ⊢[PRAAx] inst2 matrixRowBody i (formData q F R S d L M) ≐
      networkForm q F R S d L M i := by
  ipra_eval [matrixRowBody,formData,subst_networkForm]

theorem matrix_body_rows (q F R S d L M : PTm n) :
    Γ ⊢[PRAAx] representsMatrix matrixRowBody q F R S d L M (formData q F R S d L M) := by
  unfold representsMatrix
  ipra_enter using [subst_formData]
  exact matrix_row_at _ _ _ _ _ _ _ _

def matrixProduct (q F R S d L m M A : PTm n) :=
  formProduct matrixRowBody q F R S d L m (formData q F R S d L M) A
omit [Coefficients] in
ipra_subst matrixProduct [subst_formProduct,subst_formData]

theorem matrix_product_of_rows (g : PTm 2) (q F R S d L m M A x : PTm n)
    (rows : Γ ⊢[PRAAx] representsMatrix g q F R S d L M x) :
    Γ ⊢[PRAAx] formProduct g q F R S d L m x A ≐ matrixProduct q F R S d L m M A := by
  refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [rows] using [subst_tripleData,subst_formData,subst_representsMatrix]
  refine (eval_form_body _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (eval_form_body _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact eval_jet_congr _ _ _ _ _ _
    ((represents_matrix_at _ _ _ _ _ _ _ _ _ _ rows).eqTrans (matrix_row_at _ _ _ _ _ _ _ _).eqSymm)
    (.eqRefl _)

theorem matrix_program_product {Δ : List (Fm PTm 1)} (q F R S d L m M A : PTm 1) :
    Δ ⊢[PRAAx] formProduct (matrixProgram q F R S d L M) q F R S d L m (var 0) A ≐
      matrixProduct q F R S d L m M A :=
  matrix_product_of_rows _ _ _ _ _ _ _ _ _ _ _ (matrix_program_rows _ _ _ _ _ _ _)

#print axioms represents_matrix_at
#print axioms matrix_program_rows
#print axioms matrix_row_at
#print axioms matrix_body_rows
#print axioms matrix_product_of_rows
#print axioms matrix_program_product

end LeanProofs.IPRA.Algebra.FiniteSeries
