import IPRADerivations.Algebra.FiniteSeries.MatrixForms
import IPRADerivations.Algebra.FiniteSeries.RescaleForms
import IPRADerivations.Algebra.FiniteSeries.TaylorOrder

/-! # Linear substitution programs from arbitrary coefficient matrices -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def matrixProgram (q F R S d L M : PTm 1) : PTm 2 :=
  networkForm (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (Syn.shift d) (Syn.shift L) (Syn.shift M) (var 0)

def correctionProgram (f : PTm 2) (q F R S d L M x : PTm 1) : PTm 2 :=
  taylorAt f (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (Syn.shift (wordLength d L)) (Syn.shift (succ d)) (matrixProgram q F R S d L M) (Syn.shift x)

theorem matrix_program_at (q F R S d L M i : PTm 1) :
    inst2 (matrixProgram q F R S d L M) i (var 0) = networkForm q F R S d L M i := by
  change Syn.subst ![i,var 0] (matrixProgram q F R S d L M) = _
  simp only [matrixProgram,subst_networkForm,subst_shift_unary,Syn.subst_var,Matrix.cons_val_zero]

theorem correction_program_at (f : PTm 2) (q F R S d L M x i : PTm 1) :
    inst2 (correctionProgram f q F R S d L M x) i (var 0) =
      taylorAt f q F R S (wordLength d L) (succ d) (networkForm q F R S d L M i) x := by
  change Syn.subst ![i,var 0] (correctionProgram f q F R S d L M x) = _
  simp only [correctionProgram,matrixProgram,subst_taylorAt,subst_networkForm,
    subst_shift_unary,Syn.subst_var,Matrix.cons_val_zero]

def correctionOrder (f : PTm 2) (q F x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift two) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst correctionOrder [subst_inst2,subst_coeffZero,Syn.subst_shift,Syn.shift_subst]

theorem matrix_correction_order (f : PTm 2) (q F R S d L M x i : PTm n)
    (low : Γ ⊢[PRAAx] correctionOrder f q F x) :
    let N := wordLength d L
    let A := taylorAt f q F R S N (succ d) (networkForm q F R S d L M i) x
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N A ⋏
      jetVanish q F N A (wordBlock d L * two) := by
  have supp := network_form_support (Γ := Γ) q F R S d L M i
  have deg := network_form_homogeneous (Γ := Γ) q F R S d L M i
  exact .andI (taylor_at_support _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp)
    (taylor_at_vanish _ _ _ _ _ _ _ _ _ _ _ (word_linear_vanish _ _ _ _ _ deg) low)

#print axioms matrix_program_at
#print axioms correction_program_at
#print axioms matrix_correction_order

theorem matrix_linear_forms {Δ : List (Fm PTm 1)} (q F R S d L M m : PTm 1) :
    Δ ⊢[PRAAx] linearForms (matrixProgram q F R S d L M) q F d L m (var 0) := by
  unfold linearForms
  ipra_enter [_hi] using [subst_wordLength]
  rw [inst2_vars]
  exact .andI (network_form_support _ _ _ _ _ _ _ _) (network_form_homogeneous _ _ _ _ _ _ _ _)

#print axioms matrix_linear_forms

end LeanProofs.IPRA.Algebra.FiniteSeries
