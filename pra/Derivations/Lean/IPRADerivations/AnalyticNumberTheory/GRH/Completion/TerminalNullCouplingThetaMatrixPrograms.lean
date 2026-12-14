import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFormHomogeneous
import IPRADerivations.Algebra.FiniteSeries.TaylorOrder
import IPRADerivations.Algebra.FiniteSeries.LinearOrder

/-! # Form and correction programs from a matrix and one coefficient list

Evaluate every correction on the same linear form used to build
the curve. Two initial zeros suffice for the required order. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrixProgram (q F R S d L M : PTm 1) : PTm 2 :=
  networkForm (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (Syn.shift d) (Syn.shift L) (Syn.shift M) (var 0)

def correctionProgram (f : PTm 2) (q F R S d L M x : PTm 1) : PTm 2 :=
  taylorAt f (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (Syn.shift (wordLength d L)) (Syn.shift (succ d)) (matrixProgram q F R S d L M) (Syn.shift x)

theorem matrix_program_at (q F R S d L M i : PTm 1) :
    inst2 (matrixProgram q F R S d L M) i (var 0) = networkForm q F R S d L M i := by
  change Syn.subst ![i,var 0] (matrixProgram q F R S d L M) = _
  simp only [matrixProgram,subst_networkForm,sample_read_shift,Syn.subst_var,Matrix.cons_val_zero]

theorem correction_program_at (f : PTm 2) (q F R S d L M x i : PTm 1) :
    inst2 (correctionProgram f q F R S d L M x) i (var 0) =
      taylorAt f q F R S (wordLength d L) (succ d) (networkForm q F R S d L M i) x := by
  change Syn.subst ![i,var 0] (correctionProgram f q F R S d L M x) = _
  simp only [correctionProgram,matrixProgram,subst_taylorAt,subst_networkForm,
    sample_read_shift,Syn.subst_var,Matrix.cons_val_zero]

def correctionOrder (f : PTm 2) (q F x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift two) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ coeffZero (Syn.shift q) (Syn.shift F))
ipra_subst correctionOrder [subst_inst2,subst_coeffZero,Syn.subst_shift,Syn.shift_subst]

theorem matrix_correction_order (f : PTm 2) (q F R S d L M x i : PTm n)
    (low : Γ ⊢[PRAAx] correctionOrder f q F x) :
    let N := wordLength d L
    let A := taylorAt f q F R S N (succ d) (networkForm q F R S d L M i) x
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N A ⋏
      jetVanish q F N A (FiniteSeries.wordBlock d L * two) := by
  have supp := network_form_support (Γ := Γ) q F R S d L M i
  have deg := network_form_homogeneous (Γ := Γ) q F R S d L M i
  exact .andI (taylor_at_support _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp)
    (taylor_at_vanish _ _ _ _ _ _ _ _ _ _ _ (word_linear_vanish _ _ _ _ _ deg) low)

#print axioms matrix_program_at
#print axioms correction_program_at
#print axioms matrix_correction_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
