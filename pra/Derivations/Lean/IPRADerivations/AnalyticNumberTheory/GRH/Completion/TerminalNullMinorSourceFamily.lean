import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceMultiplication

/-! Index the combined filling rows by the same padded word space as the
network, independently of the point of evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingPolynomialProduct (scalarBody scalar_column_at fillingValue subst_fillingValue
  fillingPolynomial subst_fillingPolynomial filling_polynomial_value)
open GaussianRationalHorner (evaluate subst_evaluate)
open TerminalFillingPolynomialRows (rowPolynomial subst_rowPolynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def words (D Q : PTm n) := pw (retainedBase D Q) Q
ipra_subst words

def familyBody : PTm 2 :=
  let a := fstT (var 1)
  let D := sndT a
  let Q := sndT (var 1)
  combined (fstT a) D (retainedBase D Q) (var 0) Q

def family (T D Q : PTm n) := sequence familyBody (words D Q) (pairT (pairT T D) Q)
ipra_subst family

theorem family_at (T D Q w : PTm n) (hw : Γ ⊢[PRAAx] lt w (words D Q)) :
    Γ ⊢[PRAAx] entry (family T D Q) w ≐ combined T D (retainedBase D Q) w Q := by
  refine (sequence_decode familyBody hw).eqTrans ?_
  ipra_eval [familyBody,subst_combined,subst_retainedBase]

theorem family_length (T D Q w : PTm n) (hw : Γ ⊢[PRAAx] lt w (words D Q)) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length (entry (family T D Q) w) ≐
      width D Q :=
  (congrFst (family_at T D Q w hw)).eqTrans (combined_length _ _ _ _ _)

theorem row_value (T D Q w b z : PTm n) (hw : Γ ⊢[PRAAx] lt w (words D Q)) :
    Γ ⊢[PRAAx] evaluate (rowPolynomial (family T D Q) b (width D Q) w) z ≐
      atRow T D (retainedBase D Q) w b z Q := by
  unfold rowPolynomial
  ipra_rw [family_at T D Q w hw] using [subst_evaluate,subst_fillingPolynomial]
  exact filling_polynomial_value _ _ _ _

#print axioms family_at
#print axioms family_length
#print axioms row_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
