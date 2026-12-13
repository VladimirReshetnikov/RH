import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockRead

/-! Extract one coordinate from each power by quantifier-free induction.
The selected grades form a lower bound for the complete sum of grades. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem input_product (A B E m : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ entry (Syn.shift A) (var 0) ≐
      entry (Syn.shift B) (var 0) * entry (Syn.shift E) (var 0))) :
    Γ ⊢[PRAAx] gradeInput A m ≐ gradeInput B m * gradeInput E m := by
  ipra_induct_upto m using [subst_gradeInput]
  · unfold gradeInput
    ipra_rw [prod_zero,prod_zero,prod_zero,one_mul]
  · ipra_step [ih,hi] using [subst_gradeInput]
    have next := h.allOpen.wk.wk.impE hi
    simp only [Syn.shift] at next
    ipra_rw [input_next,input_next,input_next,ih,next]
    ipra_ring

theorem block_product (p J X m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] gradeInput (blockMap blockProduct p J X m) m ≐
      gradeInput (blockMap blockPrefix p J X m) m * gradeInput (blockMap blockLast p J X m) m := by
  apply input_product
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_blockMap]
  exact block_factor _ _ _ _ _ hp hi

theorem block_grade_sum (p J A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (totalDegree (blockMap blockLast p J A m) m)
      (totalDegree (blockMap blockGrade p J A m) m) := by
  apply sum_le_params degreeBody degreeBody
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_blockMap]
  rw [degree_body_at,degree_body_at]
  exact block_grade_le _ _ _ _ _ hp hi

#print axioms input_product
#print axioms block_product
#print axioms block_grade_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
