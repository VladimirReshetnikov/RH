import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockList

/-! Read the complete product, the prefix product, and the grade
of each power. The selected last factor has its full original grade
and the remaining factors contribute a nonnegative extra grade. -/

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

theorem block_product_at (p J X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap blockProduct p J X m) i ≐ gradeInput (entry X i) (pw p (entry J i)) := by
  simpa only [blockProduct,inst2,subst_gradeInput,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
    using block_map_at blockProduct p J X m i hi

theorem block_prefix_at (p J X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap blockPrefix p J X m) i ≐ gradeInput (entry X i) (pred (pw p (entry J i))) := by
  simpa only [blockPrefix,inst2,subst_gradeInput,PTm.subst_pred,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero] using block_map_at blockPrefix p J X m i hi

theorem block_grade_at (p J A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap blockGrade p J A m) i ≐ totalDegree (entry A i) (pw p (entry J i)) := by
  simpa only [blockGrade,inst2,totalDegree,subst_ap2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
    using block_map_at blockGrade p J A m i hi

theorem block_factor (p J X m i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap blockProduct p J X m) i ≐
      entry (blockMap blockPrefix p J X m) i * entry (blockMap blockLast p J X m) i := by
  refine (block_product_at _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_
    (congrMul (block_prefix_at _ _ _ _ _ hi) (block_last_at _ _ _ _ _ hi)).eqSymm)
  have size := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) (entry J i))
  unfold gradeInput
  exact (congrAp2 (prodF degreeBody) size (.eqRefl _)).eqTrans (input_next _ _)

theorem block_grade_le (p J A m i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (entry (blockMap blockLast p J A m) i) (entry (blockMap blockGrade p J A m) i) := by
  refine le_congr (block_last_at _ _ _ _ _ hi).eqSymm (block_grade_at _ _ _ _ _ hi).eqSymm ?_
  simpa only [degree_body_at,totalDegree] using term_le_sum degreeBody (x := entry A i) (block_last_lt p (entry J i) hp)

#print axioms block_product_at
#print axioms block_prefix_at
#print axioms block_grade_at
#print axioms block_factor
#print axioms block_grade_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
