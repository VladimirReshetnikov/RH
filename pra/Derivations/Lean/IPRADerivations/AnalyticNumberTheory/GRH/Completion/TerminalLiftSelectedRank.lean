import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchDisjointPlaces

/-! The second block in the grouped order of units counts distinct selected
places. None are lost when the class of one is removed first. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank keepZero keepNonzero keepNonzero_at partition_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.SequenceMembership (distinct subst_distinct)
open LeanProofs.IPRA.Signum (sg sg_zero)
open ClassOneCount (rawBody raw_at unit_bit)
open TerminalGainDirectionCount (body_at selected_count)
open TerminalGainSelectedCount (members)
open TerminalOriginalPrimeGain (selected)
open TerminalOriginalPrimeGainSum (subst_selected)
open Totient (totBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst members [Syn.subst_shift,Syn.shift_subst,subst_length,subst_entry,↓Gcd.subst_gcd,rem,subst_ap2]

def selectedBody : PTm 2 := selected (var 1) (var 0)

theorem selected_at (places τ : PTm n) : inst2 selectedBody τ places = selected places τ := by
  simp only [selectedBody,inst2,subst_selected,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem disjoint_product (q Q places τ : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) q)
    (noDup : Γ ⊢[PRAAx] distinct places) (hList : Γ ⊢[PRAAx] members q Q places) :
    Γ ⊢[PRAAx] inst2 (keepZero totBody rawBody) τ (pairT Q q) * sg (selected places τ) ≐
      inst2 totBody τ Q * sg (selected places τ) := by
  ipra_cases (eq_or_ne (rem τ q) (rem one q)) as [inClass,outside] with [hq,noDup,hList]
  · have empty := TerminalGainArchDisjointPlaces.selected_zero_in_class_one q Q places τ
      hq inClass noDup hList
    have e := (Common.congrSg empty).eqTrans sg_zero
    exact (mul_eq_zero_of_right e).eqTrans (mul_eq_zero_of_right e).eqSymm
  refine congrMul (partition_zero totBody Q ?_).andE₁ (.eqRefl _)
  rw [raw_at]
  exact eqb_of_ne outside

theorem selected_rank (q Q places : PTm n) (hq : Γ ⊢[PRAAx] le (num 3) q)
    (noDup : Γ ⊢[PRAAx] distinct places) (hList : Γ ⊢[PRAAx] members q Q places) :
    Γ ⊢[PRAAx] rank (keepNonzero (keepZero totBody rawBody) selectedBody)
      Q (pairT (pairT Q q) places) ≐ length places := by
  refine Prf.eqTrans (sum_congr_bounded _ _ _ _ _ ?_) (selected_count q Q places noDup hList)
  ipra_enter [_hi] with [hq,noDup,hList] using [subst_distinct,subst_members]
  ipra_scope τ _ _ shifting [q, Q, places]
  rw [inst2_sgB]
  refine (Common.congrSg (keepNonzero_at _ _ _ _ _)).eqTrans ?_
  rw [selected_at]
  refine (Common.congrSg (disjoint_product q' Q' places' τ hq noDup hList)).eqTrans ?_
  exact (unit_bit Q' τ (Common.sg_le_one _)).eqTrans (body_at places' Q' τ).eqSymm

#print axioms subst_members
#print axioms selected_at
#print axioms selected_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
