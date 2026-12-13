import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentPosition

/-! The packed word is the unique nonzero weight in the full
projection. Distinct words are separated by a concrete digit. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weight_hit (p F J c P Q : PTm n)
    (h : Γ ⊢[PRAAx] fits p F J c P Q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] wordWeight F (vectors p F J c P Q) Q (position p F J c P Q) ≐ one := by
  apply SumTactics.prod_one_of_bounded wordWeightBody
  ipra_enter [hs] with [h,hF] using [subst_pairT,subst_fits,subst_vectors,subst_position]
  exact (position_entry _ _ _ _ _ _ _ _ h hF hs).eqTrans (eqb_of_eq (.eqRefl _))

theorem weight_miss (p F J c P Q w : PTm n)
    (h : Γ ⊢[PRAAx] fits p F J c P Q) (hF : Γ ⊢[PRAAx] le one F)
    (hw : Γ ⊢[PRAAx] lt w (pw F Q)) (ne : Γ ⊢[PRAAx] neg (position p F J c P Q ≐ w)) :
    Γ ⊢[PRAAx] wordWeight F (vectors p F J c P Q) Q w ≐ zero := by
  ipra_cases (Order.lt_or_gt_of_ne ne) as [gt,lt] with [h,hF,hw]
  · have bad := tuple_digit_order _ _ _ _ hF gt hw
    exact prod_zero_of wordWeightBody bad.andE₁ ((position_entry _ _ _ _ _ _ _ _ h hF bad.andE₁).eqTrans
      (eqb_zero_of_gt bad.andE₂))
  · have bad := tuple_digit_order _ _ _ _ hF lt (position_lt _ _ _ _ _ _ h)
    exact prod_zero_of wordWeightBody bad.andE₁ ((position_entry _ _ _ _ _ _ _ _ h hF bad.andE₁).eqTrans
      (eqb_zero_of_lt bad.andE₂))

#print axioms weight_hit
#print axioms weight_miss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
