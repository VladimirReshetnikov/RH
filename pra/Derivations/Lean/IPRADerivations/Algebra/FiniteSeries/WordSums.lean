import IPRADerivations.Algebra.FiniteSeries.WordLow
import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Sums of raw coefficient tables of bounded total degree -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
variable [Coefficients]

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_low_zero (d U q F r : PTm n) :
    Γ ⊢[PRAAx] wordLow d U q F (jetZero q F (wordBlock d U)) r := by
  unfold wordLow
  ipra_enter [he,_w,_hk,_hr] using [subst_wordBlock,subst_jetZero]
  exact jet_zero_at _ _ _ _ he

def wordFamilyLow (g : PTm 2) (d U q F r m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    wordLow (Syn.shift d) (Syn.shift U) (Syn.shift q) (Syn.shift F)
      (inst2 g (var 0) (Syn.shift x)) (Syn.shift r))
omit [Coefficients] in
ipra_subst wordFamilyLow [Syn.subst_shift,Syn.shift_subst,subst_wordLow,subst_inst2]

theorem word_low_sum (g : PTm 2) (d U q F r m x : PTm n)
    (h : Γ ⊢[PRAAx] wordFamilyLow g d U q F r m x) :
    Γ ⊢[PRAAx] wordLow d U q F (jetSum g q F (wordBlock d U) m x) r := by
  unfold wordLow
  ipra_enter [he,w,hk,hr] with [h] using [subst_wordFamilyLow,subst_wordLow,subst_inst2,subst_wordBlock,subst_jetSum]
  refine (jet_sum_at _ _ _ _ _ _ _ he).eqTrans (fold_zero _ _ _ _ _ ?_)
  ipra_enter [hi] with [w,hk,hr,h] using [subst_wordFamilyLow,subst_wordLow,subst_word,subst_wordDegree,subst_inst2]
  refine (jet_slice_at _ _ _ _).eqTrans ?_
  refine word_low_at _ _ _ _ _ _ _ _ ?_ w hk hr
  ipra_elim h at (var 0) with [hi] using [wordFamilyLow,subst_wordLow,subst_inst2]

#print axioms word_low_zero
#print axioms word_low_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
