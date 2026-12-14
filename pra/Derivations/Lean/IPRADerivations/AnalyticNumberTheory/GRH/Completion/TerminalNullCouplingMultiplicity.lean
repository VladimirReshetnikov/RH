import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMaskCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAll
import IPRADerivations.Foundations.KroneckerSubstitution

/-! Count repeated exponents of a homogeneous sparse polynomial before specializing its variables. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open TerminalFillingKronecker (labelCounts subst_labelCounts labelRange weighted_label_counts
  weighted_labels_body_at)
open private weightedCountsBody weighted_counts_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplicity (P J j : PTm n) :=
  entry (labelCounts (sequence labelCell (count P) P) zero (count P) J) j
ipra_subst multiplicity [subst_entry,subst_labelCounts,subst_sequence,subst_count]

theorem exponent_range (d U P k J : PTm n)
    (h : Γ ⊢[PRAAx] homogeneous d U P k) (hJ : Γ ⊢[PRAAx] le (pw (succ d) U) J) :
    Γ ⊢[PRAAx] labelRange (sequence labelCell (count P) P) (count P) J := by
  unfold labelRange
  ipra_enter [hi] with [h,hJ] using [subst_homogeneous,subst_sequence,subst_count,pw]
  ipra_scope i sh Δ shifting [P]
  have e := (sequence_decode labelCell (x := P') hi).eqTrans (label_cell_at i P')
  exact lt_congr e.eqSymm (.eqRefl _) (le_trans (degree_word_index _ _ _ _ (word_at _ _ _ _ _ h hi)) hJ)

/-- A sum indexed by exponents with their natural multiplicities equals the sum over the original list. -/
theorem sum_multiplicity (f g h : PTm 2) (P J x y z : PTm n)
    (range : Γ ⊢[PRAAx] labelRange (sequence labelCell (count P) P) (count P) J)
    (byLabel : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        multiplicity (Syn.shift P) (Syn.shift J) (var 0) * inst2 g (var 0) (Syn.shift y)))
    (byTerm : Γ ⊢[PRAAx] Fm.all (lt (var 0) (count (Syn.shift P)) ⟶
      inst2 g (exponent (Syn.shift P) (var 0)) (Syn.shift y) ≐ inst2 h (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (sumF f) J x ≐ ap2 (sumF h) (count P) z := by
  refine Prf.eqTrans ?_ ((weighted_label_counts g _ zero y _ _ range).eqTrans ?_)
  · refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj] using [subst_labelCounts,subst_sequence,subst_count]
    exact (byLabel.allOpen.wk.impE hj).eqTrans (weighted_counts_body_at _ _ _ _).eqSymm
  · refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_sequence,subst_count]
    ipra_scope i sh Δ shifting [P]
    have e := (sequence_decode labelCell (x := P') hi).eqTrans (label_cell_at i P')
    exact (weighted_labels_body_at _ _ _ _).eqTrans
      ((congrInst2 g e (.eqRefl _)).eqTrans (byTerm.allOpen.wk.impE hi))

#print axioms exponent_range
#print axioms sum_multiplicity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
