import IPRADerivations.Algebra.FiniteSeries.EvaluationPrefix

/-! # Prefix agreement under substitution

Substitution preserves the common prefix of any two jets. If the
inner jet has no constant term and the outer series starts in
degree two, the common prefix gains another coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_add_same_through (q F N A B X j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j N) (same : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] sameThrough (jetAdd q F N X A) (jetAdd q F N X B) j := by
  unfold sameThrough
  ipra_enter [hi] with [hj,same] using [subst_jetAdd,subst_sameThrough]
  have live := lt_of_le_of_lt hi hj
  refine (jet_add_at _ _ _ _ _ _ live).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ live).eqSymm)
  exact sum_congr _ _ (.eqRefl _) (same_through_at same hi)

theorem eval_jet_same_through (q F R S d N A B E j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j N) (same : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] sameThrough (evalJet q F R S d N A E) (evalJet q F R S d N B E) j := by
  unfold sameThrough
  ipra_enter [hi] with [hj,same] using [subst_evalJet,subst_sameThrough]
  have live := lt_of_le_of_lt hi hj
  refine entry_sum_congr _ _ _ _ _ _ _ _ _ live ?_
  ipra_enter [_hm] with [hi,hj,live,same] using [subst_taylorData,subst_sameThrough]
  refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqSymm
  refine (jet_act_at _ _ _ _ _ _ _ _ live).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ live).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _)
    (same_through_at (jet_power_same_through _ _ _ _ _ _ _ _ _ hj same) hi)

theorem eval_jet_next_prefix (q F R S d N A B E j : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A one)
    (hE : Γ ⊢[PRAAx] jetVanish q F (succ d) E two)
    (hj : Γ ⊢[PRAAx] lt (succ j) N)
    (same : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] sameThrough (evalJet q F R S d N A E) (evalJet q F R S d N B E) (succ j) := by
  have prior := eval_jet_same_through q F R S d N A B E j (le_of_lt hj) same
  have last := eval_jet_next q F R S d N A B E j hA hE hj same
  unfold sameThrough
  ipra_enter [hi] with [prior,last] using [subst_sameThrough,subst_entry,subst_evalJet]
  ipra_cases (lt_or_eq_of_le hi) as [early,eq] with [prior,last]
  · exact same_through_at prior (Common.le_of_lt_succ early)
  · ipra_rw [eq] using [subst_entry]
    exact last

#print axioms jet_add_same_through
#print axioms eval_jet_same_through
#print axioms eval_jet_next_prefix

end LeanProofs.IPRA.Algebra.FiniteSeries
