import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingReassemble
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRouteRows

/-! At a given site and row, evaluating the complete label table gives the original sum with its routed partner. -/

set_option autoImplicit false
set_option maxHeartbeats 1620000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem evaluate_row (p F S H M d N Q b m T k B z l i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (perm : Γ ⊢[PRAAx] siteMap T B Q) (hk : Γ ⊢[PRAAx] lt k d) (hi : Γ ⊢[PRAAx] lt i (Q*b)) :
    let q := pw p (succ H)
    let X := assignment q F M d N z (volume Q b m)
    Γ ⊢[PRAAx] inst2 (familyBody fibreBody) i (familyData q F (fibreInput p F S H M d N b m T k) z l) ≐
      rem (inst2 sourceRowsBody i (sourceRowsData p F S H X b m T k l)) q := by
  intro q X
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right
    (le_trans (Common.one_le_succ _) hi))
  have hs := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm Q b) hi)
  have ht := (site_map_at T B Q _ perm hs).andE₁
  have hr := (div_mod_at (x := i) pos).andE₂
  refine (family_body_at _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [fibre_at,source_rows_at] using [subst_entry,subst_eval]
  exact (paired_eval_labels p F S H M d N b m (quo i b) (entry T (quo i b)) (rem i b) k z l hp hl).eqTrans
    (paired_reassemble p F S H M d N Q b m _ _ _ k z l hp hl hs ht hr hk)

theorem evaluate_rows (p F S H M d N Q b m T k B z l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (perm : Γ ⊢[PRAAx] siteMap T B Q) (hk : Γ ⊢[PRAAx] lt k d) :
    let q := pw p (succ H)
    let X := assignment q F M d N z (volume Q b m)
    Γ ⊢[PRAAx] entry (eval q F (coupledSeries p F S H M d N Q b m T k) z) l ≐
      rem (ap2 (sumF sourceRowsBody) (Q*b) (sourceRowsData p F S H X b m T k l)) q := by
  dsimp only
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  refine (eval_flatten_at fibreBody _ _ _ _ _ _ _ pos hl (fibre_width p F S H M d N Q b m T k)).eqTrans ?_
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le pos) ?_
  ipra_enter [hi] with [hp,hl,perm,hk,pos] using
    [subst_prime,subst_siteMap,subst_sourceRowsData,subst_assignment,subst_volume,
      subst_familyData,subst_fibreInput,pw]
  ipra_scope i sh Δ shifting [p,F,S,H,M,d,N,Q,b,m,T,k,B,z,l]
  exact rem_eq_of_eq_rem (Common.pos_of_one_le pos)
    (evaluate_row p' F' S' H' M' d' N' Q' b' m' T' k' B' z' l' i hp hl perm hk hi)

#print axioms evaluate_row
#print axioms evaluate_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
