import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAll
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPoint

/-! The homogeneous paired product fits in the radix window and evaluates to the two source coordinates in the lifted assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSubst (address address_lt volume)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem homogeneous_bound (d N P k : PTm n) (h : Γ ⊢[PRAAx] homogeneous d N P k) :
    Γ ⊢[PRAAx] bounded P (pred (pw (succ d) N)) := by
  apply bound_of
  ipra_enter [hi] with [h] using [subst_homogeneous,subst_count,subst_exponent,PTm.subst_pred]
  have lt := degree_word_index _ _ _ _ (word_at _ _ _ _ _ h hi)
  exact Common.le_of_lt_succ (lt_congr (.eqRefl _)
    (Common.pos_of_one_le (le_trans (Common.one_le_succ _) lt)) lt)

theorem paired_at_source (p F S H M d N Q b m s t r k z l a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (hs : Γ ⊢[PRAAx] lt s Q) (ht : Γ ⊢[PRAAx] lt t Q)
    (hr : Γ ⊢[PRAAx] lt r b) (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k d) :
    let q := pw p (succ H)
    let P := product p F S H (primary p F S H M d N b m s r k a) (partnerForm M d N b m t r a)
    let X := assignment q F M d N z (volume Q b m)
    Γ ⊢[PRAAx] rem (grouped P l z (count P) (pw (succ d) N)) q ≐
      entry (liftMul p F S H (liftPower p F S H (entry X (address b m s r a)) k)
        (entry X (address b m t r a))) l := by
  intro q P X
  have hF := le_trans (Common.one_le_succ _) hl
  have hm := homogeneous_pair p F S H M d N (address b m s r a) (address b m t r a) k hk
  have pos := Common.pos_of_one_le (pw_one_le (Γ := Γ) (Common.one_le_succ d) N)
  refine (read_eval q F P l z _ _ hl (homogeneous_bound _ _ _ _ hm) (Common.pred_lt pos)).eqTrans
    (entry_congr ?_ (.eqRefl l))
  dsimp only [P,X,primary,partnerForm]
  ipra_rw [point_at _ _ _ _ _ _ _ _ (address_lt _ _ _ _ _ _ hs hr ha),
    point_at _ _ _ _ _ _ _ _ (address_lt _ _ _ _ _ _ ht hr ha),
    eval_product _ _ _ _ _ _ _ hp hF,eval_power _ _ _ _ _ _ _ hp hF] using
    [subst_liftMul,subst_liftPower]

#print axioms homogeneous_bound
#print axioms paired_at_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
