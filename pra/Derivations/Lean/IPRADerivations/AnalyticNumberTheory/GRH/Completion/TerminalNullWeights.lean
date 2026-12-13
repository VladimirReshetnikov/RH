import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivot
import IPRADerivations.Core.SumTactics

/-! Add the entire price of the new constraint to one pivot. The sum of the row weights grows by exactly that price, even when the constraint is redundant. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def priceBody : PTm 2 :=
  entry (fstT (var 1)) (var 0)+eqb (fstT (sndT (var 1))) (var 0)*sndT (sndT (var 1))

def charge (W h r t : PTm n) := sequence priceBody h (pairT W (pairT r t))
ipra_subst charge

theorem charge_at (W h r t i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (charge W h r t) i ≐ entry W i+eqb r i*t := by
  refine (sequence_decode priceBody hi).eqTrans ?_
  ipra_eval [priceBody]

theorem charge_grows (W h r t i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] le (entry W i) (entry (charge W h r t) i) :=
  le_congr (.eqRefl _) (charge_at _ _ _ _ _ hi).eqSymm (le_add_right _ _)

theorem charge_pays (W h r t i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (same : Γ ⊢[PRAAx] i ≐ r) :
    Γ ⊢[PRAAx] le t (entry (charge W h r t) i) := by
  ipra_rw [charge_at W h r t i hi,eqb_of_eq same.eqSymm,one_mul]
  exact le_add_left _ _

theorem weight_succ (W i : PTm n) :
    Γ ⊢[PRAAx] weight W (succ i) ≐ weight W i+entry W i := by
  simpa only [weight,weight_at] using sum_succ' (Γ := Γ) weightBody i W

private theorem weight_prefix (W h r t m : PTm n) (hm : Γ ⊢[PRAAx] le m h) :
    Γ ⊢[PRAAx] weight (charge W h r t) m ≐ weight W m+ap2 (sumF (dB (var 1))) m (pairT r t) := by
  ipra_induct_upto m using [subst_charge,subst_weight]
  · unfold weight
    ipra_rw [sum_zero,sum_zero,sum_zero,add_zero]
  · ipra_step [ih,hi] with [hm] using [subst_charge,subst_weight]
    ipra_scope i sh Δ shifting [W,h,r,t]
    have e := dS_succ (Γ := Δ) (var 1) i r' t'
    change Δ ⊢[PRAAx] ap2 (sumF (dB (var 1))) (succ i) (pairT r' t') ≐
      ap2 (sumF (dB (var 1))) i (pairT r' t')+eqb r' i*t' at e
    ipra_rw [weight_succ,weight_succ,ih,e,charge_at W' h' r' t' i (lt_of_lt_of_le hi hm)]
      using [subst_weight]
    dsimp only [W',r',t',i,Syn.shift]
    ipra_ring

theorem weight_charge (W h r t : PTm n) (hr : Γ ⊢[PRAAx] lt r h) :
    Γ ⊢[PRAAx] weight (charge W h r t) h ≐ weight W h+t := by
  have delta : Γ ⊢[PRAAx] ap2 (sumF (dB (var 1))) h (pairT r t) ≐ t := by
    simpa [inst2] using sum_delta (var 1) (x := t) hr
  exact (weight_prefix W h r t h (le_refl _)).eqTrans (congrAdd (.eqRefl _) delta)

#print axioms charge_at
#print axioms charge_grows
#print axioms charge_pays
#print axioms weight_succ
#print axioms weight_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
