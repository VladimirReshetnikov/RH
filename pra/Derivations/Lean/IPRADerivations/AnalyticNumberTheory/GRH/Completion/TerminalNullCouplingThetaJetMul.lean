import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaAssoc
import IPRADerivations.Foundations.SequenceComposition

/-! Multiply finite coefficient tables by convolution through an internal length. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetEntry : PTm 2 := entry (var 1) (var 0)

theorem jet_entry (A m : PTm n) :
    Γ ⊢[PRAAx] inst2 jetEntry m A ≐ entry A m := by
  ipra_eval [jetEntry,subst_entry]

/-- The multiplication program stores the first N coefficients.
The two source tables may be longer. -/
def jetMul (q F R S N A B : PTm n) :=
  sequence (productBody jetEntry jetEntry) N (productData q F R S A B)
ipra_subst jetMul [subst_sequence,subst_productData]

theorem jet_mul_at (q F R S N A B m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A B) m ≐ cauchy jetEntry jetEntry q F R S A B m :=
  (sequence_decode _ hm).eqTrans (product_at _ _ _ _ _ _ _ _ _)

/-- Decoding the intermediate table under a product only needs the
prefix through the requested output order. -/
theorem jet_read (f : PTm 2) (N x m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 jetEntry (var 0) (Syn.shift (sequence f N x)) ≐ inst2 f (var 0) (Syn.shift x)) := by
  ipra_enter [hi] with [hm] using [subst_sequence]
  exact (jet_entry _ _).eqTrans (sequence_decode f (lt_of_le_of_lt (Common.le_of_lt_succ hi) hm))

theorem jet_mul_comm (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetMul q F R S N A B ≐ jetMul q F R S N B A := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hm] with [hq,hF] using [subst_productData]
  exact (product_at _ _ _ _ _ _ _ _ _).eqTrans
    ((cauchy_comm _ _ _ _ _ _ _ _ _ hq hF).eqTrans (product_at _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms jet_entry
#print axioms jet_mul_at
#print axioms jet_read
#print axioms jet_mul_comm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
