import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeRows

/-! # A signed derivative row of a curve before and after clearing

The comparison at the raw derivative is made at the full
prime-power precision. No factorial is inverted. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawTaylorRow (p k F R S H A i : PTm n) :=
  inst2 readT i H ≐ actionScalar (pw p k) F R S (signedResidue p k (entry A i))
ipra_subst rawTaylorRow [subst_inst2,subst_actionScalar,pw,subst_signedResidue,subst_entry]

def rawTaylorRows (p k F R S H A d : PTm n) :=
  Fm.all (le (var 0) (Syn.shift d) ⟶
    rawTaylorRow (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R)
      (Syn.shift S) (Syn.shift H) (Syn.shift A) (var 0))
ipra_subst rawTaylorRows [subst_rawTaylorRow,Syn.subst_shift,Syn.shift_subst]

theorem taylor_row (p k F R S H A d i : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hi : Γ ⊢[PRAAx] le i d)
    (rows : Γ ⊢[PRAAx] rawTaylorRows p k F R S H A d) :
    let T := sequence readT (succ d) (derivativeRows p k F d H)
    Γ ⊢[PRAAx] entry T i ≐ actionScalar (pw p k) F R S (signedWeight p k i (entry A i)) := by
  have e : Γ ⊢[PRAAx] rawTaylorRow p k F R S H A i := by
    unfold rawTaylorRows at rows
    refine Prf.impE ?_ hi
    ipra_elims rows at [i] using [subst_rawTaylorRow]
  refine (sequence_decode readT (Common.lt_succ_of_le hi)).eqTrans ?_
  refine (readT_row (derivative_row_at _ _ _ _ _ _ hi)).eqTrans ?_
  unfold rawTaylorRow at e
  exact (scalar_right_congr _ _ _ e).eqTrans (scale_mul _ _ _ _ _ hq)

#print axioms taylor_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
