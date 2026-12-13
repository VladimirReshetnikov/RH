import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullScaleSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullScaleLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleSchur

/-! Scale the Schur product inside a single replay. Both sides use the
same packet, determinant factors and directions at precision K+1.
The extra factor of p can therefore be removed from the detection
test without comparing two different replays. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

theorem schur_scale_at (K b u T l : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    Γ ⊢[PRAAx] entry (a.schurSum K b (a.weights K (succ u) T)) l ≐
      rem (a.p * entry (a.schurSum K b (a.weights K u T)) l) (pw a.p (succ K)) :=
  lift_scale_right_at a.p a.degree a.S K (a.commonFactor K b) _ _ a.p l hp (a.positive hp) hl
    (tuple_sum_shift a.p a.degree a.S K a.Q (padded a.Q a.base a.records T) (a.factors K) a.words u hp)

theorem schur_scale (K b u T l : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    Γ ⊢[PRAAx] rem (entry (a.schurSum K b (a.weights K (succ u) T)) l) (pw a.p (succ K)) ≐
      rem (a.p * entry (a.schurSum K b (a.weights K u T)) l) (pw a.p (succ K)) :=
  rem_eq_of_eq_rem (Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) _))
    (a.schur_scale_at K b u T l hp hl)

#print axioms schur_scale_at
#print axioms schur_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
