import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFibre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFamilyEval

/-! Store a complete coupling polynomial with one term for every site, row and potential output label. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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

def coupledSeries (p F S H M d N Q b m T k : PTm n) :=
  flatten fibreBody (Q*b) (pw (succ d) N) (fibreInput p F S H M d N b m T k)
ipra_subst coupledSeries [subst_flatten,subst_fibreInput]

theorem coupled_count (p F S H M d N Q b m T k : PTm n) :
    Γ ⊢[PRAAx] count (coupledSeries p F S H M d N Q b m T k) ≐ (Q*b)*pw (succ d) N :=
  (flatten_count _ _ _ _).eqTrans (mul_comm _ _)

theorem fibre_width (p F S H M d N Q b m T k : PTm n) :
    Γ ⊢[PRAAx] familyWidth fibreBody (Q*b) (pw (succ d) N) (fibreInput p F S H M d N b m T k) := by
  unfold familyWidth
  ipra_enter [_hi] using [subst_fibreInput]
  exact (congrFst (fibre_at _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans (paired_count _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem coupled_term (p F S H M d N Q b m T k s r j : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N)) :
    Γ ⊢[PRAAx] term (coupledSeries p F S H M d N Q b m T k) ((s*b+r)*pw (succ d) N+j) ≐
      term (pairedSeries p F S H M d N b m s (entry T s) r k) j :=
  (flatten_term _ _ _ _ _ _ (Order.mul_add_lt_mul hs hr) hj).eqTrans
    (entry_congr (congrSnd (fibre_row _ _ _ _ _ _ _ _ _ _ _ _ _ hr)) (.eqRefl _))

#print axioms coupled_count
#print axioms fibre_width
#print axioms coupled_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
