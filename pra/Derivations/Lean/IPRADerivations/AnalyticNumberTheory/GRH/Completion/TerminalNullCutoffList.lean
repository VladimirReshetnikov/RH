import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffDegree

/-! Sum the lower orders of the selected factors. The repeated count
records the number of individual couplings after expanding each
power, whereas m is the index of the exponential summand. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repeatedBody : PTm 2 :=
  pw (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def repeatedCount (p J m : PTm n) := ap2 (sumF repeatedBody) m (pairT p J)
ipra_subst repeatedCount

def couplingBody : PTm 2 :=
  let v := sndT (var 1)
  couplingDegree (fstT (var 1)) (entry (fstT v) (var 0)) (entry (sndT v) (var 0))

def couplingTotal (p E J m : PTm n) := ap2 (sumF couplingBody) m (pairT p (pairT E J))
ipra_subst couplingTotal

theorem repeated_body_at (p J i : PTm n) :
    Γ ⊢[PRAAx] inst2 repeatedBody i (pairT p J) ≐ pw p (entry J i) := by
  ipra_eval [repeatedBody,subst_entry]

theorem coupling_body_at (p E J i : PTm n) :
    Γ ⊢[PRAAx] inst2 couplingBody i (pairT p (pairT E J)) ≐
      couplingDegree p (entry E i) (entry J i) := by
  ipra_eval [couplingBody,subst_couplingDegree,subst_entry]

theorem coupling_total_succ (p E J m : PTm n) :
    Γ ⊢[PRAAx] couplingTotal p E J (succ m) ≐
      couplingTotal p E J m + couplingDegree p (entry E m) (entry J m) :=
  (sum_succ _ _ _).eqTrans (congrAdd (.eqRefl _) (coupling_body_at _ _ _ _))

theorem repeated_count_le (p J m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le m (repeatedCount p J m) := by
  apply le_sum_of_one_le repeatedBody
  ipra_enter [_hi] with [hp] using [Fermat.subst_prime]
  exact le_congr (.eqRefl _) (repeated_body_at _ _ _).eqSymm
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)

theorem repeated_count_double (p E J m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (repeatedCount p J m + repeatedCount p J m) (couplingTotal p E J m) := by
  refine le_congr (sum_add repeatedBody repeatedBody m (pairT p J)) (.eqRefl _)
    (sum_le_params _ couplingBody _ _ m ?_)
  ipra_enter [_hi] with [hp] using [Fermat.subst_prime]
  rw [inst2_addBody]
  ipra_rw [repeated_body_at,coupling_body_at]
  exact coupling_degree_double _ _ _ hp

#print axioms repeated_body_at
#print axioms coupling_body_at
#print axioms coupling_total_succ
#print axioms repeated_count_le
#print axioms repeated_count_double

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
