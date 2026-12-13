import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnCost

/-! In the normal form each occurrence of the coupling indexed by e
is repeated p^j times. Its degree controls the sum e+j, so one
digit cutoff suffices for both indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def couplingDegree (p e j : PTm n) := (pw p e + one)*pw p j
ipra_subst couplingDegree

theorem coupling_degree_split (p e j : PTm n) :
    Γ ⊢[PRAAx] couplingDegree p e j ≐ pw p (e+j) + pw p j := by
  unfold couplingDegree
  refine Prf.eqTrans ?_ (congrAdd (pw_add p e j).eqSymm (.eqRefl _))
  ipra_ring

theorem coupling_degree_double (p e j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (pw p j + pw p j) (couplingDegree p e j) := by
  have h := pw_le_pw_exp (le_trans Common.one_le_two hp.andE₁) (le_add_left j e)
  exact le_congr (.eqRefl _) (coupling_degree_split p e j).eqSymm (add_le_add₂ h (le_refl _))

theorem coupling_degree_lt (p d e j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le (couplingDegree p e j) d) :
    Γ ⊢[PRAAx] lt (e+j) (slotDigits p d) := by
  have bound := le_trans (le_add_right (pw p (e+j)) (pw p j))
    (le_congr (coupling_degree_split p e j) (.eqRefl _) hd)
  ipra_cases (lt_or_le (e+j) (slotDigits p d)) as [ok,bad] with [hp,bound]
  · exact ok
  exact le_lt_absurd _ (le_trans (pw_le_pw_exp (le_trans Common.one_le_two hp.andE₁) bad) bound)
    (slot_small p d hp)

theorem coupling_cutoff (p d e j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le (couplingDegree p e j) d) :
    Γ ⊢[PRAAx] lt e (slotDigits p d) ⋏ lt j (slotDigits p d) := by
  have h := coupling_degree_lt p d e j hp hd
  exact .andI (lt_of_le_of_lt (le_add_right e j) h) (lt_of_le_of_lt (le_add_left j e) h)

#print axioms coupling_degree_split
#print axioms coupling_degree_double
#print axioms coupling_degree_lt
#print axioms coupling_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
