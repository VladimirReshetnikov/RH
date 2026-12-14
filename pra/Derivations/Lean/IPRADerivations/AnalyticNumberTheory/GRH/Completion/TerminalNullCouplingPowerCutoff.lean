import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! Each live coupling contributes at least p^(e+j) to the degree.
Both exponent lists can therefore use the degree itself as a strict cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingKronecker (labelRange)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pair_lt_degree (p d E J L i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le (couplingTotal p E J L) d) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] lt (entry E i + entry J i) d := by
  have bound := le_trans (coupling_term_le p E J L i hi) h
  ipra_rw [coupling_degree_split] at bound
  exact le_trans (Valuation.lt_pw hp.andE₁ _) (le_trans (le_add_right _ _) bound)

theorem power_labels (p d E J L : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le (couplingTotal p E J L) d) :
    Γ ⊢[PRAAx] labelRange J L d := by
  unfold labelRange
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,subst_couplingTotal]
  exact lt_of_le_of_lt (le_add_left _ _) (pair_lt_degree _ _ _ _ _ _ hp h hi)

theorem edge_labels (p d E J L : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le (couplingTotal p E J L) d) :
    Γ ⊢[PRAAx] labelRange E L d := by
  unfold labelRange
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,subst_couplingTotal]
  exact lt_of_le_of_lt (le_add_right _ _) (pair_lt_degree _ _ _ _ _ _ hp h hi)

#print axioms power_labels
#print axioms edge_labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
