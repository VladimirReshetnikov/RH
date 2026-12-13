import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffList

/-! A live tuple lies inside a finite search box. The two index lists
share the least digit cutoff. Even twice the total number of repeated
couplings fits below the requested degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open private leastExponent from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst slotDigits [leastExponent,Search.mu]

def indicesFit (p d E J m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    lt (entry (Syn.shift E) (var 0)) (slotDigits (Syn.shift p) (Syn.shift d)) ⋏
    lt (entry (Syn.shift J) (var 0)) (slotDigits (Syn.shift p) (Syn.shift d)))
ipra_subst indicesFit [Syn.subst_shift,Syn.shift_subst]

theorem coupling_term_le (p E J m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (couplingDegree p (entry E i) (entry J i)) (couplingTotal p E J m) :=
  le_congr (coupling_body_at _ _ _ _) (.eqRefl _) (term_le_sum couplingBody hi)

theorem coupling_pair_lt (p d E J m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le (couplingTotal p E J m) d) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (entry E i + entry J i) (slotDigits p d) :=
  coupling_degree_lt _ _ _ _ hp (le_trans (coupling_term_le _ _ _ _ _ hi) hd)

theorem coupling_bounds (p d E J m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le (couplingTotal p E J m) d) :
    Γ ⊢[PRAAx] le m d ⋏ le (repeatedCount p J m) d ⋏ indicesFit p d E J m := by
  have dbl := le_trans (repeated_count_double p E J m hp) hd
  have rep := le_trans (le_add_right _ _) dbl
  refine .andI (le_trans (repeated_count_le p J m hp) rep) (.andI rep ?_)
  unfold indicesFit
  ipra_enter [hi] with [hp,hd] using [Fermat.subst_prime,subst_couplingTotal,subst_slotDigits]
  exact coupling_cutoff _ _ _ _ hp (le_trans (coupling_term_le _ _ _ _ _ hi) hd)

theorem coupling_length_double (p d E J m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le (couplingTotal p E J m) d) :
    Γ ⊢[PRAAx] le (m+m) d := by
  have h := repeated_count_le p J m hp
  exact le_trans (add_le_add₂ h h) (le_trans (repeated_count_double _ E _ _ hp) hd)

#print axioms coupling_term_le
#print axioms coupling_pair_lt
#print axioms coupling_bounds
#print axioms coupling_length_double

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
