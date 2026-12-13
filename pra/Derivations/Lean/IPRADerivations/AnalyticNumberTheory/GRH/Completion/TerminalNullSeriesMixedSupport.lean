import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedMissing

/-! In a sparse substitution check only the original variable support.
No partner is required at the endpoints or before the leading power. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPolynomialProductGaussianEmbedding (contribution_inside)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside)
open TerminalJetExponential (starts_one starts_at power_starts multiply_zero_left multiply_zero_right)
open GaussianRationalFubini (column_body_at column_entry)
open Primes (prime)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def noPartner (p e X h k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ le (pw (Syn.shift p) (Syn.shift e)) (var 0) ⟶
    dvd (pw (Syn.shift p) (Syn.shift e)) (var 0) ⟶
      absentDegree (Syn.shift X) (Syn.shift h) (monus (Syn.shift k) (var 0)))
ipra_subst noPartner [Syn.subst_shift,Syn.shift_subst]

theorem no_partner_at (p e X h k d : PTm n) (a : Γ ⊢[PRAAx] noPartner p e X h k)
    (hx : Γ ⊢[PRAAx] noConstants X h)
    (low : Γ ⊢[PRAAx] le (pw p e) d) (dvd' : Γ ⊢[PRAAx] dvd (pw p e) d) :
    Γ ⊢[PRAAx] absentDegree X h (monus k d) := by
  ipra_cases (lt_or_le d k) as [t,hk] with [a,hx,low,dvd']
  · ipra_elim a at d with [t,low,dvd'] using [noPartner,subst_absentDegree]
  have z : _ ⊢[PRAAx] monus k d ≐ zero := hk
  ipra_rw [z] using [subst_absentDegree]
  unfold absentDegree
  ipra_enter [hi] with [hx] using [subst_noConstants,subst_scalarZero,subst_entry]
  exact no_constants_at _ _ _ hx hi

theorem pure_of_no_partner (p e N X Q c P B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] siteMap P B Q)
    (hx : Γ ⊢[PRAAx] noConstants X (Q*c)) (hk : Γ ⊢[PRAAx] le k N)
    (a : Γ ⊢[PRAAx] noPartner p e X (Q*c) k) :
    Γ ⊢[PRAAx] pureColumns p e N X (routedSeries X Q c P) (Q*c) k := by
  unfold pureColumns
  ipra_enter [hd,mul] with [hp,f,hx,hk,a] using [subst_siteMap,subst_noConstants,subst_routedSeries,
    subst_noPartner,Fermat.subst_prime,subst_clears,subst_degreeColumn]
  refine missing_column _ _ _ _ _ _ _ _ hp hx hk (Common.le_of_lt_succ hd) ?_
  ipra_cases (lt_or_le (var 0) (pw (Syn.shift p) (Syn.shift e))) as [t,b] with [hx,f,a,mul]
  · exact .orI₁ t
  exact .orI₂ (routed_absent _ _ _ _ _ _ f (no_partner_at _ _ _ _ _ _ a hx b mul))

#print axioms no_partner_at
#print axioms pure_of_no_partner

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
