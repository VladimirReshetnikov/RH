import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSelected
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffBounds

/-! A live coefficient bounds the sum of all selected coupling orders. Each selected power then fits strictly below the working degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open RationalGaussianEmbedding (scalarZero)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem chosen_power_lt (p d E A J L i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le (couplingTotal p (chosenExponents E A L) J L) d)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] lt (pw p (entry E (entry A i))) d := by
  have h := le_trans (coupling_term_le p _ J L i hi) hd
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) (entry J i)
  ipra_rw [chosen_exponents_at E A L i hi] at h using [subst_couplingDegree]
  refine le_trans ?_ h
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (pw p (entry E (entry A i)) + one) pos)

theorem chosen_total_le (p N X Q c E A B r F J m W k d : PTm n)
    (f : Γ ⊢[PRAAx] routes A B Q r) (hf : Γ ⊢[PRAAx] labelRange F m r)
    (hx : Γ ⊢[PRAAx] noConstants X (Q*c)) (hk : Γ ⊢[PRAAx] le k d)
    (nz : Γ ⊢[PRAAx] neg (couplingCoeff p N W (chosenGamma p N X Q c E A F m) J m k ≐ scalarZero)) :
    Γ ⊢[PRAAx] le (couplingTotal p (chosenExponents E F m) J m) d :=
  le_trans (coupling_index_le _ _ _ _ _ _ _ _ (chosen_inputs p N X Q c E A B r F m f hf hx) nz) hk

#print axioms chosen_power_lt
#print axioms chosen_total_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
