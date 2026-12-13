import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedGamma

/-! Apply the reduced test at the selected edge of the given network. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open TerminalFillingKronecker (labelRange)
open private label_at from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSelected
variable {n : ℕ} {Γ : List (Fm PTm n)}

def routedColumns (p N X Q c E A F b k : PTm n) :=
  pureColumns p (entry E (entry F b)) N X (routedSeries X Q c (entry A (entry F b))) (Q*c) k
ipra_subst routedColumns

theorem chosen_clears (p N X Q c E A B r F m b k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] routes A B Q r)
    (hf : Γ ⊢[PRAAx] labelRange F m r) (hx : Γ ⊢[PRAAx] integralVariables p N X (Q*c))
    (hb : Γ ⊢[PRAAx] lt b m) (hk : Γ ⊢[PRAAx] lt k (succ N))
    (pure : Γ ⊢[PRAAx] routedColumns p N X Q c E A F b k) :
    Γ ⊢[PRAAx] clears p one (tableItem (chosenGamma p N X Q c E A F m) b k) := by
  have t := (route_at _ _ _ _ _ f (label_at _ _ _ _ hf hb)).andE₁
  have y := routed_integral_variables _ _ _ _ _ _ _ t hx
  unfold tableItem
  ipra_rw [chosen_gamma_at p N X Q c E A F m b hb] using [subst_clears,subst_entry]
  exact gamma_clears _ _ _ _ _ _ _ hp hx y hk pure

#print axioms chosen_clears

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
