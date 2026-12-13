import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffPrefix

/-! Stabilization at both levels of the finite normal form. Appending
coupling powers outside the joint digit bound has no effect through
the input degree budget N. The exponential itself needs only the
indices through floor(k/2) at degree k. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open TerminalJetExponential (series subst_series)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normal_series_cutoff (p D I W N A E J B m t k r H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E (m+t))
    (high : Γ ⊢[PRAAx] aboveCutoff p N E J m t) (hk : Γ ⊢[PRAAx] lt (quo k two) H) :
    Γ ⊢[PRAAx] series p D I W (xiTable p N A J B (m+t)) N k r H ≐
      series p D I W (xiTable p N A J B m) N k r (succ (quo k two)) := by
  refine (high_series_stable _ _ _ _ _ _ _ _ _ _
    (xi_starts _ _ _ _ _ _ _ hp ha) Common.one_le_two hk).eqTrans ?_
  ipra_rw [xi_truncate p N A J B E m t hp ha high] using [subst_series]

theorem chosen_series_cutoff (p D I W N X Q c E U V s F J B m t k r H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] routes U V Q s)
    (hf : Γ ⊢[PRAAx] labelRange F (m+t) s) (hx : Γ ⊢[PRAAx] noConstants X (Q*c))
    (high : Γ ⊢[PRAAx] aboveCutoff p N (chosenExponents E F (m+t)) J m t)
    (hk : Γ ⊢[PRAAx] lt (quo k two) H) :
    Γ ⊢[PRAAx] series p D I W (xiTable p N (chosenGamma p N X Q c E U F (m+t)) J B (m+t)) N k r H ≐
      series p D I W (xiTable p N (chosenGamma p N X Q c E U F m) J B m) N k r (succ (quo k two)) := by
  refine (normal_series_cutoff _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp
    (chosen_inputs p N X Q c E U V s F _ f hf hx) high hk).eqTrans ?_
  ipra_rw [xi_prefix p N X Q c E U F J B m t] using [subst_series]

#print axioms normal_series_cutoff
#print axioms chosen_series_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
