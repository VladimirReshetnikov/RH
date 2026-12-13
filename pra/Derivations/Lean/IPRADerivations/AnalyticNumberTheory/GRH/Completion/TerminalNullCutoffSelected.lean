import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffChoice

/-! Bound the exponential terms using the actual network routes. The
only order hypothesis on the substituted variables is that they have
zero constant coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (starts subst_starts)
open TerminalFillingKronecker (labelRange subst_labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem routed_gamma_starts (p N X Q c E A B r a : PTm n)
    (f : Γ ⊢[PRAAx] routes A B Q r) (ha : Γ ⊢[PRAAx] lt a r)
    (hx : Γ ⊢[PRAAx] noConstants X (Q*c)) :
    Γ ⊢[PRAAx] starts (routedGamma p N X Q c E A a) (succ N) (pw p (entry E a) + one) :=
  gamma_starts _ _ _ _ _ _ hx (routed_constants _ _ _ _ _ (route_at A B Q r a f ha).andE₁ hx)

private theorem label_at (F m r i : PTm n) (hf : Γ ⊢[PRAAx] labelRange F m r)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] lt (entry F i) r := by
  ipra_elim hf at i with [hi] using [labelRange,subst_entry]

theorem chosen_inputs (p N X Q c E A B r F m : PTm n)
    (f : Γ ⊢[PRAAx] routes A B Q r) (hf : Γ ⊢[PRAAx] labelRange F m r)
    (hx : Γ ⊢[PRAAx] noConstants X (Q*c)) :
    Γ ⊢[PRAAx] couplingInputs p N (chosenGamma p N X Q c E A F m) (chosenExponents E F m) m := by
  unfold couplingInputs
  ipra_enter [hi] with [f,hf,hx] using [subst_chosenGamma,subst_chosenExponents,subst_routes,
    subst_labelRange,subst_noConstants,subst_starts]
  ipra_scope i sh Δ shifting [p,N,X,Q,c,E,A,F,m]
  have g := chosen_gamma_at p' N' X' Q' c' E' A' F' m' i hi
  have e := chosen_exponents_at E' F' m' i hi
  ipra_rw [g,e] using [subst_starts]
  exact routed_gamma_starts _ _ _ _ _ _ _ _ _ _ f (label_at _ _ _ _ hf hi) hx

theorem chosen_support (p N X Q c E A B r F J m W k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] routes A B Q r)
    (hf : Γ ⊢[PRAAx] labelRange F m r) (hx : Γ ⊢[PRAAx] noConstants X (Q*c))
    (hk : Γ ⊢[PRAAx] le k d)
    (nz : Γ ⊢[PRAAx] neg (couplingCoeff p N W (chosenGamma p N X Q c E A F m) J m k ≐ scalarZero)) :
    Γ ⊢[PRAAx] le m (quo d two) ⋏ le (repeatedCount p J m) (quo d two) ⋏
      le (couplingCap p N J m) (N + quo d two*N) ⋏ indicesFit p d (chosenExponents E F m) J m :=
  coupling_support _ _ _ _ _ _ _ _ _ hp (chosen_inputs p N X Q c E A B r F m f hf hx) hk nz

#print axioms routed_gamma_starts
#print axioms chosen_inputs
#print axioms chosen_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
