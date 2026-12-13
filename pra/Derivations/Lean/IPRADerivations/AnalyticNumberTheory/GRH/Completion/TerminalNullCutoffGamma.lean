import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffLink

/-! Build each substituted coupling through the requested degree using
the actual sums and polynomial powers. The order calculation permits
any paired list with zero constant coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (starts subst_starts starts_one coefficient_vanishes power_starts)
open TerminalJetChain (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def noConstants (X h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ entry (entry (Syn.shift X) (var 0)) zero ≐ scalarZero)
ipra_subst noConstants [Syn.subst_shift,Syn.shift_subst]

theorem no_constants_at (X h i : PTm n) (ok : Γ ⊢[PRAAx] noConstants X h) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (entry X i) zero ≐ scalarZero := by
  ipra_elim ok at i with [hi] using [noConstants,subst_entry,subst_scalarZero]

def gammaBody : PTm 2 :=
  RationalFiniteSum.sum linkBody (fstT (var 1)) (pairT (sndT (var 1)) (var 0))

def gammaTable (p e N X Y h : PTm n) :=
  sequence gammaBody (succ N) (pairT h (linkData p e N X Y))
ipra_subst gammaTable

theorem gamma_at (p e N X Y h k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ N)) :
    Γ ⊢[PRAAx] entry (gammaTable p e N X Y h) k ≐
      RationalFiniteSum.sum linkBody h (pairT (linkData p e N X Y) k) := by
  refine (sequence_decode gammaBody hk).eqTrans ?_
  ipra_eval [gammaBody,RationalFiniteSum.subst_sum]

theorem gamma_starts (p e N X Y h : PTm n)
    (hx : Γ ⊢[PRAAx] noConstants X h) (hy : Γ ⊢[PRAAx] noConstants Y h) :
    Γ ⊢[PRAAx] starts (gammaTable p e N X Y h) (succ N) (pw p e + one) := by
  unfold starts
  ipra_enter [hk,low] with [hx,hy] using [subst_gammaTable,subst_noConstants,subst_scalarZero]
  refine (gamma_at _ _ _ _ _ _ _ hk).eqTrans (sum_of_zero _ _ _ ?_)
  ipra_enter [hi] with [low,hx,hy] using [subst_noConstants,subst_linkData,subst_scalarZero]
  exact (link_body_at _ _ _ _ _ _ _).eqTrans
    (link_zero _ _ _ _ _ _ (no_constants_at _ _ _ hx hi) (no_constants_at _ _ _ hy hi) low)

#print axioms no_constants_at
#print axioms gamma_at
#print axioms gamma_starts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
