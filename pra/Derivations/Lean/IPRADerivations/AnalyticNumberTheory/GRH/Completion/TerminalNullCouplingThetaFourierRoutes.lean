import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSiteResolution
import IPRADerivations.Algebra.FiniteSeries.FourierRoutes

/-! Fourier resolution of network edges at the parameter ideal.

Use one root Z of order H. The dagger column at site u is labelled
by K[u], so the target label must be -p^e K[u] modulo H. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.OppositeResidues (oppositeTable subst_oppositeTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev labelRoutes (p H Q K E T r : PTm n) := residueRouteFamily p H Q K E T r
ipra_subst labelRoutes [subst_residueRouteFamily]

def fourierForms (p I R S Z H Q b m K a : PTm n) :=
  copyMatrix p I Q H (b*m) (fourierTable p I R S Q H Z K a)
ipra_subst fourierForms [subst_copyMatrix,subst_fourierTable]

def fourierWeights (H b m w : PTm n) := copyWeights H (b*m) (constantWeights H w)
ipra_subst fourierWeights [subst_copyWeights,subst_constantWeights]

theorem gram_routes_of_fourier (p I R S Z H Q b m K E T B r a w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I))
    (hH : Γ ⊢[PRAAx] le one H) (root : Γ ⊢[PRAAx] separatedPowers p I R S Z H)
    (perm : Γ ⊢[PRAAx] routes T B Q r) (labels : Γ ⊢[PRAAx] labelRoutes p H Q K E T r)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K) (norm : Γ ⊢[PRAAx] rem (H*w*(a*a)) p ≐ one) :
    Γ ⊢[PRAAx] gramRoutes p I R S Q b m E T r
      (fourierForms p I R S Z H Q b m K a) (fourierWeights H b m w) ((b*m)*H) := by
  have frame := fourier_frame _ _ _ _ _ _ _ _ _ _ hp hI hR hH root inj norm
  have sites := fourier_site_partners _ _ _ _ _ _ _ _ _ _ _ _ a hp hI hR hH root perm labels
  exact gram_routes_of_sites _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)
    perm frame sites

#print axioms gram_routes_of_fourier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
