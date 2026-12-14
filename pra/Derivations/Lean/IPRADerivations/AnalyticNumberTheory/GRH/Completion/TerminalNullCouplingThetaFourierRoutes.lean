import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSiteResolution
import IPRADerivations.Algebra.FiniteSeries.FourierFrame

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

def labelRoutes (p H Q K E T r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    residueRoute (Syn.shift p) (Syn.shift H) (Syn.shift Q) (Syn.shift K)
      (entry (Syn.shift E) (var 0)) (entry (Syn.shift T) (var 0)))
ipra_subst labelRoutes [subst_residueRoute,subst_entry,Syn.subst_shift,Syn.shift_subst]

private theorem site_map_range (T B Q : PTm n) (perm : Γ ⊢[PRAAx] siteMap T B Q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶ lt (entry (Syn.shift T) (var 0)) (Syn.shift Q)) := by
  ipra_enter [hu] with [perm] using [subst_siteMap]
  exact (site_map_at _ _ _ _ perm hu).andE₁

theorem fourier_site_partners (p I R S Z H Q K E T B r a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I))
    (hH : Γ ⊢[PRAAx] le one H) (root : Γ ⊢[PRAAx] separatedPowers p I R S Z H)
    (perm : Γ ⊢[PRAAx] routes T B Q r) (labels : Γ ⊢[PRAAx] labelRoutes p H Q K E T r) :
    Γ ⊢[PRAAx] sitePartners p I R S Q (fourierTable p I R S Q H Z K a)
      (fourierTable p I R S Q H Z (oppositeTable H Q K) a) H E T r := by
  unfold sitePartners
  unfold labelRoutes at labels
  ipra_enter [hi] with [hp,hI,hR,hH,root,perm] using [subst_prime,pw,subst_separatedPowers,
    subst_routes,subst_fourierTable,subst_oppositeTable]
  have edge := (route_at _ _ _ _ _ perm hi).andE₁
  exact fourier_columns _ _ _ _ _ _ _ _ _ _ _ hp hI hR hH root (site_map_range _ _ _ edge)
    (labels.allOpen.wk.impE hi)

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

#print axioms fourier_site_partners
#print axioms gram_routes_of_fourier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
