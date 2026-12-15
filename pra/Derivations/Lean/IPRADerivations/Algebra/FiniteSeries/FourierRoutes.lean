import IPRADerivations.Algebra.FiniteSeries.FourierFrame
import IPRADerivations.Foundations.PermutationTables

/-! # Simultaneous matching of Fourier columns along a family of permutations

The residue congruence for each pair of labels determines the
Frobenius partner in the frame with opposite labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.PermutationTables
open LeanProofs.IPRA.Foundations.OppositeResidues (oppositeTable subst_oppositeTable)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueRouteFamily (p H Q K E T r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    residueRoute (Syn.shift p) (Syn.shift H) (Syn.shift Q) (Syn.shift K)
      (entry (Syn.shift E) (var 0)) (entry (Syn.shift T) (var 0)))
ipra_subst residueRouteFamily [subst_residueRoute,subst_entry,Syn.subst_shift,Syn.shift_subst]

variable [Coefficients]

def columnPartnerFamily (p I R S Q M Y H E T r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    columnPartners (Syn.shift p) (Syn.shift I) (Syn.shift R) (Syn.shift S) (Syn.shift Q)
      (Syn.shift M) (Syn.shift Y) (entry (Syn.shift E) (var 0)) (Syn.shift H) (entry (Syn.shift T) (var 0)))
omit [Coefficients] in
ipra_subst columnPartnerFamily [subst_columnPartners,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem fourier_site_partners [ModularCoefficients] (p I R S Z H Q K E T B r a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I))
    (hH : Γ ⊢[PRAAx] le one H) (root : Γ ⊢[PRAAx] separatedPowers p I R S Z H)
    (perm : Γ ⊢[PRAAx] routes T B Q r) (labels : Γ ⊢[PRAAx] residueRouteFamily p H Q K E T r) :
    Γ ⊢[PRAAx] columnPartnerFamily p I R S Q (fourierTable p I R S Q H Z K a)
      (fourierTable p I R S Q H Z (oppositeTable H Q K) a) H E T r := by
  unfold columnPartnerFamily
  unfold residueRouteFamily at labels
  ipra_enter [hi] with [hp,hI,hR,hH,root,perm] using [subst_prime,pw,subst_separatedPowers,
    subst_routes,subst_fourierTable,subst_oppositeTable]
  have edge := (route_at _ _ _ _ _ perm hi).andE₁
  exact fourier_columns _ _ _ _ _ _ _ _ _ _ _ hp hI hR hH root (site_map_range _ _ _ edge)
    (labels.allOpen.wk.impE hi)

#print axioms fourier_site_partners

end LeanProofs.IPRA.Algebra.FiniteSeries
