import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSiteAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFourierRoutes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NegativePower

/-! Build the partner at every edge by multiplication by the class of −p^e.

Enumerate the sites by their unit labels. Both the forward and the
inverse arrays are computed before any coordinate or word is selected. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Totient (phi)
open TerminalVacuumCyclotomicPrimitiveLabels (label subst_label unit_label below)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open ModularArithmetic (unit_image undo_unit)
open LeanProofs.IPRA.Algebra.FiniteSeries (residueRoute subst_residueRoute)
open ModularArithmetic (negativePower negativeInverse subst_negativePower subst_negativeInverse
  negative_product negative_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def forwardSiteBody : PTm 2 :=
  let a := fstT (var 1)
  let H := sndT a
  siteAction H (negativePower (fstT a) H (entry (sndT (var 1)) (var 0)))

def inverseSiteBody : PTm 2 :=
  let a := fstT (var 1)
  let H := sndT a
  siteAction H (negativeInverse (fstT a) H (entry (sndT (var 1)) (var 0)))

def forwardSites (p H E r : PTm n) := sequence forwardSiteBody r (pairT (pairT p H) E)
ipra_subst forwardSites [subst_sequence]

def inverseSites (p H E r : PTm n) := sequence inverseSiteBody r (pairT (pairT p H) E)
ipra_subst inverseSites [subst_sequence]

theorem forward_site_at (p H E r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (forwardSites p H E r) i ≐ siteAction H (negativePower p H (entry E i)) := by
  refine (sequence_decode forwardSiteBody hi).eqTrans ?_
  ipra_eval [forwardSiteBody,subst_siteAction,subst_negativePower,subst_entry]

theorem inverse_site_at (p H E r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (inverseSites p H E r) i ≐ siteAction H (negativeInverse p H (entry E i)) := by
  refine (sequence_decode inverseSiteBody hi).eqTrans ?_
  ipra_eval [inverseSiteBody,subst_siteAction,subst_negativeInverse,subst_entry]

theorem partner_permutations (p H E r : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (nd : Γ ⊢[PRAAx] neg (dvd p H)) :
    Γ ⊢[PRAAx] routes (forwardSites p H E r) (inverseSites p H E r) (phi H) r := by
  unfold routes
  ipra_enter [hi] with [hH,hp,nd] using [subst_forwardSites,subst_inverseSites,phi,subst_ap2,Fermat.subst_prime,neg,dvd]
  ipra_scope i sh Δ shifting [p,H,E,r]
  ipra_rw [forward_site_at p' H' E' r' i hi,inverse_site_at p' H' E' r' i hi] using [subst_sitePermutation]
  exact site_action_permutation _ _ _ hH (negative_product p' H' (entry E' i) hH (gcd_prime hp nd))

theorem partner_residue (p H e : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (nd : Γ ⊢[PRAAx] neg (dvd p H)) :
    Γ ⊢[PRAAx] residueRoute p H (phi H) (TerminalVacuumCyclotomicPrimitiveLabels.labels H) e (siteAction H (negativePower p H e)) := by
  unfold residueRoute
  ipra_enter [hi] with [hH,hp,nd] using [subst_siteAction,subst_negativePower,TerminalVacuumCyclotomicPrimitiveLabels.subst_labels,phi,subst_ap2,Fermat.subst_prime,neg,dvd]
  ipra_scope i sh Δ shifting [p,H,e]
  have prod := negative_product p' H' e' hH (gcd_prime hp nd)
  have eq := (site_action_label _ _ _ _ hH prod hi).andE₂
  exact (congrAp2 remF (congrAdd (.eqRefl _) eq) (.eqRefl _)).eqTrans
    (negative_action p' H' e' (label H' i) hH)

theorem partner_labels (p H E r : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (nd : Γ ⊢[PRAAx] neg (dvd p H)) :
    Γ ⊢[PRAAx] labelRoutes p H (phi H) (TerminalVacuumCyclotomicPrimitiveLabels.labels H) E (forwardSites p H E r) r := by
  unfold labelRoutes
  ipra_enter [hi] with [hH,hp,nd] using [subst_forwardSites,TerminalVacuumCyclotomicPrimitiveLabels.subst_labels,phi,subst_ap2,Fermat.subst_prime,neg,dvd]
  ipra_scope i sh Δ shifting [p,H,E,r]
  ipra_rw [forward_site_at p' H' E' r' i hi] using [subst_residueRoute]
  exact partner_residue p' H' (entry E' i) hH hp nd

#print axioms forward_site_at
#print axioms inverse_site_at
#print axioms partner_permutations
#print axioms partner_residue
#print axioms partner_labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
