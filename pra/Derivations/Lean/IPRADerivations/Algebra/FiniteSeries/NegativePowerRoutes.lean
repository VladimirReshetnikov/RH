import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitPermutation
import IPRADerivations.Algebra.FiniteSeries.FourierRoutes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NegativePower

/-! Multiplication by −p^e on the reduced residues modulo H.

For any list of exponents, compute the permutations and their inverses
and verify the residue congruences for the corresponding Fourier columns. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open LeanProofs.IPRA.Foundations.PermutationTables
open Totient (phi totBody)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open ModularArithmetic (unit_image undo_unit)
open LeanProofs.IPRA.Algebra.FiniteSeries (residueRoute subst_residueRoute residueRouteFamily distinctResidue distinctResidues subst_distinctResidue)
open ModularArithmetic (negativePower negativeInverse subst_negativePower subst_negativeInverse
  negative_product negative_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem residue_label (H i : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hi : Γ ⊢[PRAAx] lt i (phi H)) :
    Γ ⊢[PRAAx] rem (entry (labels H) i) H ≐ label H i :=
  (Division.div_mod_of_lt (Common.pos_of_one_le hH) (below H i hi)).andE₂

theorem distinct_labels (H : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] distinctResidues H (phi H) (labels H) := by
  unfold distinctResidues
  ipra_enter [hi] with [hH] using [subst_distinctResidue,subst_labels,phi]
  unfold distinctResidue
  ipra_enter [hj,ne,same] with [hH,hi] using [subst_labels,subst_entry,phi,neg,rem]
  have e := (residue_label _ _ hH hi).eqSymm.eqTrans (same.eqTrans (residue_label _ _ hH hj))
  exact ne.impE ((rank_label _ _ hH hi).eqSymm.eqTrans
    ((congrAp2 (sumF (sgB totBody)) e (.eqRefl _)).eqTrans (rank_label _ _ hH hj)))

def forwardBody : PTm 2 :=
  let a := fstT (var 1)
  let H := sndT a
  unitAction H (negativePower (fstT a) H (entry (sndT (var 1)) (var 0)))

def inverseBody : PTm 2 :=
  let a := fstT (var 1)
  let H := sndT a
  unitAction H (negativeInverse (fstT a) H (entry (sndT (var 1)) (var 0)))

def forwardTable (p H E r : PTm n) := sequence forwardBody r (pairT (pairT p H) E)
ipra_subst forwardTable [subst_sequence]

def inverseTable (p H E r : PTm n) := sequence inverseBody r (pairT (pairT p H) E)
ipra_subst inverseTable [subst_sequence]

theorem forward_at (p H E r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (forwardTable p H E r) i ≐ unitAction H (negativePower p H (entry E i)) := by
  refine (sequence_decode forwardBody hi).eqTrans ?_
  ipra_eval [forwardBody,subst_unitAction,subst_negativePower,subst_entry]

theorem inverse_at (p H E r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (inverseTable p H E r) i ≐ unitAction H (negativeInverse p H (entry E i)) := by
  refine (sequence_decode inverseBody hi).eqTrans ?_
  ipra_eval [inverseBody,subst_unitAction,subst_negativeInverse,subst_entry]

theorem partner_permutations (p H E r : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (nd : Γ ⊢[PRAAx] neg (dvd p H)) :
    Γ ⊢[PRAAx] routes (forwardTable p H E r) (inverseTable p H E r) (phi H) r := by
  unfold routes
  ipra_enter [hi] with [hH,hp,nd] using [subst_forwardTable,subst_inverseTable,phi,subst_ap2,Fermat.subst_prime,neg,dvd]
  ipra_scope i sh Δ shifting [p,H,E,r]
  ipra_rw [forward_at p' H' E' r' i hi,inverse_at p' H' E' r' i hi] using [subst_sitePermutation]
  exact unit_action_permutation _ _ _ hH (negative_product p' H' (entry E' i) hH (gcd_prime hp nd))

theorem partner_residue (p H e : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (nd : Γ ⊢[PRAAx] neg (dvd p H)) :
    Γ ⊢[PRAAx] residueRoute p H (phi H) (labels H) e (unitAction H (negativePower p H e)) := by
  unfold residueRoute
  ipra_enter [hi] with [hH,hp,nd] using [subst_unitAction,subst_negativePower,subst_labels,phi,subst_ap2,Fermat.subst_prime,neg,dvd]
  ipra_scope i sh Δ shifting [p,H,e]
  have prod := negative_product p' H' e' hH (gcd_prime hp nd)
  have eq := (unit_action_label _ _ _ _ hH prod hi).andE₂
  exact (congrAp2 remF (congrAdd (.eqRefl _) eq) (.eqRefl _)).eqTrans
    (negative_action p' H' e' (label H' i) hH)

theorem partner_labels (p H E r : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (nd : Γ ⊢[PRAAx] neg (dvd p H)) :
    Γ ⊢[PRAAx] residueRouteFamily p H (phi H) (labels H) E (forwardTable p H E r) r := by
  unfold residueRouteFamily
  ipra_enter [hi] with [hH,hp,nd] using [subst_forwardTable,subst_labels,phi,subst_ap2,Fermat.subst_prime,neg,dvd]
  ipra_scope i sh Δ shifting [p,H,E,r]
  ipra_rw [forward_at p' H' E' r' i hi] using [subst_residueRoute]
  exact partner_residue p' H' (entry E' i) hH hp nd

#print axioms distinct_labels
#print axioms forward_at
#print axioms inverse_at
#print axioms partner_permutations
#print axioms partner_residue
#print axioms partner_labels

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
