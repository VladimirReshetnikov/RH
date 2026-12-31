import IPRADerivations.Core.GuardedEquivalence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalizedPrime
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeIdealEntries

/-! # Level conditions on matrices over localizations

For integral matrices the finite residue tests amount to membership
in the localized prime ideal at each prime containing the level. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockSchur (blk subst_blk)
open RationalColumnDenominator (subst_patchQuotient)
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralRepresentation (orderData subst_orderData primeIdealAbove subst_primeIdealAbove)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (algCoords subst_algCoords)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D A X U V : PTm n}

def localizedEntry (p E a h A X : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  Fm.all (primeIdealAbove (s E) (s a) (s h) (s p) (var 0) ⟶
    latticeMem (var 0) (s h) (algCoords (s A) (s a) (s h)) ⟶
    localizedMember (s E) (s h) (algCoords (s X) (s a) (s h)) (var 0))

def localizedEntries (p E a h A X U V : PTm n) :=
  let s := fun t : PTm n => Syn.shift (Syn.shift t)
  Fm.all (lt (var 0) (Syn.shift U) ⟶ Fm.all (lt (var 0) (s V) ⟶
    localizedEntry (s p) (s E) (s a) (s h) (s A) (blk (s X) (var 1) (var 0) (s h))))

ipra_subst localizedEntry [subst_primeIdealAbove,subst_latticeMem,subst_algCoords,subst_localizedMember]
ipra_subst localizedEntries [subst_localizedEntry,subst_blk,subst_up_shift]

theorem idealEntries_iff_localized (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ix : Γ ⊢[PRAAx] integralRect p X (U*h) (V*h)) :
    Γ ⊢[PRAAx] Fm.iff (idealEntries p E a h A X U V) (localizedEntries p E a h A X U V) := by
  unfold idealEntries localizedEntries
  refine .iffAll (.iffImpUnder ?_)
  ipra_step [hi] with [hp,ord,ix] using [subst_prime,subst_orderData,subst_integralRect,
    subst_idealEntry,subst_localizedEntry,subst_blk,subst_up_shift]
  refine .iffAll (.iffImpUnder ?_)
  ipra_step [hj] with [hp,ord,ix,hi] using [subst_prime,subst_orderData,subst_integralRect,
    subst_idealEntry,subst_localizedEntry,subst_blk]
  have iy := integralRect_matMul _ _ _ _ _ _ hp (integralRect_blk ix hi hj)
    (integral_of_integer hp ord.andE₂.andE₂.andE₁)
  unfold idealEntry localizedEntry
  refine .iffAll (.iffImpUnder (.iffImpUnder ?_))
  ipra_step [k,_ak] with [hp,ord,iy] using [subst_prime,subst_orderData,subst_integralRect,
    subst_primeIdealAbove,subst_latticeMem,subst_localizedMember,subst_patchQuotient,
    subst_matMul,subst_algCoords,subst_blk]
  exact (localizedMember_iff hp ord iy k).iffSymm

#print axioms subst_localizedEntries
#print axioms idealEntries_iff_localized

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
