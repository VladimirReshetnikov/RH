import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeCoordinates

/-! # Reduction modulo the primes containing an order element

The generator A is integral. The entry X can have denominators
prime to p. Evaluate each on the unit and take an integral lift
of the entry modulo p before testing ideal membership. -/

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalColumnDenominator (patchQuotient subst_patchQuotient)
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer)
open RationalIntegralRepresentation (orderData subst_orderData residuePlace subst_residuePlace
  idealKernel subst_idealKernel)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (algCoords subst_algCoords inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D A X T : PTm n}

def chosenPrime (p E a h A T : PTm n) :=
  residuePlace E h p T ⋏ latticeMem (idealKernel E (identityMat h) h T p) h (algCoords A a h)

def entryIn (p E a h T X : PTm n) :=
  latticeMem (idealKernel E (identityMat h) h T p) h
    (patchQuotient p one one (algCoords X a h) h one)

def primeEntry (p E a h A X : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  Fm.all (chosenPrime (s p) (s E) (s a) (s h) (s A) (var 0) ⟶
    entryIn (s p) (s E) (s a) (s h) (var 0) (s X))

ipra_subst chosenPrime [subst_residuePlace,subst_latticeMem,subst_idealKernel,subst_identityMat,
  subst_algCoords]
ipra_subst entryIn [subst_latticeMem,subst_idealKernel,subst_identityMat,subst_patchQuotient,
  subst_algCoords]
ipra_subst primeEntry [subst_chosenPrime,subst_entryIn]

theorem primeEntry_at (test : Γ ⊢[PRAAx] primeEntry p E a h A X)
    (w : Γ ⊢[PRAAx] chosenPrime p E a h A T) : Γ ⊢[PRAAx] entryIn p E a h T X := by
  ipra_elim test at T with [w] using [primeEntry,subst_chosenPrime,subst_entryIn]

theorem entry_in (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (w : Γ ⊢[PRAAx] residuePlace E h p T) (rx : Γ ⊢[PRAAx] inRegAlg E a h X)
    (ix : Γ ⊢[PRAAx] integralRect p X h h) :
    Γ ⊢[PRAAx] Fm.iff (vanishes p E h T X h) (entryIn p E a h T X) := by
  have u := integral_of_integer hp ord.andE₂.andE₂.andE₁
  have lift := integer_lift_at hp (le_refl one) (integralRect_matMul _ _ _ _ _ _ hp ix u)
  exact vanishes_iff_member hp ord w rx lift.andE₁ lift.andE₂

theorem prime_entry (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (ia : Γ ⊢[PRAAx] integerRect A h h)
    (rx : Γ ⊢[PRAAx] inRegAlg E a h X) (ix : Γ ⊢[PRAAx] integralRect p X h h) :
    Γ ⊢[PRAAx] Fm.iff (atPrimes p E h A X h) (primeEntry p E a h A X) := by
  refine .iffI ?_ ?_
  · ipra_enter [t] with [hp,ord,ra,ia,rx,ix]
    unfold primeEntry
    ipra_enter [w] with [hp,ord,ra,ia,rx,ix,t] using [subst_prime,subst_orderData,subst_inRegAlg,
      subst_integerRect,subst_integralRect,subst_atPrimes,subst_chosenPrime,subst_entryIn]
    have sel := (vanishes_iff_coords hp ord w.andE₁ ra ia).iffMpr w.andE₂
    exact (entry_in hp ord w.andE₁ rx ix).iffMp (atPrimes_apply t w.andE₁ sel)
  · ipra_enter [t] with [hp,ord,ra,ia,rx,ix]
    unfold atPrimes
    ipra_enter [w,sel] with [hp,ord,ra,ia,rx,ix,t] using [subst_prime,subst_orderData,subst_inRegAlg,
      subst_integerRect,subst_integralRect,subst_primeEntry,subst_residuePlace,subst_vanishes]
    have member := (vanishes_iff_coords hp ord w ra ia).iffMp sel
    exact (entry_in hp ord w rx ix).iffMpr (primeEntry_at t (.andI w member))

#print axioms subst_primeEntry
#print axioms primeEntry_at
#print axioms entry_in
#print axioms prime_entry

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
