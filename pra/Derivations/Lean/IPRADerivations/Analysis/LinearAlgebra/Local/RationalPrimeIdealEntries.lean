import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeBlockEntries
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeIdealAbove
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealResidueAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockDivisibility

/-! # Testing all prime ideals above p that contain a generator

A divisible entry belongs to every such ideal by reducing the
quotient modulo p. In the reverse direction we only need the
prime ideals arising as kernels of residue multiplications. -/

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 1850000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockSchur (blk subst_blk)
open RationalColumnDenominator (patchQuotient subst_patchQuotient)
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer)
open RationalIntegralRepresentation (orderData subst_orderData primeIdealAbove subst_primeIdealAbove
  prime_ideal_above)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (algCoords subst_algCoords inRegAlg subst_inRegAlg
  blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D A X K U V : PTm n}

def idealEntry (p E a h A X : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  Fm.all (primeIdealAbove (s E) (s a) (s h) (s p) (var 0) ⟶
    latticeMem (var 0) (s h) (algCoords (s A) (s a) (s h)) ⟶
    latticeMem (var 0) (s h) (patchQuotient (s p) one one (algCoords (s X) (s a) (s h)) (s h) one))

def idealEntries (p E a h A X U V : PTm n) :=
  let s := fun t : PTm n => Syn.shift (Syn.shift t)
  Fm.all (lt (var 0) (Syn.shift U) ⟶ Fm.all (lt (var 0) (s V) ⟶
    idealEntry (s p) (s E) (s a) (s h) (s A) (blk (s X) (var 1) (var 0) (s h))))

ipra_subst idealEntry [subst_primeIdealAbove,subst_latticeMem,subst_algCoords,subst_patchQuotient]
ipra_subst idealEntries [subst_idealEntry,subst_blk,subst_up_shift]

theorem idealEntry_at (test : Γ ⊢[PRAAx] idealEntry p E a h A X)
    (k : Γ ⊢[PRAAx] primeIdealAbove E a h p K) (ak : Γ ⊢[PRAAx] latticeMem K h (algCoords A a h)) :
    Γ ⊢[PRAAx] latticeMem K h (patchQuotient p one one (algCoords X a h) h one) := by
  ipra_elim test at K with [k,ak] using [idealEntry,subst_primeIdealAbove,
    subst_latticeMem,subst_algCoords,subst_patchQuotient]

theorem idealEntries_at {i j : PTm n} (f : Γ ⊢[PRAAx] idealEntries p E a h A X U V)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] idealEntry p E a h A (blk X i j h) := by
  ipra_elim f at i with [hi] using [idealEntries,subst_idealEntry,subst_blk,subst_up_shift]
    at j with [hj] using [subst_idealEntry,subst_blk]

theorem primeEntries_of_ideals (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (t : Γ ⊢[PRAAx] idealEntries p E a h A X U V) :
    Γ ⊢[PRAAx] primeEntries p E a h A X U V := by
  unfold primeEntries
  ipra_enter [hi,hj] with [hp,ord,t] using [subst_prime,subst_orderData,subst_idealEntries,
    subst_primeEntry,subst_blk]
  have e := idealEntries_at t hi hj
  unfold primeEntry
  ipra_enter [w] with [hp,ord,e] using [subst_prime,subst_orderData,subst_idealEntry,
    subst_chosenPrime,subst_entryIn,subst_blk]
  exact idealEntry_at e (prime_ideal_above ord (le_trans Common.one_le_two hp.andE₁) w.andE₁) w.andE₂

theorem idealEntry_of_divides (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (ia : Γ ⊢[PRAAx] integerRect A h h)
    (ix : Γ ⊢[PRAAx] integralRect p X h h)
    (d : Γ ⊢[PRAAx] leftDivides p A X h h) :
    Γ ⊢[PRAAx] idealEntry p E a h A X := by
  have u := integral_of_integer hp ord.andE₂.andE₂.andE₁
  have v := divides_value hp u d
  have lift := integer_lift_at hp (le_refl one) (integralRect_matMul _ _ _ _ _ _ hp ix u)
  dsimp only at lift
  unfold leftDivides at v
  ipra_obtain ⟨iy,e⟩ := v with [hp,ord,ra,ia,lift] using [subst_prime,subst_orderData,
    subst_inRegAlg,subst_integerRect,subst_integralRect,subst_matEq,subst_algCoords,
    subst_matMul,subst_modAt,subst_patchQuotient,subst_idealEntry]
  unfold idealEntry
  ipra_enter [k,ak] with [hp,ord,ra,ia,lift,iy,e] using [subst_prime,subst_orderData,
    subst_inRegAlg,subst_integerRect,subst_integralRect,subst_matEq,subst_algCoords,
    subst_matMul,subst_modAt,subst_patchQuotient,subst_latticeMem,subst_primeIdealAbove]
  exact ideal_residue_action hp ord k.andE₁ k.andE₂.andE₁ ra ia ak iy lift.andE₁
    (transAt hp (eqAt hp (matEq_symm e)) lift.andE₂)

theorem idealEntries_of_divides (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (ia : Γ ⊢[PRAAx] integerRect A h h)
    (ix : Γ ⊢[PRAAx] integralRect p X (U*h) (V*h))
    (d : Γ ⊢[PRAAx] leftDivides p (blockMetric A U h) X (U*h) (V*h)) :
    Γ ⊢[PRAAx] idealEntries p E a h A X U V := by
  unfold idealEntries
  ipra_enter [hi,hj] with [hp,ord,ra,ia,ix,d] using [subst_prime,subst_orderData,
    subst_inRegAlg,subst_integerRect,subst_integralRect,subst_leftDivides,
    subst_blockMetric,subst_idealEntry,subst_blk]
  exact idealEntry_of_divides hp ord ra ia (integralRect_blk ix hi hj) (divides_block d hi hj)

#print axioms subst_idealEntries
#print axioms idealEntry_at
#print axioms idealEntries_at
#print axioms primeEntries_of_ideals
#print axioms idealEntry_of_divides
#print axioms idealEntries_of_divides

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
