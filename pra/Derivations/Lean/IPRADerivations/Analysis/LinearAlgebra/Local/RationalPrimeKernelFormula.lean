import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBorderValuation

/-! # Prime ideals of the order represented by residue annihilators

A nonzero residue T represents the kernel of multiplication by T
modulo p. The cancellation test states primality on all pairs of
integral columns. Searching the multiples of a nonzero Z for a
minimum kernel index produces such a T. -/

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBorderScale (border subst_border)
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (readRect readRect_integer)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalMatrixValuation (bound border_iff_bound)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D Z T : PTm n}

def primeTest (E h p T X Y : PTm n) :=
  let K := idealKernel E (identityMat h) h T p
  integerRect X h one ⟶ integerRect Y h one ⟶ neg (latticeMem K h X) ⟶
    latticeMem K h (algMul E h X Y) ⟶ latticeMem K h Y

ipra_subst primeTest [subst_idealKernel,subst_identityMat,subst_integerRect,subst_latticeMem,
  subst_algMul]

def residuePlace (E h p T : PTm n) :=
  let s := fun t : PTm n => Syn.shift (Syn.shift t)
  integerRect T h one ⋏ neg (latticeMem (border p h) h T) ⋏
    Fm.all (Fm.all (primeTest (s E) (s h) (s p) (s T) (var 1) (var 0)))

ipra_subst residuePlace [subst_integerRect,subst_latticeMem,subst_border,subst_primeTest]

theorem minimum_place (ord : Γ ⊢[PRAAx] orderData E a h D) (hp : Γ ⊢[PRAAx] le one p)
    (iz : Γ ⊢[PRAAx] integerRect Z h one) (nz : Γ ⊢[PRAAx] neg (latticeMem (border p h) h Z)) :
    Γ ⊢[PRAAx] residuePlace E h p (residueMinimum E a h p Z) := by
  have m := residue_minimum ord hp iz nz
  refine .andI m.andE₁ (.andI m.andE₂ ?_)
  ipra_enter [] with [ord,hp,iz,nz] using [subst_primeTest,subst_residueMinimum,
    subst_orderData,subst_integerRect,subst_latticeMem,subst_border]
  unfold primeTest
  ipra_enter [ix,iy,out,hit] with [ord,hp,iz,nz]
  exact minimum_kernel_prime ord hp iz nz ix iy out hit

theorem prime_multiple (ord : Γ ⊢[PRAAx] orderData E a h D) (hp : Γ ⊢[PRAAx] prime p)
    (iz : Γ ⊢[PRAAx] integerRect Z h one)
    (nz : Γ ⊢[PRAAx] neg (bound p Z h one (ZT.ofNat one))) :
    ∃ U : PTm n, Γ ⊢[PRAAx] integerRect U h one ⋏ residuePlace E h p (algMul E h Z U) := by
  have b := border_iff_bound hp ord.andE₂.andE₂.andE₂.andE₂ iz
  refine ⟨readRect p h one (residueIndex E a h p Z), .andI (readRect_integer _ _ _ _) ?_⟩
  exact minimum_place ord (le_trans Common.one_le_two hp.andE₁) iz
    (.impI (nz.wk.impE (b.wk.iffMp .hyp0)))

#print axioms subst_residuePlace
#print axioms minimum_place
#print axioms prime_multiple

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
