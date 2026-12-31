import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalizedDenominator

/-! # The prime ideal test after localization

For a p-integral X, its integral representative modulo p lies in K
exactly when some integral multiplier outside K sends X into K.
This uses primeness of K and works at ramified primes. -/

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalColumnDenominator (patchFactor patchQuotient subst_patchQuotient)
open RationalCosetCode (latticeMem subst_latticeMem latticeMem_congr)
open RationalIntegralBlocks (integerRect subst_integerRect integer_regular integral_of_integer)
open RationalIntegralRepresentation (orderData subst_orderData primeIdealAbove subst_primeIdealAbove
  primeIdealTest subst_primeIdealTest member_of_residue integer_product)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D X K b Z : PTm n}

def localizedMember (E h X K : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  Fm.ex (clearsAt (s E) (s h) (s X) (s K) (var 0) ⋏
    latticeMem (s K) (s h) (algMul (s E) (s h) (var 0) (s X)))

ipra_subst localizedMember [subst_clearsAt,subst_latticeMem,subst_algMul]

theorem primeIdeal_cancel (k : Γ ⊢[PRAAx] primeIdealAbove E a h p K)
    (ib : Γ ⊢[PRAAx] integerRect b h one) (iz : Γ ⊢[PRAAx] integerRect Z h one)
    (out : Γ ⊢[PRAAx] neg (latticeMem K h b))
    (mem : Γ ⊢[PRAAx] latticeMem K h (algMul E h b Z)) : Γ ⊢[PRAAx] latticeMem K h Z := by
  have test := k.andE₂.andE₂.andE₂
  have c : Γ ⊢[PRAAx] primeIdealTest E h K b Z := by
    ipra_elim test at b using [subst_primeIdealTest,subst_up_shift] at Z using [subst_primeIdealTest]
  exact (((c.impE ib).impE iz).impE out).impE mem

theorem localizedMember_of_residue (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (ix : Γ ⊢[PRAAx] integralRect p X h one)
    (k : Γ ⊢[PRAAx] primeIdealAbove E a h p K)
    (mem : Γ ⊢[PRAAx] latticeMem K h (patchQuotient p one one X h one)) :
    Γ ⊢[PRAAx] localizedMember E h X K := by
  have f := local_denominator hp ord ix k
  have full := k.andE₁
  have lift := integer_lift_at hp (le_refl one) ix
  unfold localizedMember
  ipra_witness (scaleMat (natCode (patchFactor p one one X h one)) a h one) using
    [subst_clearsAt,subst_latticeMem,subst_algMul]
  exact .andI f.andE₁ (latticeMem_congr full.andE₁ full.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    lift.andE₁ f.andE₁.andE₂.andE₂ (matEq_symm f.andE₂) mem)

theorem residue_of_localizedMember (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (ix : Γ ⊢[PRAAx] integralRect p X h one)
    (k : Γ ⊢[PRAAx] primeIdealAbove E a h p K) (hit : Γ ⊢[PRAAx] localizedMember E h X K) :
    Γ ⊢[PRAAx] latticeMem K h (patchQuotient p one one X h one) := by
  unfold localizedMember at hit
  ipra_obtain ⟨cl,mem⟩ := hit with [hp,ord,ix,k] using [subst_prime,subst_orderData,
    subst_integralRect,subst_primeIdealAbove,subst_clearsAt,subst_latticeMem,subst_algMul,
    subst_patchQuotient]
  have lift := integer_lift_at hp (le_refl one) ix
  have base := ord.andE₂.andE₁
  have prod := integer_product base cl.andE₁ lift.andE₁
  have diff := leftAt hp (integral_of_integer hp (integer_regular base cl.andE₁)) lift.andE₂
  exact primeIdeal_cancel k cl.andE₁ lift.andE₁ cl.andE₂.andE₁ (member_of_residue ord k.andE₁
    (le_trans Common.one_le_two hp.andE₁) k.andE₂.andE₁ cl.andE₂.andE₂ mem prod
    ((rectKey_iff_modAt hp prod cl.andE₂.andE₂).iffMpr (symmAt hp diff)))

theorem localizedMember_iff (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ix : Γ ⊢[PRAAx] integralRect p X h one) (k : Γ ⊢[PRAAx] primeIdealAbove E a h p K) :
    Γ ⊢[PRAAx] Fm.iff (localizedMember E h X K)
      (latticeMem K h (patchQuotient p one one X h one)) :=
  .iffI (.impI (residue_of_localizedMember hp.wk ord.wk ix.wk k.wk .hyp0))
    (.impI (localizedMember_of_residue hp.wk ord.wk ix.wk k.wk .hyp0))

#print axioms subst_localizedMember
#print axioms primeIdeal_cancel
#print axioms localizedMember_iff

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
