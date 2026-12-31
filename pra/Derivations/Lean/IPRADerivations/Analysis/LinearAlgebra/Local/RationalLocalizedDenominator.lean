import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeIdealAbove
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealResidueAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintWeight

/-! # A single denominator outside every prime ideal above p

For a p-integral column X, choose a scalar congruent to one modulo p
that clears X. Its product with X is the integral residue representative
used in the prime ideal tests. -/

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalColumnDenominator (patchFactor patchFactor_multiple patchFactor_residue
  patchQuotient subst_patchQuotient)
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalCoupled (algMul_comm)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect subst_integerRect integer_rect_of_matEq integral_of_integer)
open RationalIntegralRepresentation (orderData subst_orderData primeIdealAbove
  subst_primeIdealAbove member_of_residue)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_one scaleMat_congr_matEq)
open RationalPrimeValuationOrder (not_dvd_one_of_prime)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul subst_algMul algCoords_regRep regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D X K b : PTm n}

def clearsAt (E h X K b : PTm n) :=
  integerRect b h one ⋏ neg (latticeMem K h b) ⋏ integerRect (algMul E h b X) h one

def localizedAt (E h X K : PTm n) :=
  Fm.ex (clearsAt (Syn.shift E) (Syn.shift h) (Syn.shift X) (Syn.shift K) (var 0))

def allLocalized (p E a h X : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  Fm.all (primeIdealAbove (s E) (s a) (s h) (s p) (var 0) ⟶ localizedAt (s E) (s h) (s X) (var 0))

ipra_subst clearsAt [subst_integerRect,subst_latticeMem,subst_algMul]
ipra_subst localizedAt [subst_clearsAt]
ipra_subst allLocalized [subst_primeIdealAbove,subst_localizedAt]

theorem localizedAt_of_all (test : Γ ⊢[PRAAx] allLocalized p E a h X)
    (k : Γ ⊢[PRAAx] primeIdealAbove E a h p K) :
    Γ ⊢[PRAAx] localizedAt E h X K := by
  ipra_elim test at K with [k] using [allLocalized,subst_primeIdealAbove,subst_localizedAt]

theorem local_denominator (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ix : Γ ⊢[PRAAx] integralRect p X h one) (k : Γ ⊢[PRAAx] primeIdealAbove E a h p K) :
    let b := scaleMat (natCode (patchFactor p one one X h one)) a h one
    Γ ⊢[PRAAx] clearsAt E h X K b ⋏ matEq (algMul E h b X) (patchQuotient p one one X h one) h one := by
  intro b
  let c := patchFactor p one one X h one
  let Z := patchQuotient p one one X h one
  have ia := ord.andE₂.andE₂.andE₁
  have alg := ord.andE₁.andE₁
  have eq : Γ ⊢[PRAAx] matEq (algMul E h b X) Z h one := by
    exact ipra_chain matEq_trans [algMul_comm alg b X,
      scaleMat_mul_left (natCode c) (regRep E h X) a h h one,
      scaleMat_congr_matEq (rationalEq_refl _) (algCoords_regRep E a h X alg.andE₁),
      patchFactor_multiple p one one X h one,scaleMat_one Z h one]
  have ib := integer_scale c ia
  have lift := integer_lift_at hp (le_refl one) ix
  have prod := integer_rect_of_matEq (wellFormedRect_matMul _ _ _ _ _) eq lift.andE₁
  refine .andI (.andI ib (.andI ?_ prod)) eq
  have res := patchFactor_residue hp (le_refl one) (not_dvd_one_of_prime hp) ix
  have diff := transAt hp (reduceAt c one hp (integral_of_integer hp ia))
    (eqAt hp (matEq_trans (nat_scale_congr a h one res) (scaleMat_one a h one)))
  have key := (rectKey_iff_modAt hp ia ib).iffMpr (symmAt hp diff)
  ipra_enter [mem] with [hp,ord,k,ia,ib,key]
  exact k.andE₂.andE₂.andE₁.impE (member_of_residue ord k.andE₁
    (le_trans Common.one_le_two hp.andE₁) k.andE₂.andE₁ ib mem ia key)

theorem allLocalized_of_integral (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ix : Γ ⊢[PRAAx] integralRect p X h one) : Γ ⊢[PRAAx] allLocalized p E a h X := by
  unfold allLocalized
  ipra_enter [k] with [hp,ord,ix] using [subst_prime,subst_orderData,subst_integralRect,
    subst_primeIdealAbove,subst_localizedAt]
  ipra_scope K s _
  unfold localizedAt
  ipra_witness (scaleMat (natCode (patchFactor (s p) one one (s X) (s h) one)) (s a) (s h) one)
    using [subst_clearsAt]
  exact (local_denominator hp ord ix k).andE₁

#print axioms subst_allLocalized
#print axioms localizedAt_of_all
#print axioms local_denominator
#print axioms allLocalized_of_integral

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
