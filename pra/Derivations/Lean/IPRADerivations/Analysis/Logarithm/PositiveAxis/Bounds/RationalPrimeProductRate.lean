import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonic
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumTactics

/-! Bound the logarithm of a finite prime product at a single scale.
The exponent and the logarithm upper bound can be any binary terms.
Only the prime rows need a proof of the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.SumTactics (inst2_mul)
open FactorVector (f_zero f_one)
open Order (pw_one_base)
open PrimePowerProduct (body body_at)
open Primes (prime)
open Valuation (isP isP_01 prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm n}

private theorem prime_factor (i e w : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] prime i ⟶ under i one D (ZT.ofNat w)) :
    Γ ⊢[PRAAx] under (pw i (isP i * e)) one D (ZT.ofNat (e*w)) := by
  ipra_cases isP_01 i as [no,yes] with [hd,h]
  · refine under_congr hd (f_zero no).eqSymm (.eqRefl _) (.eqRefl _) (ZT.derive rfl) ?_
    exact under_weaken hd (under_one D hd) (by ipra_zle 𝔞 (e*w))
  · have rate := power e hd (h.impE (prime_of_isP yes))
    exact under_congr hd (f_one yes).eqSymm (pw_one_base e) (.eqRefl _)
      (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul])) rate

theorem under_prime_product (f w : PTm 2) (x N : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      under (var 0) one (Syn.shift D) (ZT.ofNat (inst2 w (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] under (PrimePowerProduct.product f x N) one D
      (ZT.ofNat (ap2 (sumF (f*w)) N x)) := by
  refine under_congr hd (.eqRefl _) (prod_one N x) (.eqRefl _) (ZT.derive rfl) ?_
  refine under_natProd_weaken (body f) one (f*w) zero N x D _ hd ?_ ?_
  · ipra_enter [hi] with [hd]
    rw [body_at,inst2_mul]
    simpa only [Syn.shift,inst2,one,PTm.subst_succ,PTm.subst_zero,ZT.ofNat] using
      prime_factor _ (inst2 f (var 0) (Syn.shift x)) _ hd (h.allOpen.wk.impE hi)
  · exact le_congr (add_zero _).eqSymm (.eqRefl _) (le_add_right _ _)

open Products (fact)

/-- Mask the error as well as the harmonic sum off the primes. -/
def primeWeight (M L : PTm 1) :=
  isP (var 0 : PTm 2) * harmonicUpper (var 0) (Syn.shift M) (Syn.shift L)

theorem prime_product_harmonic {Δ : List (Fm PTm 1)} (f : PTm 2) (N M L : PTm 1)
    (hm : Δ ⊢[PRAAx] le one M) (hl : Δ ⊢[PRAAx] le (M*N) L) :
    Δ ⊢[PRAAx] under (PrimePowerProduct.product f (var 0) N) one (M*fact L)
      (ZT.ofNat (ap2 (sumF (f*primeWeight M L)) N (var 0))) := by
  apply under_prime_product f (primeWeight M L) (var 0) N (Common.one_le_mul _ _ hm (GammaEulerMesh.factorial_positive L))
  ipra_enter [hi,hp] with [hm,hl] using [fact,subst_ap1]
  rw [inst2_vars]
  have e := (congrMul (Valuation.isP_of_prime hp)
    (.eqRefl (harmonicUpper (var 0) (Syn.shift M) (Syn.shift L)))).eqTrans (one_mul _)
  have rate := under_nat_harmonic (le_trans Common.one_le_two hp.andE₁) hm
    (le_trans (mul_le_mul_left _ hi) hl)
  refine under_congr (Common.one_le_mul _ _ hm (GammaEulerMesh.factorial_positive _))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_ rate
  apply ZT.derive
  simp only [ZT.toZ_ofNat]
  exact natEq e.eqSymm

#print axioms under_prime_product
#print axioms prime_product_harmonic

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
