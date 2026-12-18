import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerProduct
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

/-! # A rational number with prescribed signed valuations

Take the quotient of the two finite prime products before testing
any place. This also gives a simultaneous upper bound whenever
the prescribed exponents are nonpositive beyond the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open PrimePowerProduct (product positive valuation subst_product)
open Primes (prime)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n} (f : ZT 2) (x N : PTm n)

def prescribed := normalize (ZT.ofNat (product f.pos x N)) (product f.neg x N)

ipra_subst prescribed [subst_normalize,ZT.subst_ofNat,subst_product]

private theorem representation (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (prescribed f x N) ⋏
      ZT.eq (value p (prescribed f x N)) ⟨val p (product f.pos x N),val p (product f.neg x N)⟩ := by
  have a := Order.zero_lt_of_eq_succ (Γ := Γ) (positive f.pos x N)
  have b := Order.zero_lt_of_eq_succ (Γ := Γ) (positive f.neg x N)
  have eq := value_of_representation p _ _ (ZT.ofNat (product f.pos x N)) hp
    (le_congr (.eqRefl _) (zabs_ofNat _).eqSymm a) b (normalize_preserves_value _ _ b)
  refine .andI eq.andE₁ (eq.andE₂.eqTrans ?_)
  exact congrAdd (ValuationMul.val_congr _ (zabs_ofNat _)) (.eqRefl _)

theorem prescribed_nonzero : Γ ⊢[PRAAx] nonzero (prescribed f x N) :=
  (representation f x N PhiLower.prime_two).andE₁

theorem prescribed_at (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] ZT.eq (value p (prescribed f x N)) (f.subst ![p,x]) := by
  apply ZT.derive
  rw [ZT.toZ_eq (representation f x N hp).andE₂]
  apply ZT.toZ_eq
  exact congrAdd ((valuation f.pos x N hp).andE₁.impE hi)
    ((valuation f.neg x N hp).andE₁.impE hi).eqSymm

theorem prescribed_outside (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] ZT.eq (value p (prescribed f x N)) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_eq (representation f x N hp).andE₂]
  apply ZT.toZ_eq
  exact congrAdd ((valuation f.pos x N hp).andE₂.impE hi)
    ((valuation f.neg x N hp).andE₂.impE hi).eqSymm

#print axioms prescribed_nonzero
#print axioms prescribed_at
#print axioms prescribed_outside

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
