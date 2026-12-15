import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationBounds
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors
import IPRADerivations.Core.RewriteTactics

/-! Normalize a nonzero rational factor without extracting a sign bit.
For r = a/D the scale is cDa / |a|², so the positive and negative cases
use the same expression. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalArithmetic (multiply multiply_guard represents)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalNormalForm (normalize_well_formed denominator_positive)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq subst_zabs)

open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalPrimeValuation (value_multiply val_prime_power subst_value)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

def adjust (c r : PTm n) :=
  let a := numeratorOf r
  normalize (ZT.ofNat (c * denominatorOf r) * a) (zabs a * zabs a)
ipra_subst adjust [subst_normalize,subst_zabs,subst_numeratorOf,subst_denominatorOf,
  ZT.subst_mul,ZT.subst_ofNat]

theorem adjust_mul (c r : PTm n) (hr : Γ ⊢[PRAAx] nonzero r) :
    Γ ⊢[PRAAx] multiply (adjust c r) r ≐ natCode c := by
  let a := numeratorOf r
  let D := denominatorOf r
  let A := zabs a * zabs a
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_mul _ _ hr hr
  have h : Γ ⊢[PRAAx] represents (adjust c r) (ZT.ofNat (c * D) * a) A :=
    normalize_preserves_value _ _ hA
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (multiply_guard _ _) (normalize_well_formed _ _ (le_refl _))
    (RationalRepresentations.represents_multiply _ _ _ _ _ _ h
      (RationalRepresentations.represents_self r))
    (GaussianRationalSyntheticBounds.natCode_represents c)
    (Common.one_le_mul _ _ hA (denominator_positive r)) (le_refl _)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one]
  unfold A D a
  rw [Q.mk_mul (zabs _ * zabs _),map_mul,zabs_sq]
  simp only [Q.mk_mul,map_mul]
  ring

#print axioms adjust_mul

theorem adjusted_product (p u x r : PTm n) (hr : Γ ⊢[PRAAx] nonzero r) :
    Γ ⊢[PRAAx] multiply (multiply x (adjust (pw p u) r)) r ≐
      multiply (natCode (pw p u)) x :=
  (multiply_associative _ _ _).eqTrans ((multiply_congr (.eqRefl _) (adjust_mul _ _ hr)).eqTrans
    (multiply_commutative _ _))

theorem adjusted_valuation (p u x r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] nonzero r)
    (hy : Γ ⊢[PRAAx] nonzero (multiply x (adjust (pw p u) r))) :
    let y := multiply x (adjust (pw p u) r)
    Γ ⊢[PRAAx] ZT.eq (ν p y + ν p r) (ZT.ofNat u + ν p x) := by
  intro y
  have a := (value_multiply p y r hp hy hr).andE₂
  have hx := (RationalPrimeFactors.factors _ _ hy).andE₁
  have b := (natural_multiple_value p (pw p u) x hp
    (pw_one_le (le_trans (le_succ_self one) hp.andE₁) u) hx).andE₂
  have e := adjusted_product p u x r hr
  have c : Γ ⊢[PRAAx] ZT.eq (ν p (multiply y r)) (ZT.ofNat u + ν p x) := by
    unfold y
    ipra_rw [e] using [subst_value]
    have v : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (Valuation.val p (pw p u))) (ZT.ofNat u) :=
      congrAdd (val_prime_power p u hp) (.eqRefl _)
    apply ZT.derive
    rw [ZT.toZ_eq b,ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq v]
  apply ZT.derive
  rw [← ZT.toZ_eq a,ZT.toZ_eq c]

#print axioms adjusted_product
#print axioms adjusted_valuation

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
