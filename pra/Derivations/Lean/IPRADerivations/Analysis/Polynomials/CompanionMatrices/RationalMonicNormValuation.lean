import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPowerProduct
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NonzeroPower

/-! # Extract the three norm valuations from a nonzero product

The middle term may vanish when its exponent is zero. Full rank
of the final multiplication matrix is sufficient in all cases. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.Analysis.RationalMonicPowerProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalPrimeValuationOrder (nonzero_of_nonzero_divide value_divide)
open RationalGaussianEmbedding (embed_multiply embed_eq_iff)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value value_multiply)
open RationalScalarPowerGaussianEmbedding (power_embedding)
open RationalPrimeFactors (values factors value_of_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_eq (F D G Z m u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (norm F (element F D G Z m u) m)
      (multiply (multiply (norm F D m) (RationalScalarPowerGaussianEmbedding.power (norm F G m) u))
        (norm F Z m)) := by
  let U := RationalScalarPowerGaussianEmbedding.power (norm F G m) u
  let R := multiply (norm F D m) U
  have e := factorization F D G Z m u hm len hf hd hg hz
  have read := (embed_multiply R (norm F Z m) (Γ := Γ)).eqTrans (qmul_congr
    ((embed_multiply (norm F D m) U).eqTrans (qmul_congr (.eqRefl _) (power_embedding _ _))) (.eqRefl _))
  exact (embed_eq_iff _ _).iffMp (e.eqTrans read.eqSymm)

theorem valuation_of_product (p F D G Z m u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (element F D G Z m u) m)) :
    let q := norm F (element F D G Z m u) m
    Γ ⊢[PRAAx] ZT.eq (value p q)
      (value p (norm F D m)+ZT.ofNat u*value p (norm F G m)+value p (norm F Z m)) := by
  intro q
  let U := RationalScalarPowerGaussianEmbedding.power (norm F G m) u
  let R := multiply (norm F D m) U
  have last := values p q R (norm F Z m) hp hn (product_eq F D G Z m u hm len hf hd hg hz)
  have nz := factors _ _ last.andE₁
  have first := value_multiply p (norm F D m) U hp nz.andE₁ nz.andE₂
  have pow := value_of_power p (norm F G m) u hp nz.andE₂
  apply ZT.derive
  rw [ZT.toZ_eq last.andE₂.andE₂,ZT.toZ_add,ZT.toZ_eq first.andE₂,ZT.toZ_add,
    ZT.toZ_eq pow,ZT.toZ_add,ZT.toZ_add]

/-- Change the last two factors in the monic algebra. A nonzero
original norm and two nonzero ratios suffice for every exponent. -/
theorem change_factors (p F D G Z A B m u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (ha : Γ ⊢[PRAAx] rowShape A m zero) (hb : Γ ⊢[PRAAx] rowShape B m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (element F D G Z m u) m))
    (g : Γ ⊢[PRAAx] nonzero (divide (norm F G m) (norm F A m)))
    (z : Γ ⊢[PRAAx] nonzero (divide (norm F Z m) (norm F B m))) :
    let X := norm F (element F D G Z m u) m
    let Y := norm F (element F D A B m u) m
    Γ ⊢[PRAAx] nonzero Y ⋏ ZT.eq (value p X)
      (value p Y + ZT.ofNat u*value p (divide (norm F G m) (norm F A m)) +
        value p (divide (norm F Z m) (norm F B m))) := by
  intro X Y
  have ag := nonzero_of_nonzero_divide g
  have bz := nonzero_of_nonzero_divide z
  have e := values p X _ _ hp hn (product_eq F D G Z m u hm len hf hd hg hz)
  have d := (factors _ _ e.andE₁).andE₁
  have a := RationalPrimeValuation.value_power p _ u hp ag.andE₂
  have first := value_multiply p _ _ hp d a.andE₁
  have last := value_multiply p _ _ hp first.andE₁ bz.andE₂
  have h := (RationalPrimeValuation.congr_value p Y _ hp last.andE₁
    (product_eq F D A B m u hm len hf hd ha hb)).andE₁
  refine .andI h (ZT.derive ?_)
  have x := valuation_of_product p F D G Z m u hp hm len hf hd hg hz hn
  have y := valuation_of_product p F D A B m u hp hm len hf hd ha hb h
  have v := value_divide p _ _ hp ag.andE₁ ag.andE₂
  have w := value_divide p _ _ hp bz.andE₁ bz.andE₂
  simp only [X,Y,ZT.toZ_eq x,ZT.toZ_eq y,ZT.toZ_add,ZT.toZ_mul,
    ZT.toZ_eq v.andE₂,ZT.toZ_eq w.andE₂,ZT.toZ_sub]
  ring

#print axioms product_eq
#print axioms valuation_of_product
#print axioms change_factors

end LeanProofs.IPRA.Analysis.RationalMonicPowerProduct
