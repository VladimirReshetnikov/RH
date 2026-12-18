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
open RationalGaussianEmbedding (embed_multiply embed_eq_iff)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value value_multiply)
open RationalScalarPowerGaussianEmbedding (power_embedding)
open RationalPrimeFactors (values factors value_of_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
  have e := factorization F D G Z m u hm len hf hd hg hz
  have read := (embed_multiply R (norm F Z m) (Γ := Γ)).eqTrans (qmul_congr
    ((embed_multiply (norm F D m) U).eqTrans (qmul_congr (.eqRefl _) (power_embedding _ _))) (.eqRefl _))
  have last := values p q R (norm F Z m) hp hn ((embed_eq_iff _ _).iffMp (e.eqTrans read.eqSymm))
  have nz := factors _ _ last.andE₁
  have first := value_multiply p (norm F D m) U hp nz.andE₁ nz.andE₂
  have pow := value_of_power p (norm F G m) u hp nz.andE₂
  apply ZT.derive
  rw [ZT.toZ_eq last.andE₂.andE₂,ZT.toZ_add,ZT.toZ_eq first.andE₂,ZT.toZ_add,
    ZT.toZ_eq pow,ZT.toZ_add,ZT.toZ_add]

#print axioms valuation_of_product

end LeanProofs.IPRA.Analysis.RationalMonicPowerProduct
