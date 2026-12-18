import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.WeightedRatios
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors

/-! # Local charges on a ratio of two finite products

Every factor of a nonzero product is nonzero, so each term contributes
its signed valuation. The two input scalars need only agree with the
products in rational value. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide rationalEq_of_eq rationalEq_symm)
open RationalPrimeFactors (factors)
open RationalPrimeValuation (nonzero subst_nonzero value value_multiply congr_value)
open RationalPrimeValuationOrder (value_divide nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (product productF subst_product product_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g h : PTm 2} {p N x y u z i S a b : PTm n} {R : ZB}

private theorem peel (hn : Γ ⊢[PRAAx] nonzero (product f (succ i) x)) :
    Γ ⊢[PRAAx] nonzero (product f i x) ⋏ nonzero (inst2 f i x) :=
  factors _ _ (nonzero_of_rationalEq hn (rationalEq_of_eq (product_succ f i x).eqSymm))

private theorem nonzero_prefix (f : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] nonzero (product f (i+j) x) ⟶ nonzero (product f i x) := by
  ipra_induct j using [subst_nonzero,subst_product]
  · ipra_rw [add_zero] using [subst_nonzero,subst_product]
    exact .impI Prf.hyp0
  · ipra_step [ih] using [subst_nonzero,subst_product]
    ipra_rw [add_succ] using [subst_nonzero,subst_product]
    exact .impI (ih.wk.impE (peel Prf.hyp0).andE₁)

theorem nonzero_factor (hn : Γ ⊢[PRAAx] nonzero (product f N x))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] nonzero (inst2 f i x) := by
  have a := congrAp2 (productF f) (eq_add_of_le hi) (.eqRefl x)
  have e := nonzero_of_rationalEq hn (rationalEq_of_eq a.eqSymm)
  exact (peel ((nonzero_prefix f (succ i) (monus N (succ i)) x).impE e)).andE₂

theorem regular_of_product (hn : Γ ⊢[PRAAx] nonzero (product f N x)) :
    Γ ⊢[PRAAx] regular f N x := by
  unfold regular
  ipra_enter [hi] with [hn] using [subst_nonzero,subst_product]
  exact nonzero_factor hn hi

theorem signed_product_ratio (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b)
    (ea : Γ ⊢[PRAAx] rationalEq a (product f N x))
    (eb : Γ ⊢[PRAAx] rationalEq b (product g N y))
    (hh : Γ ⊢[PRAAx] regular h N u)
    (costs : Γ ⊢[PRAAx] charges f g h R p N S x y u z) :
    let q := product h N u
    Γ ⊢[PRAAx] nonzero q ⋏ zle (-(ZT.ofNat S*value p (multiply (divide a b) q))) (R.sum N z) := by
  have a' := congr_value _ _ _ hp ha (rationalEq_symm ea)
  have b' := congr_value _ _ _ hp hb (rationalEq_symm eb)
  have f' := regular_of_product a'.andE₁
  have g' := regular_of_product b'.andE₁
  have s := weighted_ratios hp f' g' hh costs
  have q := value_product hp hh
  have d := value_divide _ _ _ hp ha hb
  have t := value_multiply _ _ _ hp d.andE₁ q.andE₁
  refine .andI q.andE₁ ?_
  ipra_zle zsl s with
    𝔞 S * (ZT.toZ_eq t.andE₂ + ZT.toZ_eq d.andE₂ + ZT.toZ_eq q.andE₂ -
      ZT.toZ_eq a'.andE₂ + ZT.toZ_eq b'.andE₂ + ZT.toZ_eq (value_product hp f').andE₂ -
      ZT.toZ_eq (value_product hp g').andE₂ - ZT.toZ_eq (total_quotients hp f' g'))

#print axioms nonzero_factor
#print axioms regular_of_product
#print axioms signed_product_ratio

end LeanProofs.IPRA.Analysis.RationalProductValues
