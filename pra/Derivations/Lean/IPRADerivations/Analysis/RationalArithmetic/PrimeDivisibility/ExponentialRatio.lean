import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedFraction
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ResidueProducts
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalFractions
import IPRADerivations.Combinatorics.Multinomial.Basic

/-! # Clearing an exponential coefficient at a prime -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.ExponentialScalar

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open ExponentialScales (factorialCost subst_factorialCost)
open LeanProofs.IPRA.Combinatorics.KummerDigits (legendre_sum)
open Primes (prime)
open Valuation (val)
open RationalPrimeDivisibility
open RationalNaturalFractions (scale_fraction)
open RationalDeterminantPrimeIntegral (integral)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divisor_cost_double (p L : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (val p (divisor p L)) (L + L) := by
  ipra_rw [divisor_value p L hp]
  apply add_le_add_left L
  have low := Common.one_le_monus_of_lt _ _ hp.andE₁
  refine le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ low)) ?_
  exact le_congr (.eqRefl _) (legendre_sum hp L) (le_add_left _ _)

/-- Clear only the exponential denominator. The local numerator still
contains the full power of the parameter. -/
def expRatio (p d L : PTm n) :=
  normalize (ZT.ofNat (pw p d * one)) (divisor p L)
ipra_subst expRatio [subst_normalize,ZT.subst_ofNat,subst_divisor]

theorem exp_ratio_integral (p d L : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] le (L + L) d) : Γ ⊢[PRAAx] integral p (expRatio p d L) :=
  graded_fraction_integral _ _ _ _ hp (divisor_positive _ _ hp)
    (le_trans (divisor_cost_double _ _ hp) hL)

theorem correction_integral (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (expRatio p (factorialCost p m) m) :=
  graded_fraction_integral _ _ _ _ hp (divisor_positive p m hp)
    (le_congr (divisor_value p m hp).eqSymm (.eqRefl _) (le_refl _))

theorem clear_ratio (p a m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (expRatio p a m) (natCode (divisor p m)) ≐ natCode (pw p a) := by
  have hd := divisor_positive p m hp
  unfold expRatio
  refine (multiply_commutative _ _).eqTrans ((scale_fraction _ _ _ hd).eqSymm.eqTrans ?_)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ hd)
    (normalize_well_formed _ _ (le_refl one)) (normalize_preserves_value _ _ hd)
    (natCode_represents _) hd (le_refl one) ?_
  ipra_lc

theorem correction_ratio (p k m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let t := scalarResidue p k (expRatio p (factorialCost p m) m)
    Γ ⊢[PRAAx] rem (divisor p m * t) (pw p k) ≐ rem (pw p (factorialCost p m)) (pw p k) := by
  have prod := multiply_natural (divisor p m) hp
    (scalar_residue _ k _ hp (correction_integral p m hp))
  have eq := agree_congr (clear_ratio _ _ _ hp) (natCode_congr (mul_comm _ _)) prod
  exact (residues hp (q_agree_embed hp eq)).eqSymm

theorem exp_ratio_unit (p : PTm n) :
    Γ ⊢[PRAAx] expRatio p zero zero ≐ natCode one := by
  unfold expRatio divisor
  have h : Γ ⊢[PRAAx] Products.fact zero ≐ one := fact_zero zero
  ipra_rw [pw_zero p,h,one_mul one] using [subst_normalize,ZT.subst_ofNat]

private theorem balance (p v d m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (expRatio p d m) (natCode (pw p v)) ≐
      multiply (natCode (pw p d)) (expRatio p v m) := by
  have hd := divisor_positive p m hp
  unfold expRatio
  refine (multiply_commutative _ _).eqTrans ((scale_fraction _ _ _ hd).eqSymm.eqTrans
    (Prf.eqTrans ?_ (scale_fraction _ _ _ hd)))
  have eq : Γ ⊢[PRAAx] pw p v * (pw p d * one) ≐ pw p d * (pw p v * one) := by ipra_ring
  ipra_rw [eq] using [subst_normalize,ZT.subst_ofNat]

theorem correction_scale (p k d m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le (factorialCost p m) d) :
    let v := factorialCost p m
    Γ ⊢[PRAAx] rem (scalarResidue p k (expRatio p d m) * pw p v) (pw p k) ≐
      rem (pw p d * scalarResidue p k (expRatio p v m)) (pw p k) := by
  intro v
  have hd := divisor_positive p m hp
  have paid := le_congr (divisor_value p m hp).eqSymm (.eqRefl _) (le_refl v)
  have left := multiply_natural (pw p v) hp
    (scalar_residue p k (expRatio p d m) hp
      (graded_fraction_integral p _ d one hp hd (le_trans paid h)))
  have right := agree_integral_factor hp (nat_integral p (pw p d) hp)
    (scalar_residue p k (expRatio p v m) hp (correction_integral p m hp))
  exact residues hp (q_agree_embed hp (agree_chain hp
    (reverse_agreement hp (agree_congr (balance p v d m hp) (.eqRefl _) left))
    (agree_congr (.eqRefl _) (natCode_multiply _ _) right)))

#print axioms correction_scale

#print axioms divisor_cost_double
#print axioms exp_ratio_integral
#print axioms correction_integral
#print axioms clear_ratio
#print axioms correction_ratio
#print axioms exp_ratio_unit

end LeanProofs.IPRA.Analysis.ExponentialScalar
