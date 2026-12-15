import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialRatio

/-! # Products of cleared exponential weights modulo a prime power -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open ExponentialScales (factorialCost)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.Multinomial (split_factorial)
open Primes (prime)
open RationalPrimeDivisibility
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArithmetic (multiply multiply_guard)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalRepresentations (represents_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalPrimeDivisibility

theorem bin_residue (p k a b c N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integral p a) (hb : Γ ⊢[PRAAx] integral p b)
    (hc : Γ ⊢[PRAAx] integral p c)
    (e : Γ ⊢[PRAAx] multiply a (natCode N) ≐ multiply b c) :
    Γ ⊢[PRAAx] rem (scalarResidue p k a * N) (pw p k) ≐
      rem (scalarResidue p k b * scalarResidue p k c) (pw p k) := by
  have left := multiply_natural N hp (scalar_residue p k a hp ha)
  have right := product_agreement hp hb (scalar_residue p k b hp hb) (scalar_residue p k c hp hc)
  exact residues hp (q_agree_embed hp (agree_chain hp
    (reverse_agreement hp (agree_congr e (.eqRefl _) left)) right))

theorem scalar_residue_nat (p k a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ltq : Γ ⊢[PRAAx] lt a (pw p k)) :
    Γ ⊢[PRAAx] scalarResidue p k (natCode a) ≐ a := by
  have r := residues hp (q_agree_embed hp (scalar_residue p k _ hp (nat_integral p a hp)))
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
  exact (Division.div_mod_of_lt pos (scalar_residue_lt p k _ hp)).andE₂.eqSymm.eqTrans
    (r.eqSymm.eqTrans (Division.div_mod_of_lt pos ltq).andE₂)

#print axioms scalar_residue_nat
#print axioms bin_residue

end RationalPrimeDivisibility

namespace ExponentialScalar

theorem bin_ratio (p d v i j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (expRatio p d (i+j)) (natCode (binom (i+j) i * pw p v)) ≐
      multiply (expRatio p d i) (expRatio p v j) := by
  have split : Γ ⊢[PRAAx] divisor p (i+j) ≐ divisor p i * divisor p j * binom (i+j) i := by
    unfold divisor
    ipra_rw [pw_add,split_factorial]
    ipra_ring
  have ht := divisor_positive p (i+j) hp
  have hi := divisor_positive p i hp
  have hj := divisor_positive p j hp
  unfold expRatio
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _)
    (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ ht) (natCode_represents _))
    (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ hi) (normalize_preserves_value _ _ hj))
    (Common.one_le_mul _ _ ht (le_refl one)) (Common.one_le_mul _ _ hi hj) ?_
  ipra_lc -𝔞 (pw p d * pw p v) * natEq split

/-- Keep d and k independent. The factor for the residual power
only needs the exact valuation of its own denominator. -/
def weight (p k d m : PTm n) := scalarResidue p k (expRatio p d m)
ipra_subst weight [subst_scalarResidue,subst_expRatio]

theorem bin_weight (p k d i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le ((i+j)+(i+j)) d) :
    let v := factorialCost p j
    Γ ⊢[PRAAx] rem (weight p k d (i+j) * (binom (i+j) i * pw p v)) (pw p k) ≐
      rem (weight p k d i * weight p k v j) (pw p k) :=
  bin_residue _ _ _ _ _ _ hp (exp_ratio_integral p d (i+j) hp h)
    (exp_ratio_integral p d i hp (le_trans (add_le_add₂ (le_add_right _ _) (le_add_right _ _)) h))
    (correction_integral p j hp) (bin_ratio _ _ _ _ _ hp)

theorem weight_unit (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) :
    Γ ⊢[PRAAx] weight p k zero zero ≐ one := by
  unfold weight
  ipra_rw [exp_ratio_unit p] using [subst_scalarResidue]
  exact scalar_residue_nat _ _ _ hp hq

#print axioms bin_ratio
#print axioms bin_weight
#print axioms weight_unit

end ExponentialScalar
end LeanProofs.IPRA.Analysis
