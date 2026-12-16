import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectUniqueness

/-! # Every bounded key occurs exactly at its decoded matrix residue -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (denominatorOf_congr)
open RationalSupMetric (subst_denominatorOf)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

private theorem digit_pair {x : PTm n} (hm : Γ ⊢[PRAAx] le one M)
    (hx : Γ ⊢[PRAAx] lt x M) :
    Γ ⊢[PRAAx] digit M (pairT (pairT x zero) zero) ≐ x := by
  unfold digit RationalPrimeDivisibility.pairRepresentative
  ipra_rw* [fst_pair,snd_pair,mul_zero,add_zero]
  exact (Division.div_mod_of_lt (Common.pos_of_one_le hm) hx).andE₂

theorem readRect_digit (k : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] digit M (cell (readRect M q t k) i j) ≐ readDigit M t k i j := by
  ipra_rw [readRect_at M k hi hj] using [subst_digit]
  exact digit_pair hm (div_mod_at (Common.pos_of_one_le hm)).andE₂

theorem readRect_key (hm : Γ ⊢[PRAAx] le one M) (hk : Γ ⊢[PRAAx] lt k (pw (pw M t) q)) :
    Γ ⊢[PRAAx] rectKey (readRect M q t k) q t M ≐ k := by
  apply eq_of_readDigit hm (rectKey_lt _ _ _ hm) hk
  unfold sameDigits
  ipra_enter [hi,hj] with [hm] using [subst_readDigit,subst_readRect,subst_rectKey]
  exact (readDigit_key _ hm hi hj).eqTrans (readRect_digit _ hm hi hj)

#print axioms readRect_key

end LeanProofs.IPRA.Analysis.RationalLatticeBox
