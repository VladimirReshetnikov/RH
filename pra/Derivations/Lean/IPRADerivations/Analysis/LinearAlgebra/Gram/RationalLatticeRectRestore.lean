import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRead

/-! # The integral representative of a packed rectangle has the original key -/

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

private theorem read_entry (X : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] digit M (cell (readRect M q t (rectKey X q t M)) i j) ≐ digit M (cell X i j) := by
  have e := readRect_at M (rectKey X q t M) hi hj
  have r := readDigit_key X hm hi hj
  have d := (Division.div_mod_of_lt (Common.pos_of_one_le hm) (digit_lt (cell X i j) hm)).andE₂
  ipra_rw [e,r] using [subst_digit]
  unfold digit RationalPrimeDivisibility.pairRepresentative
  ipra_rw* [fst_pair,snd_pair,mul_zero,add_zero]
  exact d

private theorem read_row (X t : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] rowKey (readRect M q t (rectKey X q t M)) M i t ≐ rowKey X M i t := by
  apply packed_same
  ipra_enter [hj] with [hm,hi] using [subst_pairT,subst_readRect,subst_rectKey]
  exact (entryDigit_at _ _ _ _).eqTrans ((read_entry _ hm hi hj).eqTrans
    (entryDigit_at _ _ _ _).eqSymm)

theorem rectKey_readRect (X q t : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rectKey (readRect M q t (rectKey X q t M)) q t M ≐ rectKey X q t M := by
  apply packed_same
  ipra_enter [hi] with [hm] using [subst_pairT,subst_readRect,subst_rectKey]
  exact (packedRow_at _ _ _ _).eqTrans ((read_row _ _ hm hi).eqTrans
    (packedRow_at _ _ _ _).eqSymm)

#print axioms rectKey_readRect

end LeanProofs.IPRA.Analysis.RationalLatticeBox
