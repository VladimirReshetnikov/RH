import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectDigits

/-! # Read an integral rectangle directly from a packed residue key -/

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

def readDigit (M t k i j : PTm n) :=
  rem (quo (rem (quo k (pw (pw M t) i)) (pw M t)) (pw M j)) M

ipra_subst readDigit

private def reader : PTm 3 :=
  let z := sndT (var 2)
  let r := readDigit (fstT (var 2)) (fstT z) (sndT z) (var 0) (var 1)
  pairT (pairT r zero) zero

def readRect (M q t k : PTm n) := table reader q t (pairT M (pairT t k))

ipra_subst readRect [subst_table]

theorem readRect_at (M k : PTm n) (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] cell (readRect M q t k) i j ≐ pairT (pairT (readDigit M t k i j) zero) zero := by
  refine (table_lookup reader q t (pairT M (pairT t k)) i j hi hj).eqTrans ?_
  simp only [reader,subst_readDigit,subst_pairT,PTm.subst_zero,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw* [fst_pair,snd_pair] using [subst_readDigit]

theorem readRect_integer (M q t k : PTm n) :
    Γ ⊢[PRAAx] integerRect (readRect M q t k) q t := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_readRect,subst_cell,subst_denominatorOf]
  exact (denominatorOf_congr (readRect_at _ _ hi hj)).eqTrans (congrSucc (snd_pair _ zero))

theorem readDigit_key (X : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] readDigit M t (rectKey X q t M) i j ≐ digit M (cell X i j) :=
  (congrAp2 remF (congrAp2 quoF (rectKey_row X t hm hi) (.eqRefl _)) (.eqRefl _)).eqTrans
    (rowKey_entry X i hm hj)

#print axioms readRect_integer
#print axioms readDigit_key

end LeanProofs.IPRA.Analysis.RationalLatticeBox
