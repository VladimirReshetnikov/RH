import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeCodeRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeInverseDecision

/-! # Multiplication and invertibility of modular matrix keys

First compute with nonnegative residue representatives, then use
congruence of rectangular products to allow signed integer entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot hiding digit subst_digit
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_multiply)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalFiniteSum (subst_term)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul matMul_cell subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d i j A B : PTm n}

theorem readRect_natural (p A : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (readRect p d d A) i j ≐ natCode (readDigit p d A i j) :=
  (readRect_at _ _ hi hj).eqTrans (natural_pair _).eqSymm

theorem readRect_product_cell (A B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (matMul (readRect p d d A) (readRect p d d B) d d d) i j ≐
      natCode (dot p d (ResiduePivot.digit (pw p d) A i) (Coded.act p d B (pw p j))) := by
  refine (matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine RationalSignedEnergy.natural_sum columnBody productDigit d
    (columnData (readRect p d d B) (entry (readRect p d d A) i) j)
    (pairT p (pairT (ResiduePivot.digit (pw p d) A i) (Coded.act p d B (pw p j)))) ?_
  ipra_enter [ht] with [hp,hi,hj] using [subst_term,subst_columnData,subst_entry,subst_readRect,
    subst_natCode,ResiduePivot.subst_digit,Coded.subst_act]
  refine (column_body_at _ _ _ _).eqTrans
    ((RationalAlgebra.multiply_congr (readRect_natural _ _ hi ht)
      (readRect_natural _ _ ht hj)).eqTrans ((natCode_multiply _ _).eqTrans (natCode_congr ?_)))
  exact (congrMul (.eqRefl _) (Coded.entry _ hp ht hj).eqSymm).eqTrans
    (ResiduePivot.product_at _ _ _ _).eqSymm

theorem readRect_product (d A B : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rectKey (matMul (readRect p d d A) (readRect p d d B) d d d) d d p ≐
      Coded.mul p d A B := by
  have pos := le_trans Common.one_le_two hp
  apply eq_of_readDigit pos (rectKey_lt _ _ _ pos) (Coded.mul_lt _ _ _ pos)
  unfold sameDigits
  ipra_enter [hi,hj] with [hp,pos] using [subst_readDigit,subst_rectKey,subst_matMul,
    subst_readRect,Coded.subst_mul]
  refine (readDigit_key _ pos hi hj).eqTrans (Prf.eqTrans ?_
    ((readDigit_entry _ _ pos hj).eqTrans (Coded.entry_mul _ _ hp hi hj)).eqSymm)
  ipra_rw [readRect_product_cell _ _ hp hi hj,digit_natural] using [subst_digit]

theorem rectKey_coded_mul (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] integerRect A d d) (b : Γ ⊢[PRAAx] integerRect B d d) :
    Γ ⊢[PRAAx] rectKey (matMul A B d d d) d d p ≐
      Coded.mul p d (rectKey A d d p) (rectKey B d d p) := by
  have pos := le_trans Common.one_le_two hp
  exact (rectKey_product pos (readRect_integer _ _ _ _) a (readRect_integer _ _ _ _) b
    (rectKey_readRect _ _ _ pos) (rectKey_readRect _ _ _ pos)).eqSymm.eqTrans
      (readRect_product _ _ _ hp)

theorem rectKey_coded_inverse (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] integerRect A d d) (b : Γ ⊢[PRAAx] integerRect B d d)
    (u : Γ ⊢[PRAAx] twoSided A B p d) :
    Γ ⊢[PRAAx] Coded.inversePair p d (rectKey A d d p) (rectKey B d d p) :=
  .andI (rectKey_lt _ _ _ (le_trans Common.one_le_two hp)) (.andI
    ((rectKey_coded_mul hp a b).eqSymm.eqTrans (u.andE₁.eqTrans (rectKey_identity d hp)))
    ((rectKey_coded_mul hp b a).eqSymm.eqTrans (u.andE₂.eqTrans (rectKey_identity d hp))))

theorem rectKey_coded_unit (hp : Γ ⊢[PRAAx] le two p) (a : Γ ⊢[PRAAx] integerRect A d d)
    (u : Γ ⊢[PRAAx] unitAt A p d) :
    Γ ⊢[PRAAx] Coded.isUnit p d (rectKey A d d p) :=
  Coded.unit_of_inverse (rectKey_lt _ _ _ (le_trans Common.one_le_two hp))
    (rectKey_coded_inverse hp a (inverseCandidate_integer _ _ _) u)

#print axioms rectKey_coded_mul
#print axioms rectKey_coded_unit

end LeanProofs.IPRA.Analysis.RationalLatticeBox
