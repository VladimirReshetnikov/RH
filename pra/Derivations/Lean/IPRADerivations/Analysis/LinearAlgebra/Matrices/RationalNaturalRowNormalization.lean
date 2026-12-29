import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaledNaturalSums

/-! # Multiplying a natural count row by normalized values

If the counts sum to c > 0 and every row of B seen by a positive
count has value U/c, the product is U. Counts may repeat and the
entries of B outside the support are unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide subst_divide multiply_rationalEq_congr multiply_zero_right
  multiply_divide_cancel rationalEq_refl rationalEq_trans rationalEq_of_eq rationalEq_recode)
open RationalNaturalScaling (nat_nonzero)
open RationalPrimeDivisibility (sum_scaled_natural)
open RationalRowSpanGaussianEmbedding (columnBody)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {A B U M m K i j l x a c : PTm n}

def rationalOnRow (f : PTm 2) (B m j x a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (inst2 f (var 0) (Syn.shift x) ≐ zero) ⟶
    rationalEq (cell (Syn.shift B) (var 0) (Syn.shift j)) (Syn.shift a))

ipra_subst rationalOnRow [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_rationalEq,subst_cell]

theorem rationalOnRow_at (h : Γ ⊢[PRAAx] rationalOnRow f B m j x a)
    (hl : Γ ⊢[PRAAx] lt l m) (nz : Γ ⊢[PRAAx] neg (inst2 f l x ≐ zero)) :
    Γ ⊢[PRAAx] rationalEq (cell B l j) a := by
  ipra_elim h at l with [hl,nz] using [rationalOnRow,subst_inst2,subst_rationalEq,subst_cell]

private theorem weighted_term (row : Γ ⊢[PRAAx] naturalRow f A m i x)
    (col : Γ ⊢[PRAAx] rationalOnRow f B m j x a) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] multiply (cell A i l) (cell B l j) ≐ multiply a (natCode (inst2 f l x)) := by
  refine (multiply_congr (naturalRow_at row hl) (.eqRefl _)).eqTrans
    ((multiply_commutative _ _).eqTrans ?_)
  ipra_cases eq_or_ne (inst2 f l x) zero as [off,on] with [col,hl]
  · ipra_rw [off] using [subst_multiply,subst_natCode]
    exact (multiply_zero_right _).eqTrans (multiply_zero_right _).eqSymm
  exact multiply_rationalEq_congr (rationalOnRow_at col hl on) (rationalEq_refl _)

theorem naturalRow_rational (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K)
    (row : Γ ⊢[PRAAx] naturalRow f A m i x) (mass : Γ ⊢[PRAAx] ap2 (sumF f) m x ≐ c)
    (col : Γ ⊢[PRAAx] rationalOnRow f B m j x a) :
    Γ ⊢[PRAAx] cell (matMul A B M m K) i j ≐ multiply a (natCode c) := by
  refine (matMul_cell A B M m K i j hi hj).eqTrans
    (Prf.eqTrans ?_ (multiply_congr (.eqRefl _) (natCode_congr mass)))
  refine sum_scaled_natural columnBody f (columnData B (entry A i) j) x m a ?_
  ipra_enter [hl] with [row,col] using [subst_inst2,subst_columnData,subst_entry,subst_multiply,subst_natCode,
    subst_naturalRow,subst_rationalOnRow]
  exact (matMul_term _ _ _ _ _).eqTrans (weighted_term row col hl)

theorem naturalRow_normalize (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K)
    (row : Γ ⊢[PRAAx] naturalRow f A m i x) (mass : Γ ⊢[PRAAx] ap2 (sumF f) m x ≐ c)
    (hc : Γ ⊢[PRAAx] le one c)
    (col : Γ ⊢[PRAAx] rationalOnRow f B m j x (divide a (natCode c))) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M m K) i j) a :=
  rationalEq_trans (rationalEq_of_eq ((naturalRow_rational hi hj row mass col).eqTrans
    (multiply_divide_cancel _ _ (nat_nonzero c hc)))) (rationalEq_recode a)

def normalizedOnRow (f : PTm 2) (B U m K x c : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    rationalOnRow f (Syn.shift B) (Syn.shift m) (var 0) (Syn.shift x)
      (divide (cell (Syn.shift U) zero (var 0)) (natCode (Syn.shift c))))

ipra_subst normalizedOnRow [Syn.subst_shift,Syn.shift_subst,subst_rationalOnRow,subst_divide,
  subst_cell,subst_natCode]

theorem naturalRow_normalize_matrix (row : Γ ⊢[PRAAx] naturalRow f A m zero x)
    (mass : Γ ⊢[PRAAx] ap2 (sumF f) m x ≐ c) (hc : Γ ⊢[PRAAx] le one c)
    (values : Γ ⊢[PRAAx] normalizedOnRow f B U m K x c) :
    Γ ⊢[PRAAx] matEq (matMul A B one m K) U one K := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [row,mass,hc,values] using [subst_rationalEq,subst_matMul,subst_cell,
    subst_naturalRow,subst_ap2,subst_normalizedOnRow]
  ipra_rw [Order.eq_zero_of_lt_one hi] using [subst_rationalEq,subst_cell]
  refine naturalRow_normalize (le_refl one) hj row mass hc ?_
  ipra_elim values at (var 0) with [hj] using [normalizedOnRow,subst_rationalOnRow,subst_divide,
    subst_cell,subst_natCode]

#print axioms rationalOnRow_at
#print axioms naturalRow_rational
#print axioms naturalRow_normalize
#print axioms naturalRow_normalize_matrix

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
