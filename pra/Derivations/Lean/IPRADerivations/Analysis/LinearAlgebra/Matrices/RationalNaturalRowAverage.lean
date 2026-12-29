import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalProduct

/-! # Averaging a column constant on the support of a natural row

Each positive weight sees the same value a. An entry of the column
outside the support may be any rational code. The product entry is
the canonical code of the total weight times a. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalRowSpanGaussianEmbedding (columnBody)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_zero_left)
open RationalSignedInteger (natCode subst_natCode natCode_congr natCode_multiply natural_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {A B M m K i j l x a c : PTm n}

def constantOnRow (f : PTm 2) (B m j x a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (inst2 f (var 0) (Syn.shift x) ≐ zero) ⟶
    cell (Syn.shift B) (var 0) (Syn.shift j) ≐ natCode (Syn.shift a))

ipra_subst constantOnRow [subst_cell,subst_natCode,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem constantOnRow_at (h : Γ ⊢[PRAAx] constantOnRow f B m j x a)
    (hl : Γ ⊢[PRAAx] lt l m) (nz : Γ ⊢[PRAAx] neg (inst2 f l x ≐ zero)) :
    Γ ⊢[PRAAx] cell B l j ≐ natCode a := by
  ipra_elim h at l with [hl,nz] using [constantOnRow,subst_cell,subst_natCode,subst_inst2]

private theorem supported_term (row : Γ ⊢[PRAAx] naturalRow f A m i x)
    (col : Γ ⊢[PRAAx] constantOnRow f B m j x a) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] multiply (cell A i l) (cell B l j) ≐ natCode (inst2 f l x * a) := by
  refine (multiply_congr (naturalRow_at row hl) (.eqRefl _)).eqTrans ?_
  ipra_cases eq_or_ne (inst2 f l x) zero as [off,on] with [col,hl]
  · exact (multiply_congr (natCode_congr off) (.eqRefl _)).eqTrans
      ((multiply_zero_left _).eqTrans (natCode_congr (mul_eq_zero_of_left off)).eqSymm)
  exact (multiply_congr (.eqRefl _) (constantOnRow_at col hl on)).eqTrans (natCode_multiply _ _)

theorem naturalRow_average (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K)
    (row : Γ ⊢[PRAAx] naturalRow f A m i x) (mass : Γ ⊢[PRAAx] ap2 (sumF f) m x ≐ c)
    (col : Γ ⊢[PRAAx] constantOnRow f B m j x a) :
    Γ ⊢[PRAAx] cell (matMul A B M m K) i j ≐ natCode (c*a) := by
  have total : Γ ⊢[PRAAx] NaturalGram.dot f (var 1) m x a ≐ c*a := by
    unfold NaturalGram.dot
    refine (sum_scale_bounded _ f m a x _ ?_).eqTrans
      ((mul_comm _ _).eqTrans (congrMul mass (.eqRefl _)))
    ipra_enter [_hl]
    exact (NaturalGram.terms_at f (var 1) _ _ _).eqTrans (mul_comm _ _)
  refine (matMul_cell A B M m K i j hi hj).eqTrans (Prf.eqTrans ?_ (natCode_congr total))
  refine natural_sum columnBody (NaturalGram.terms f (var 1)) m
    (columnData B (entry A i) j) (pairT x a) ?_
  ipra_enter [hl] with [row,col] using [RationalFiniteSum.subst_term,subst_columnData,subst_entry,
    subst_natCode,subst_naturalRow,subst_constantOnRow]
  exact (matMul_term _ _ _ _ _).eqTrans ((supported_term row col hl).eqTrans
    (natCode_congr (NaturalGram.terms_at f (var 1) _ _ _).eqSymm))

#print axioms constantOnRow_at
#print axioms naturalRow_average

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
