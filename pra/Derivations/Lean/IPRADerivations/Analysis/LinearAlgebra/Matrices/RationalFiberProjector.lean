import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalModelRestriction

/-! # Projectors of matrices supported on matching fibers

If each column is supported on the rows with its own label, every
diagonal operator constant on fibers preserves the column span and
its orthogonal complement. Consequently the orthogonal projector
and its complement have no entries between different fibers. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalFiberProjector

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalCyclicAction (commutes flip)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  multiply_rationalEq_congr multiply_zero_left multiply_zero_right multiply_one_left rationalEq_recode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGramDiagonal (weightList weight_read subst_weightList)
open RationalIndependentColumns (complement selectedProjector commutes_selected commute_complement)
open RationalMatrixAlgebra
open RationalMatrixFamilies (rowBody row_at supportedOn)
open private transpose_diagMat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {A M N z w i j : PTm n} {row col : PTm 2}

def rowSupport (row col : PTm 2) (A N z w i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    neg (inst2 row (Syn.shift i) (Syn.shift z) ≐ inst2 col (var 0) (Syn.shift w)) ⟶
    rationalEq (cell (Syn.shift A) (Syn.shift i) (var 0)) scalarZero)

def fibers (row col : PTm 2) (A M N z w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    rowSupport row col (Syn.shift A) (Syn.shift N) (Syn.shift z) (Syn.shift w) (var 0))

ipra_subst rowSupport [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_scalarZero,
  subst_cell,subst_inst2]
ipra_subst fibers [Syn.shift_subst,Syn.subst_shift,subst_rowSupport]

theorem fibers_at (h : Γ ⊢[PRAAx] fibers row col A M N z w)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (miss : Γ ⊢[PRAAx] neg (inst2 row i z ≐ inst2 col j w)) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) scalarZero := by
  have r : Γ ⊢[PRAAx] rowSupport row col A N z w i := by
    ipra_elim h at i with [hi] using [fibers,subst_rowSupport]
  ipra_elim r at j with [hj,miss] using [rowSupport,subst_rationalEq,subst_scalarZero,subst_cell,
    subst_inst2]

theorem intertwines (h : Γ ⊢[PRAAx] fibers row col A M N z w) :
    let R := diagMat M (weightList row M z)
    let C := diagMat N (weightList col N w)
    Γ ⊢[PRAAx] matEq (matMul R A M M N) (matMul A C M N N) M N := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [h] using [subst_fibers,subst_rationalEq,subst_cell,
    subst_matMul,subst_diagMat,subst_weightList]
  ipra_scope [i,j] sh _ shifting [z,w]
  refine rationalEq_trans (matMul_diag_left _ _ _ _ _ _ hi hj)
    (rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_symm (matMul_diag_right _ _ _ _ _ _ hi hj)))
  refine (multiply_congr (weight_read row _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (multiply_congr (.eqRefl _) (weight_read col _ _ _ hj)).eqSymm
  ipra_cases eq_or_ne (inst2 row i z') (inst2 col j w') as [hit,miss] with [h,hi,hj]
  · exact (multiply_congr (natCode_congr hit) (.eqRefl _)).eqTrans (multiply_commutative _ _)
  have e := fibers_at h hi hj miss
  exact (multiply_rationalEq_congr (rationalEq_refl _) e).eqTrans
    ((multiply_zero_right _).eqTrans ((multiply_zero_left _).eqSymm.eqTrans
      (multiply_rationalEq_congr e (rationalEq_refl _)).eqSymm))

theorem projector_commutes (h : Γ ⊢[PRAAx] fibers row col A M N z w) :
    Γ ⊢[PRAAx] commutes (selectedProjector (identityMat M) A M N)
      (diagMat M (weightList row M z)) M :=
  commutes_selected (intertwines h)
    (matEq_trans (matMul_congr_left A M M N (transpose_diagMat _ _)) (intertwines h))

theorem entry_zero {P : PTm n}
    (c : Γ ⊢[PRAAx] commutes P (diagMat M (weightList row M z)) M)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M)
    (a : Γ ⊢[PRAAx] inst2 row i z ≐ one) (b : Γ ⊢[PRAAx] inst2 row j z ≐ zero) :
    Γ ⊢[PRAAx] rationalEq (cell P i j) scalarZero := by
  have e := rationalEq_trans (rationalEq_symm (matMul_diag_left _ _ _ _ _ _ hi hj))
    (rationalEq_trans (matEq_at (flip c) hi hj) (matMul_diag_right _ _ _ _ _ _ hi hj))
  have left := (multiply_congr (Γ := Γ) ((weight_read row M z i hi).eqTrans
    (natCode_congr a)) (.eqRefl (cell P i j))).eqTrans (multiply_one_left _)
  have right := (multiply_congr (Γ := Γ) (.eqRefl (cell P i j)) ((weight_read row M z j hj).eqTrans
    (natCode_congr b))).eqTrans (multiply_zero_right _)
  exact rationalEq_trans (rationalEq_symm (rationalEq_recode _))
    (rationalEq_trans (rationalEq_of_eq left.eqSymm) (rationalEq_trans e (rationalEq_of_eq right)))

def indicator (row : PTm 2) : PTm 2 :=
  isEq (inst2 row (var 0) (fstT (var 1))) (sndT (var 1))

theorem indicator_at (row : PTm 2) (i z a : PTm n) :
    Γ ⊢[PRAAx] inst2 (indicator row) i (pairT z a) ≐ isEq (inst2 row i z) a := by
  ipra_eval [indicator,subst_isEq,subst_inst2]
  exact isEq_congr (congrInst2 row (.eqRefl _) (fst_pair z a)) (.eqRefl _)

theorem complement_supported {a : PTm n}
    (h : Γ ⊢[PRAAx] fibers (indicator row) col A M N (pairT z a) w)
    (hi : Γ ⊢[PRAAx] lt i M) (hit : Γ ⊢[PRAAx] inst2 row i z ≐ a) :
    let C := complement (selectedProjector (identityMat M) A M N) M
    Γ ⊢[PRAAx] supportedOn rowBody row M (pairT C i) z a := by
  intro C
  have e : Γ ⊢[PRAAx] commutes C (diagMat M (weightList (indicator row) M (pairT z a))) M :=
    flip (commute_complement (flip (projector_commutes h)))
  unfold supportedOn
  ipra_enter [hj,miss] with [hi,hit,e] using [subst_inst2,subst_rationalEq,
    GaussianRationalSyntheticBounds.subst_natCode,RationalCyclicAction.subst_commutes,
    subst_diagMat,subst_weightList]
  exact rationalEq_trans (rationalEq_of_eq (row_at _ _ _)) (entry_zero e hi hj
    ((indicator_at _ _ _ _).eqTrans (isEq_of_eq hit))
    ((indicator_at _ _ _ _).eqTrans (isEq_of_ne miss)))

#print axioms projector_commutes
#print axioms complement_supported

end LeanProofs.IPRA.Analysis.RationalFiberProjector
