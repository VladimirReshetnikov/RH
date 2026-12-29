import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTransport

/-! # Reading the coefficients from a companion evaluation

After i + 1 Horner steps, row i contains the coefficients so far
and then zeros. The shift on rows and the new diagonal entry
produce the next row. In particular the last row reads every
coefficient of a polynomial of degree below the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23900

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add)
open RationalBlockTriangular (matAdd_at matMul_zero_right zeroMat_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_add_congr rationalEq_refl
  rationalEq_add_zero_left rationalEq_add_zero_right)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat constVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j m d v w : PTm n}

private def prefixCell (i j c v : PTm n) :=
  (le j i ⟶ rationalEq v c) ⋏ (lt i j ⟶ rationalEq v scalarZero)

ipra_subst prefixCell [subst_rationalEq,subst_scalarZero]

private theorem extend_prefix (F : PTm 2) (y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (e : Γ ⊢[PRAAx] rationalEq v (add (cell (scalarMat (inst2 F i y) m) i j) w))
    (h : Γ ⊢[PRAAx] (lt j i ⟶ rationalEq w (inst2 F j y)) ⋏ (le i j ⟶ rationalEq w scalarZero)) :
    Γ ⊢[PRAAx] prefixCell i j (inst2 F j y) v := by
  refine .andI ?_ (.impI ?_)
  · ipra_enter [l] with [hi,hj,e,h]
    ipra_cases (lt_or_le j i) as [prev,diag] with [l,hi,hj,e,h]
    · have neq : _ ⊢[PRAAx] neg (i ≐ j) := .impI ((Common.ne_of_lt prev.wk).impE Prf.hyp0.eqSymm)
      exact rationalEq_trans e (rationalEq_trans (rationalEq_add_congr
        (rationalEq_of_eq (diagMat_off _ _ _ _ hi hj neq)) (h.andE₁.impE prev)) (rationalEq_add_zero_left _))
    have eq := le_antisymm diag l
    refine rationalEq_trans e (rationalEq_trans (rationalEq_add_congr ?_ (h.andE₂.impE diag))
      (rationalEq_add_zero_right _))
    exact rationalEq_of_eq ((diagMat_diag _ _ _ _ hi hj eq).eqTrans
      ((constVec_at _ _ _ hi).eqTrans (congrInst2 F eq (.eqRefl _))))
  · have u : lt i j :: Γ ⊢[PRAAx] lt i j := .hyp0
    exact rationalEq_trans e.wk (rationalEq_trans (rationalEq_add_congr
      (rationalEq_of_eq (diagMat_off _ _ _ _ hi.wk hj.wk (Common.ne_of_lt u)))
      (h.wk.andE₂.impE (le_of_lt u))) (rationalEq_add_zero_left _))

private theorem accumulate (F : PTm 2) (A y : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hd : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] rationalEq (cell (scalarHorner F A m d y (succ i)) i j)
      (add (cell (scalarMat (inst2 F i y) m) i j)
        (cell (matMul A (scalarHorner F A m d y i) m m m) i j)) := by
  have e := scalarHorner_intertwines F y (le_trans hd (le_of_lt (b := succ d) (le_refl _)))
    (matEq_refl (Γ := Γ) (matMul A A m m m) m m)
  ipra_rw [scalarHorner_succ F A m y hd] using [subst_rationalEq,subst_cell]
  exact rationalEq_trans (rationalEq_of_eq (matAdd_at _ _ _ _ _ _ hi hj))
    (rationalEq_add_congr (rationalEq_refl _) (matEq_at e hi hj))

private theorem prefix_cell (F G : PTm 2) (x y : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hd : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] prefixCell i j (inst2 F j y)
      (cell (scalarHorner F (hornerCompanion G m x) m d y (succ i)) i j) := by
  ipra_binduct_upto i using [subst_prefixCell,subst_cell,subst_scalarHorner,subst_hornerCompanion,subst_inst2]
  · let A := hornerCompanion G m x
    have hm := le_trans (Common.one_le_succ i) hi
    have u := matEq_trans (matMul_congr_right A m m m (scalarHorner_zero F A m d y))
      (matMul_zero_right m m m A) (Γ := Γ)
    refine extend_prefix F y hm hj (accumulate F A y hm hj (zero_le d)) (.andI (.impI ?_) (.impI ?_))
    · exact le_lt_absurd _ (zero_le _) .hyp0
    exact (rationalEq_trans (matEq_at u hm hj) (rationalEq_of_eq (zeroMat_at _ _ _ _ hm hj))).wk
  ipra_step [ih,hk] with [hi,hj,hd] using [subst_prefixCell,subst_cell,subst_scalarHorner,
    subst_hornerCompanion,subst_inst2]
  ipra_scope k _ Δ shifting [x,y,d,m]
  have b := lt_of_le_of_lt hk hi
  let A := hornerCompanion G m' x'
  have r := hornerCompanion_mul G x' (scalarHorner F A m' d' y' (succ k)) b hj
  refine extend_prefix F y' b hj (accumulate F A y' b hj (le_trans hk hd)) (.andI (.impI ?_) (.impI ?_))
  · exact rationalEq_trans r.wk (ih.wk.andE₁.impE (Order.le_of_lt_succ .hyp0))
  exact rationalEq_trans r.wk (ih.wk.andE₂.impE .hyp0)

theorem hornerCompanion_read (F G : PTm 2) (x y : PTm n)
    (hd : Γ ⊢[PRAAx] lt d m) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] rationalEq (cell (scalarHorner F (hornerCompanion G m x) m d y (succ d)) d j)
      (inst2 F j y) :=
  (prefix_cell F G x y hd (lt_of_le_of_lt hj hd) (le_refl d)).andE₁.impE hj

#print axioms hornerCompanion_read

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
