import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainUnit

/-! # Including a single global factor in a strict triangular product

A triangle of side at least two contains (0,0). Multiplying that
entry alone by Z multiplies the full product by Z and preserves
regularity when Z is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalLiftChainExchange

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_trans rationalEq_recode
  rationalEq_multiply_congr multiply_one_left multiply_one_right)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalMatrixAlgebra (condVal subst_condVal condVal_one condVal_zero isEq subst_isEq
  isEq_cases isEq_of_eq isEq_of_ne)
open RationalPrimeValuation (nonzero subst_nonzero value_multiply)
open RationalPrimeValuationOrder (value_one)
open private triBody inst2_triBody from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

variable {n : ℕ} {Γ : List (Fm PTm n)} {Z : PTm 1} {C : PTm 3} {i j m x : PTm n}

def corner (Z : PTm 1) : PTm 3 :=
  condVal (isEq zero (var 0 + var 1)) (inst1 Z (var 2)) scalarOne

theorem corner_at (Z : PTm 1) (i j x : PTm n) :
    inst3 (corner Z) i j x = condVal (isEq zero (i+j)) (inst1 Z x) scalarOne := by
  simp only [corner,inst3,subst_condVal,subst_isEq,PTm.subst_add,PTm.subst_zero,subst_inst1,
    subst_scalarOne,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

theorem corner_origin (Z : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] inst3 (corner Z) zero zero x ≐ inst1 Z x := by
  rw [corner_at]
  exact condVal_one (isEq_of_eq (zero_add zero).eqSymm)

theorem corner_off (Z : PTm 1) (x : PTm n) (h : Γ ⊢[PRAAx] le one (i+j)) :
    Γ ⊢[PRAAx] inst3 (corner Z) i j x ≐ scalarOne := by
  rw [corner_at]
  exact condVal_zero (isEq_of_ne (Common.ne_of_lt h))

theorem corner_nonzero (i j : PTm n) (hz : Γ ⊢[PRAAx] nonzero (inst1 Z x)) :
    Γ ⊢[PRAAx] nonzero (inst3 (corner Z) i j x) := by
  rw [corner_at]
  refine .orE (isEq_cases zero (i+j)) ?_ ?_
  · ipra_rw [condVal_zero Prf.hyp0] using [subst_nonzero]
    exact (value_one two prime_two).andE₁
  · ipra_rw [condVal_one Prf.hyp0] using [subst_nonzero]
    exact hz.wk

theorem corner_regular (hz : Γ ⊢[PRAAx] nonzero (inst1 Z x))
    (h : Γ ⊢[PRAAx] triangleRegular C m x) :
    Γ ⊢[PRAAx] triangleRegular (multiply (corner Z) C) m x := by
  refine .allI (.impI (.allI (.impI ?_)))
  have sw := hz.shift
  simp only [Fm.shift,subst_nonzero,subst_inst1] at sw
  have w : lt (var 0) (Syn.shift m) :: Γ.map Fm.shift ⊢[PRAAx] nonzero (inst1 Z (Syn.shift x)) := sw.wk
  have sw' := w.shift
  simp only [Fm.shift,Syn.shift,subst_nonzero,subst_inst1] at sw'
  rw [inst3,subst_multiply]
  exact (value_multiply two _ _ prime_two (corner_nonzero _ _ sw'.wk)
    ((h.allOpen.wk.impE Prf.hyp0).allOpen.wk.impE Prf.hyp0)).andE₁

private theorem drop_unit (a : PTm n) : Γ ⊢[PRAAx] rationalEq (multiply a scalarOne) a :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_right a)) (rationalEq_recode a)

theorem corner_row (Z : PTm 1) (k x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (rowProd (corner Z) zero (succ k) x) (inst1 Z x) := by
  ipra_induct k (trivial) using [subst_rationalEq,subst_rowProd,subst_inst1]
  · ipra_rw [rowProd_succ,rowProd_zero,corner_origin] using [subst_rationalEq,subst_multiply]
    exact rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _)
  · ipra_step [ih] using [subst_rationalEq,subst_rowProd,subst_inst1]
    ipra_scope j sh Δ
    have hp : Δ ⊢[PRAAx] le one (zero+succ j) :=
      le_congr (.eqRefl _) (zero_add _).eqSymm (Common.one_le_succ _)
    ipra_rw [rowProd_succ,corner_off Z (sh x) hp] using [subst_rationalEq,subst_multiply]
    exact rationalEq_trans (drop_unit _) ih

private theorem later_row (Z : PTm 1) (m x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] rationalEq (rowProd (corner Z) i m x) scalarOne := by
  refine rationalEq_trans (rowProd_eq (g := scalarOne) ?_) (rationalEq_of_eq (rowProd_ones _ _ _))
  ipra_enter [_hj] with [hi] using [subst_scalarOne]
  simp only [inst3,subst_scalarOne]
  exact rationalEq_of_eq (corner_off Z _ (le_trans hi (le_add_right _ _)))

theorem corner_tail (Z : PTm 1) (k x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (triProd (corner Z) one k x) scalarOne := by
  refine rationalEq_trans (ratProd_congr_bounded _ scalarOne k _ x ?_)
    (rationalEq_of_eq (ratProd_ones k x))
  ipra_enter [_hj] using [subst_pairT]
  refine rationalEq_trans (rationalEq_of_eq (inst2_triBody _ _ _ _ _)) ?_
  simp only [inst2,subst_scalarOne]
  exact later_row _ _ _ (le_add_right _ _)

theorem corner_product (Z : PTm 1) (x : PTm n) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] rationalEq (triProd (corner Z) zero m x) (inst1 Z x) := by
  have h := Common.pos_of_one_le (le_trans Common.one_le_two hm)
  have h' := Common.pos_of_one_le (Common.le_of_lt_succ (a := one)
    (le_congr (.eqRefl two) h hm))
  ipra_rw [h,h'] using [subst_rationalEq,subst_triProd]
  exact rationalEq_trans (triProd_succ _ _ _ _)
    (rationalEq_trans (rationalEq_multiply_congr (corner_row Z _ x) (corner_tail Z _ x)) (drop_unit _))

theorem product_with_corner (Z : PTm 1) (C : PTm 3) (x : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] rationalEq (triProd (multiply (corner Z) C) zero m x)
      (multiply (inst1 Z x) (triProd C zero m x)) :=
  rationalEq_trans (triProd_mul _ _ _ _ _)
    (rationalEq_multiply_congr (corner_product Z x hm) (rationalEq_refl _))

#print axioms corner_nonzero
#print axioms corner_regular
#print axioms corner_product
#print axioms product_with_corner

end LeanProofs.IPRA.Analysis.RationalLiftChainExchange
