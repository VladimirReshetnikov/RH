import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddCesaroPrefix
import IPRADerivations.Foundations.GuardedTotalization

/-! In a translated even period the two mode orientations have different
phases. The diagonal contributes one common value per prefix. Removing
it leaves the signed prefix with the second branch negated. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenModeCesaro

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open GaussianRationalFlatMatrixSum (flatSum flat_eq_row_first)
open GaussianRationalFubini (row column row_succ rowFirst row_first_succ column_first_succ row_first_zero_rows)
open GaussianRationalHorner (qadd qmul canonical)
open GaussianRationalMetric (qnegative subst_qnegative)
open GaussianRationalRiemannRefinement (weight constantBody constant_entry constant_sum)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TwistThetaFejerWeightedErrors (scaled_constant)
open TwistThetaOddFejerCesaro (differenceBody difference_at prefixBody prefix_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix (f g : PTm 2) : PTm 3 :=
  let i := var 0
  let j := var 1
  sel (eqb (monus i j) zero) (inst2 g (monus j i) (var 2)) (inst2 f (monus i j) (var 2))

def opposite (g : PTm 2) : PTm 2 := qnegative g

theorem matrix_at (f g : PTm 2) (i j z : PTm n) :
    inst3 (matrix f g) i j z =
      sel (eqb (monus i j) zero) (inst2 g (monus j i) z) (inst2 f (monus i j) z) := by
  simp only [matrix, inst3, sel, subst_eqb, subst_inst2, PTm.subst_monus, PTm.subst_zero, PTm.subst_add,
    PTm.subst_mul, PTm.subst_succ, one, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

theorem above (f g : PTm 2) (i j z : PTm n) (h : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] inst3 (matrix f g) i j z ≐ inst2 f (monus i j) z := by
  rw [matrix_at]
  exact sel_zero (eqb_zero_of_gt (Common.one_le_monus_of_lt j i h))

theorem below (f g : PTm 2) (i j z : PTm n) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] inst3 (matrix f g) i j z ≐ inst2 g (monus j i) z := by
  rw [matrix_at]
  exact sel_one (eqb_of_eq h)

theorem sum_at (f g : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (differenceBody f (opposite g)) i z ≐
      qadd (inst2 f (succ i) z) (inst2 g (succ i) z) := by
  have eq : inst2 (opposite g) (succ i) z = qnegative (inst2 g (succ i) z) := subst_qnegative _ _
  rw [difference_at, eq]
  ipra_gauss_eq

private theorem boundary (f g : PTm 2) (j z : PTm n) :
    Γ ⊢[PRAAx] qadd (row (matrix f g) j j z) (column (matrix f g) j j z) ≐
      sum (differenceBody f (opposite g)) j z := by
  let d := differenceBody f (opposite g)
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (reverseBody d) j
    (GaussianRationalFiniteSumReversal.data j z)).eqTrans (sum_reverse _ _ _)
  ipra_qsum_congr [hi] using [Syn.shift, GaussianRationalFiniteSumReversal.subst_data]
  ipra_scope i sh Δ shifting [j, z]
  let k := monus j' (succ i)
  have idx := Common.monus_succ_of_lt hi
  have left := (above f g j' i z' hi).eqTrans (congrInst2 f idx (.eqRefl z'))
  have right := (below f g i j' z' (le_of_lt hi)).eqTrans (congrInst2 g idx (.eqRefl z'))
  have read := (reverse_body_at (Γ := Δ) d i j' z').eqTrans (sum_at f g k z')
  exact (qadd_congr left right).eqTrans read.eqSymm

private theorem step (f g : PTm 2) (j z : PTm n) :
    Γ ⊢[PRAAx] rowFirst (matrix f g) (succ j) (succ j) z ≐
      qadd (rowFirst (matrix f g) j j z)
        (qadd (inst2 g zero z) (sum (differenceBody f (opposite g)) j z)) := by
  let m := matrix f g
  have columnAdd := (GaussianRationalFubini.fubini (Γ := Γ) m j (succ j) z).eqTrans
    ((column_first_succ m j j z).eqTrans (qadd_congr (GaussianRationalFubini.fubini m j j z).eqSymm (.eqRefl _)))
  have center := (below f g j j z (le_refl (Γ := Γ) j)).eqTrans (congrInst2 g (le_refl _) (.eqRefl z))
  have rowAdd := (row_succ (Γ := Γ) m j j z).eqTrans (qadd_congr (.eqRefl _) center)
  have split := (row_first_succ (Γ := Γ) m j (succ j) z).eqTrans (qadd_congr columnAdd rowAdd)
  refine split.eqTrans (Prf.eqTrans ?_ (qadd_congr (.eqRefl _) (qadd_congr (.eqRefl _) (boundary f g j z))))
  unfold m
  ipra_gauss_eq

def squareLaw (f g : PTm 2) (j z : PTm n) : Fm PTm n :=
  rowFirst (matrix f g) j j z ≐
    qadd (sum constantBody j (inst2 g zero z)) (sum (prefixBody f (opposite g)) j z)
ipra_subst squareLaw

theorem square_sum (f g : PTm 2) (J z : PTm n) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] flatSum (matrix f g) J J z ≐
      qadd (sum constantBody J (inst2 g zero z)) (sum (prefixBody f (opposite g)) J z) := by
  have all : Γ ⊢[PRAAx] .all (squareLaw f g (var 0) (Syn.shift z)) := by
    ipra_qfind [subst_squareLaw]
    · unfold squareLaw
      refine (row_first_zero_rows (matrix f g) zero z).eqTrans
        (Prf.eqTrans ?_ (qadd_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm (GaussianRationalFiniteSum.sum_zero _ _).eqSymm))
      ipra_gauss_eq
    · unfold squareLaw at *
      refine (step f g _ _).eqTrans ((qadd_congr Prf.hyp0 (.eqRefl _)).eqTrans ?_)
      refine Prf.eqTrans ?_ (qadd_congr (GaussianRationalFiniteSum.sum_succ constantBody _ _).eqSymm
        (GaussianRationalFiniteSum.sum_succ (prefixBody f (opposite g)) _ _).eqSymm)
      rw [prefix_at, constant_entry]
      ipra_gauss_eq
  have paid : Γ ⊢[PRAAx] squareLaw f g J z := by
    simpa only [subst_squareLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE J
  exact (flat_eq_row_first _ _ _ _ hJ).eqTrans paid

theorem cesaro (f g : PTm 2) (J z : PTm n) (hJ : Γ ⊢[PRAAx] le one J)
    (can : Γ ⊢[PRAAx] canonical (inst2 g zero z)) :
    Γ ⊢[PRAAx] qmul (weight one one J) (flatSum (matrix f g) J J z) ≐
      qadd (inst2 g zero z) (qmul (weight one one J) (sum (prefixBody f (opposite g)) J z)) := by
  have center := (qmul_congr (Γ := Γ) (.eqRefl (weight one one J)) (constant_sum (inst2 g zero z) J)).eqTrans
    (scaled_constant _ J hJ can)
  refine (qmul_congr (.eqRefl _) (square_sum f g J z hJ)).eqTrans ?_
  refine Prf.eqTrans ?_ (qadd_congr center (.eqRefl _))
  ipra_gauss_eq

#print axioms cesaro

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenModeCesaro
