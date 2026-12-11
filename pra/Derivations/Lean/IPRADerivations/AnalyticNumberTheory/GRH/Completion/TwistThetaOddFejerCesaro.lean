import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFlatMatrixSum

/-! The square of signed differences groups into the successive
prefixes of the positive-frequency row minus the negative-frequency
row. Only the common vanishing of the zero modes is required. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFejerCesaro

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum sum_zero sum_succ)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open GaussianRationalFlatMatrixSum (flatSum flat_eq_row_first)
open GaussianRationalFubini (row column row_succ rowFirst row_first_succ column_first_succ row_first_zero_rows)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix (f g : PTm 2) : PTm 3 :=
  qsub (inst2 f (monus (var 0) (var 1)) (var 2)) (inst2 g (monus (var 1) (var 0)) (var 2))

def differenceBody (f g : PTm 2) : PTm 2 :=
  qsub (inst2 f (succ (var 0)) (var 1)) (inst2 g (succ (var 0)) (var 1))

def prefixBody (f g : PTm 2) : PTm 2 := sum (differenceBody f g) (var 0) (var 1)

theorem matrix_at (f g : PTm 2) (i j z : PTm n) :
    inst3 (matrix f g) i j z = qsub (inst2 f (monus i j) z) (inst2 g (monus j i) z) := by
  simp only [matrix, inst3, subst_qsub, subst_inst2, PTm.subst_monus, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

theorem difference_at (f g : PTm 2) (i z : PTm n) :
    inst2 (differenceBody f g) i z = qsub (inst2 f (succ i) z) (inst2 g (succ i) z) := by
  change Syn.subst ![i,z] (differenceBody f g) = _
  simp only [differenceBody, subst_qsub, subst_inst2, PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem prefix_at (f g : PTm 2) (j z : PTm n) :
    inst2 (prefixBody f g) j z = sum (differenceBody f g) j z := by
  simp only [prefixBody, inst2, subst_sum, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem boundary_entry (f g : PTm 2) (j z i : PTm n)
    (hf : Γ ⊢[PRAAx] inst2 f zero z ≐ qzero) (hg : Γ ⊢[PRAAx] inst2 g zero z ≐ qzero)
    (hi : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] qadd (inst3 (matrix f g) j i z) (inst3 (matrix f g) i j z) ≐
      inst2 (reverseBody (differenceBody f g)) i (GaussianRationalFiniteSumReversal.data j z) := by
  have idx := Common.monus_succ_of_lt hi
  have start : Γ ⊢[PRAAx] monus i j ≐ zero := le_of_lt hi
  have first := qsub_congr (congrInst2 f idx (.eqRefl z)) ((congrInst2 g start (.eqRefl z)).eqTrans hg)
  have second := qsub_congr ((congrInst2 f start (.eqRefl z)).eqTrans hf) (congrInst2 g idx (.eqRefl z))
  rw [matrix_at, matrix_at]
  refine (qadd_congr first second).eqTrans ?_
  have read := reverse_body_at (Γ := Γ) (differenceBody f g) i j z
  rw [difference_at] at read
  exact (by ipra_gauss_eq : Γ ⊢[PRAAx] _ ≐ qsub (inst2 f (succ (monus j (succ i))) z)
    (inst2 g (succ (monus j (succ i))) z)).eqTrans read.eqSymm

private theorem boundary (f g : PTm 2) (j z : PTm n)
    (hf : Γ ⊢[PRAAx] inst2 f zero z ≐ qzero) (hg : Γ ⊢[PRAAx] inst2 g zero z ≐ qzero) :
    Γ ⊢[PRAAx] qadd (row (matrix f g) j j z) (column (matrix f g) j j z) ≐ sum (differenceBody f g) j z := by
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (reverseBody (differenceBody f g)) j
    (GaussianRationalFiniteSumReversal.data j z)).eqTrans (sum_reverse _ _ _)
  ipra_qsum_congr [hi] with [hf, hg] using [Syn.shift, GaussianRationalFiniteSumReversal.subst_data]
  exact boundary_entry f g (Syn.shift j) (Syn.shift z) (var 0) hf hg hi

private theorem square_step (f g : PTm 2) (j z : PTm n)
    (hf : Γ ⊢[PRAAx] inst2 f zero z ≐ qzero) (hg : Γ ⊢[PRAAx] inst2 g zero z ≐ qzero) :
    Γ ⊢[PRAAx] rowFirst (matrix f g) (succ j) (succ j) z ≐
      qadd (rowFirst (matrix f g) j j z) (sum (differenceBody f g) j z) := by
  let m := matrix f g
  have columnAdd := (GaussianRationalFubini.fubini (Γ := Γ) m j (succ j) z).eqTrans
    ((column_first_succ m j j z).eqTrans (qadd_congr (GaussianRationalFubini.fubini m j j z).eqSymm (.eqRefl _)))
  have center : Γ ⊢[PRAAx] inst3 m j j z ≐ qsub qzero qzero := by
    unfold m
    rw [matrix_at]
    exact qsub_congr ((congrInst2 f (le_refl j) (.eqRefl z)).eqTrans hf)
      ((congrInst2 g (le_refl j) (.eqRefl z)).eqTrans hg)
  have rowAdd := (row_succ (Γ := Γ) m j j z).eqTrans (qadd_congr (.eqRefl _) center)
  have split := (row_first_succ (Γ := Γ) m j (succ j) z).eqTrans (qadd_congr columnAdd rowAdd)
  have edge := qadd_congr (.eqRefl (rowFirst m j j z)) (boundary f g j z hf hg)
  refine split.eqTrans ?_
  refine Prf.eqTrans ?_ edge
  unfold m
  ipra_gauss_eq

def squareLaw (f g : PTm 2) (j z : PTm n) : Fm PTm n :=
  rowFirst (matrix f g) j j z ≐ sum (prefixBody f g) j z
ipra_subst squareLaw

theorem cesaro (f g : PTm 2) (J z : PTm n) (hJ : Γ ⊢[PRAAx] le one J)
    (hf : Γ ⊢[PRAAx] inst2 f zero z ≐ qzero) (hg : Γ ⊢[PRAAx] inst2 g zero z ≐ qzero) :
    Γ ⊢[PRAAx] flatSum (matrix f g) J J z ≐ sum (prefixBody f g) J z := by
  have lift (k : PTm 2) (h : Γ ⊢[PRAAx] inst2 k zero z ≐ qzero) :
      Γ.map Fm.shift ⊢[PRAAx] inst2 k zero (Syn.shift z) ≐ qzero := by
    simpa only [Fm.shift, Fm.subst_eq, subst_inst2, PTm.subst_zero, GaussianRationalHorner.subst_qzero,
      Syn.shift] using h.shift
  have all : Γ ⊢[PRAAx] .all (squareLaw f g (var 0) (Syn.shift z)) := by
    ipra_qfind [subst_squareLaw]
    · exact (row_first_zero_rows (matrix f g) zero z).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
    · unfold squareLaw at *
      refine (square_step f g _ _ (lift f hf).wk (lift g hg).wk).eqTrans ?_
      refine Prf.eqTrans (qadd_congr Prf.hyp0 ?_)
        (GaussianRationalFiniteSum.sum_succ (prefixBody f g) _ _).eqSymm
      rw [prefix_at]
      exact .eqRefl _
  have paid : Γ ⊢[PRAAx] squareLaw f g J z := by
    simpa only [subst_squareLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE J
  exact (flat_eq_row_first _ _ _ _ hJ).eqTrans paid

#print axioms cesaro

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFejerCesaro
