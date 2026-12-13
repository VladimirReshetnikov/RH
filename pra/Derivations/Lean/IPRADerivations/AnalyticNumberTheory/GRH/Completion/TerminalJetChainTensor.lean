import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialJet
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity

/-! The adjoint identity for a finite rational kernel. We work with
codes, so that the result is equality of canonical outputs of the
original rational sum programs. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open GaussianRationalFubini (rowBody columnBody row_entry column_entry)
open RationalSumLinearity (scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem value_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq a b :=
  RationalArgmin.rationalEq_congr (.eqRefl a) h (.eqRefl _)

theorem sum_eq (A B : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐ inst2 B (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] sum A N x ≐ sum B N y := by
  refine RationalFiniteSum.sum_ext _ _ _ _ _ ?_
  unfold RationalFiniteSum.termwiseEq
  ipra_enter [hi]
  exact value_eq (h.allOpen.wk.impE hi)

variable (L R : PTm 2) (K : PTm 3)

def first : PTm 3 := multiply (inst2 L (var 0) (var 2)) K
def second : PTm 3 := multiply K (inst2 R (var 1) (var 2))
def tensor : PTm 3 := first L (second R K)

theorem first_at (i j y : PTm n) :
    inst3 (first L K) i j y = multiply (inst2 L i y) (inst3 K i j y) := by
  simp only [first,inst3,subst_multiply,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem second_at (i j y : PTm n) :
    inst3 (second R K) i j y = multiply (inst3 K i j y) (inst2 R j y) := by
  simp only [second,inst3,subst_multiply,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem row_value (i M y : PTm n) :
    Γ ⊢[PRAAx] row (tensor L R K) i M y ≐ multiply (inst2 L i y) (row (second R K) i M y) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_inst2,subst_pairT]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ?_
  unfold tensor
  rw [first_at]
  exact (multiply_congr (.eqRefl _) (row_entry _ _ _ _).eqSymm).eqTrans
    (scaled_term _ _ _ _).eqSymm

theorem column_value (j N y : PTm n) :
    Γ ⊢[PRAAx] column (tensor L R K) j N y ≐ multiply (inst2 R j y) (column (first L K) j N y) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_inst2,subst_pairT]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ?_
  unfold tensor
  rw [first_at,second_at]
  refine (multiply_associative _ _ _).eqSymm.eqTrans ((multiply_commutative _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm
  refine multiply_congr (.eqRefl _) (Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm)
  rw [first_at]
  exact .eqRefl _

#print axioms sum_eq
#print axioms first_at
#print axioms second_at
#print axioms row_value
#print axioms column_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
