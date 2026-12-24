import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Core.ClockedDescent
import IPRADerivations.Foundations.Table

/-! # A sequence of matrices whose entries are finite rational sums

One binary term reads the summation index and a tuple containing the
two matrix indices, the stage and the persistent parameter. Specializing
the tuple gives a list with the original persistent parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalSumTable

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell table table_lookup subst_table)
open RationalFiniteSum (sum subst_sum)

def data {n : ℕ} (i j t y : PTm n) := pairT i (pairT j (pairT t y))
ipra_subst data [subst_pairT]

def bind (B : PTm 2) (z : PTm 1) : PTm 2 := inst2 B (var 0) (inst1 z (var 1))

theorem bind_at {n : ℕ} (B : PTm 2) (z : PTm 1) (l y : PTm n) :
    inst2 (bind B z) l y = inst2 B l (inst1 z y) := by
  unfold bind
  rw [inst2]
  simp only [subst_inst2,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem sum_bind {Γ : List (Fm PTm 1)} (B : PTm 2) (z N : PTm 1) :
    Γ ⊢[PRAAx] sum B N z ≐ sum (bind B z) N (var 0) := by
  suffices h : Γ ⊢[PRAAx] sum B N (inst1 z (var 0)) ≐ sum (bind B z) N (var 0) by
    simpa only [inst1_var] using h
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hl] using [subst_inst2,subst_inst1]
  rw [bind_at]
  exact .eqRefl _

def entries (B : PTm 2) (N : PTm 1) : PTm 3 :=
  sum B (inst1 N (sndT (var 2))) (pairT (var 0) (pairT (var 1) (var 2)))

def matrices (B : PTm 2) (N r s : PTm 1) : PTm 2 :=
  table (entries B N) (inst1 r (var 1)) (inst1 s (var 1)) (pairT (var 0) (var 1))

def terms (B : PTm 2) (t i j : PTm 1) : PTm 2 := bind B (data i j t (var 0))

theorem terms_at (B : PTm 2) (t i j l : PTm 1) :
    inst2 (terms B t i j) l (var 0) = inst2 B l (data i j t (var 0)) := by
  rw [terms,bind_at,inst1_var]

theorem cell_sum {Γ : List (Fm PTm 1)} (B : PTm 2) (t N : PTm 1) {r s i j : PTm 1}
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (inst2 (matrices B N r s) t (var 0)) i j ≐ sum (terms B t i j) N (var 0) := by
  simp only [matrices,inst2,subst_table,subst_inst1,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
  refine (table_lookup (entries B N) _ _ _ _ _ hi hj).eqTrans ?_
  simp only [entries,subst_sum,subst_inst1,subst_sndT,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have e := ClockedDescent.inst1_congr (Γ := Γ) N (snd_pair t (var 0))
  rw [inst1_var] at e
  exact (RationalSumSegments.sum_congr B e (.eqRefl _)).eqTrans (sum_bind _ _ _)

#print axioms bind_at
#print axioms sum_bind
#print axioms terms_at
#print axioms cell_sum

end LeanProofs.IPRA.Analysis.RationalSumTable
