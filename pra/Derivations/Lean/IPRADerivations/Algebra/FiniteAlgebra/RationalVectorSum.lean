import IPRADerivations.Algebra.FiniteAlgebra.RationalLinear
import IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorSumFold
import IPRADerivations.Core.InductTactics

/-! # Clearing a bounded sum of rational coordinate vectors

A common factor for all summands clears the sum. The two programs
may use different parameters and the empty sum has all coordinates zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (agreesAt subst_agreesAt)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply subst_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode subst_natCode)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold residue_vector_sum_fold_zero residue_vector_sum_fold_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def base : PTm 1 := rationalZero (fstT (var 0))
private def step (f : PTm 2) : PTm 3 :=
  rationalAdd (fstT (var 2)) (var 1) (inst2 f (var 0) (sndT (var 2)))

def rationalVectorSum (f : PTm 2) (m N x : PTm n) :=
  ap2 (rec2 base (step f)) N (pairT m x)
ipra_subst rationalVectorSum [subst_pairT]

theorem rational_vector_sum_zero (f : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] rationalVectorSum f m zero x ≐ rationalZero m := by
  refine (rec2_zero base (step f) (pairT m x)).eqTrans ?_
  ipra_eval [base,subst_rationalZero]

theorem rational_vector_sum_succ (f : PTm 2) (m N x : PTm n) :
    Γ ⊢[PRAAx] rationalVectorSum f m (succ N) x ≐
      rationalAdd m (rationalVectorSum f m N x) (inst2 f N x) := by
  refine (rec2_succ base (step f) N (pairT m x)).eqTrans ?_
  simp only [step,subst_rationalAdd,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change Γ ⊢[PRAAx] rationalAdd (fstT (pairT m x)) (rationalVectorSum f m N x)
    (inst2 f N (sndT (pairT m x))) ≐ _
  ipra_congr (rationalAdd (var 0) (var 1) (inst2 f (var 2) (var 3)) : PTm 4)
    with [fst_pair m x,.eqRefl (rationalVectorSum f m N x),.eqRefl N,snd_pair m x]

theorem cleared_table_congr {p k c m X Y A B : PTm n}
    (ex : Γ ⊢[PRAAx] X ≐ Y) (ea : Γ ⊢[PRAAx] A ≐ B)
    (h : Γ ⊢[PRAAx] clearedTable p k c m Y B) :
    Γ ⊢[PRAAx] clearedTable p k c m X A := by
  ipra_rw [ex,ea] using [subst_clearedTable]
  exact h

def clearedSummands (f g : PTm 2) (p k c m N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    clearedTable (Syn.shift p) (Syn.shift k) (Syn.shift c) (Syn.shift m)
      (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))
ipra_subst clearedSummands [Syn.subst_shift,Syn.shift_subst,subst_clearedTable,subst_inst2]

theorem cleared_vector_sum_at (f g : PTm 2) (p k c m N x y l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l m)
    (h : Γ ⊢[PRAAx] clearedSummands f g p k c m N x y) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) (entry (rationalVectorSum f m N x) l))
      (natCode (entry (residueVectorSumFold g (pw p k) m N y) l)) := by
  ipra_induct_upto N using [subst_agreesAt,subst_multiply,subst_natCode,subst_entry,
    subst_rationalVectorSum,subst_residueVectorSumFold,pw]
  · exact cleared_table_at _ _ _ _ _ _ _ (cleared_table_congr (rational_vector_sum_zero f _ _)
      (residue_vector_sum_fold_zero g _ _ _) (cleared_zero _ _ _ _ _ hp)) hl
  · ipra_step [ih,hi] with [hp,hl] using [subst_agreesAt,subst_multiply,subst_natCode,subst_entry,
      subst_rationalVectorSum,subst_residueVectorSumFold,pw]
    ipra_rw [rational_vector_sum_succ,residue_vector_sum_fold_succ] using
      [subst_agreesAt,subst_multiply,subst_entry,subst_natCode]
    exact cleared_add_at hp hl ih (cleared_table_at _ _ _ _ _ _ _ (h.allOpen.wk2.impE hi) hl)

theorem cleared_vector_sum (f g : PTm 2) (p k c m N x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] clearedSummands f g p k c m N x y) :
    Γ ⊢[PRAAx] clearedTable p k c m (rationalVectorSum f m N x)
      (residueVectorSumFold g (pw p k) m N y) := by
  unfold clearedTable
  ipra_enter [hl] with [hp,h] using [subst_prime,subst_clearedSummands,
    subst_rationalVectorSum,subst_residueVectorSumFold,pw]
  exact cleared_vector_sum_at f g _ _ _ _ _ _ _ _ hp hl h

#print axioms cleared_vector_sum_at
#print axioms rational_vector_sum_zero
#print axioms rational_vector_sum_succ
#print axioms cleared_table_congr
#print axioms cleared_vector_sum

end LeanProofs.IPRA.Algebra.FiniteAlgebra
