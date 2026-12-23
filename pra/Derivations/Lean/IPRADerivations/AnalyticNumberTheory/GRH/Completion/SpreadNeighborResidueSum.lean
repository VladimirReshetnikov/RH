import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianScalarResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDualChart
import IPRADerivations.Core.InductTactics

/-! A common-denominator scalar reading survives a finite sum.
Carry both numerator parts explicitly so the induction remains
quantifier free. Only the final congruence forgets them. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborResidueSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open SpreadNeighborNumerator (reads subst_reads)
open SpreadNeighborDualChart (congruent)
open SpreadNeighborScalar (zero_read)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem forget {q D a b r : PTm n} (h : Γ ⊢[PRAAx] reads q D a b r) :
    Γ ⊢[PRAAx] congruent q D r := by
  refine .exI (pairT a b) ?_
  ipra_ind_simp [subst_reads]
  simp [Syn.inst_zero,Syn.subst_inst_shift]
  ipra_rw [fst_pair,snd_pair] using [subst_reads]
  exact h

theorem collect (T A B R : PTm 2) (N x y z D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      reads (inst2 T (var 0) (Syn.shift x)) (Syn.shift D)
        (inst2 A (var 0) (Syn.shift y)) (inst2 B (var 0) (Syn.shift y))
        (inst2 R (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] reads (sum T N x) D (ap2 (sumF A) N y) (ap2 (sumF B) N y) (ap2 (sumF R) N z) := by
  ipra_induct_upto N (⟨trivial,trivial⟩) using [subst_reads,subst_sum]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero,sum_zero,sum_zero,sum_zero] using [subst_reads]
    exact zero_read hd
  · ipra_step [ih,hj] with [hd] using [subst_reads,subst_sum]
    ipra_rw [GaussianRationalFiniteSum.sum_succ,sum_succ',sum_succ',sum_succ'] using [subst_reads]
    exact SpreadNeighborScalar.add hd ih (h.allOpen.wk2.impE hj)

#print axioms collect
#print axioms forget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborResidueSum
