import IPRADerivations.Core.LogicTactics
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueInjection

/-! Count the fibers of a finite labelling. The sum of the fiber
sizes is at most the domain size. An exact equality holds when
all labels occur inside the chosen range. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers

open_ipra
open SpreadResidueKernel (spike spike_at spike_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def graph (tag : PTm 2) : PTm 3 :=
  eqb (inst2 tag (var 0) (var 2)) (var 1)

def count (tag : PTm 2) (N j x : PTm n) :=
  ap2 (sumF (colB (graph tag))) N (pairT j x)

def total (tag : PTm 2) (N J x : PTm n) :=
  ap2 (sumF (pB (graph tag))) J (pairT N x)

def covers (tag : PTm 2) (N J x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (inst2 tag (var 0) (Syn.shift x)) (Syn.shift J))

ipra_subst count
ipra_subst total
ipra_subst covers [Syn.subst_shift,Syn.shift_subst]

theorem graph_at (tag : PTm 2) (i j x : PTm n) :
    inst3 (graph tag) i j x = eqb (inst2 tag i x) j := by
  change Syn.subst ![i,j,x] (graph tag) = _
  simp only [graph,subst_eqb,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem column_at (tag : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (graph tag)) i (pairT j x) ≐ eqb (inst2 tag i x) j := by
  rw [inst2_colB,graph_at]
  ipra_rw [fst_pair _ _,snd_pair _ _]

theorem count_at (tag : PTm 2) (N j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (graph tag)) j (pairT N x) ≐ count tag N j x :=
  pB_at _ _ _ _

theorem spike_le (a N : PTm n) : Γ ⊢[PRAAx] le (ap2 (sumF spike) N a) one := by
  ipra_rcases lt_or_le a N as h | h
  · exact le_congr (spike_sum _ _ h).eqSymm (.eqRefl _) (le_refl _)
  · have e : le N a :: Γ ⊢[PRAAx] ap2 (sumF spike) N a ≐ zero := by
      refine Prf.eqTrans ?_ (sum_delta_zero (one : PTm 2) (x := zero) h)
      apply sum_congr_bounded
      ipra_enter [_i]
      rw [spike_at,inst2_dB]
      simp only [show ∀ (x y : PTm (n+1)), inst2 (one : PTm 2) x y = one by simp [inst2]]
      ipra_rw [fst_pair _ _]
      ipra_ring
    exact le_congr e.eqSymm (.eqRefl _) (zero_le _)

theorem row_at (tag : PTm 2) (J i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (graph tag)) i (pairT J x) ≐ ap2 (sumF spike) J (inst2 tag i x) := by
  refine (oB_at _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_i]
  rw [inst2_rowB,graph_at,spike_at]
  ipra_rw [fst_pair _ _,snd_pair _ _]

theorem at_most (tag : PTm 2) (N J x : PTm n) :
    Γ ⊢[PRAAx] le (total tag N J x) N := by
  refine le_congr (fubini (graph tag) N J x) (sum_one_body N zero) ?_
  ipra_sum_lin on N [_i]
  exact le_congr (row_at _ _ _ _).eqSymm (.eqRefl _) (spike_le _ _)

theorem partition (tag : PTm 2) (N J x : PTm n) (h : Γ ⊢[PRAAx] covers tag N J x) :
    Γ ⊢[PRAAx] total tag N J x ≐ N := by
  refine (fubini (graph tag) N J x).eqSymm.eqTrans (Prf.eqTrans ?_ (sum_one_body N zero))
  apply sum_congr_bounded
  ipra_enter [hi]
  rw [show ∀ (i x : PTm (n+1)), inst2 (one : PTm 2) i x = one by simp [inst2]]
  exact (row_at _ _ _ _).eqTrans (spike_sum _ _ (h.allOpen.wk.impE hi))

#print axioms partition
#print axioms at_most

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers
