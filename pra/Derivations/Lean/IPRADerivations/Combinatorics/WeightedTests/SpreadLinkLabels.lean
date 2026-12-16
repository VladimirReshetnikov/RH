import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueKernel
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueCount

/-! A finite bound for the number of scalar elements in a fixer.
A selected element is recovered from its label, encoding the tuple
of scalar residues and the reduced Bessel group element. Labels may
be reused away from the selected set. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkLabels

open_ipra
open SpreadResidueKernel (spike spike_at spike_sum)
open SpreadResidueCount (total restrict_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stores (save load f h : PTm 2) (N z u x s : PTm n) :=
  let i := inst2 save s x
  lt i N ⋏ le (inst2 h s u*inst2 f s z) (eqb (inst2 load i x) s)

def labels (save load f h : PTm 2) (N G z u x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ stores save load f h (Syn.shift N) (Syn.shift z)
    (Syn.shift u) (Syn.shift x) (var 0)) ⋏
  .all (lt (var 0) (Syn.shift N) ⟶ lt (inst2 load (var 0) (Syn.shift x)) (Syn.shift G))

ipra_subst stores
ipra_subst labels [Syn.subst_shift,Syn.shift_subst]

private def graph (load : PTm 2) : PTm 3 := eqb (inst2 load (var 0) (var 2)) (var 1)

private theorem graph_at (load : PTm 2) (i s x : PTm n) :
    inst3 (graph load) i s x = eqb (inst2 load i x) s := by
  change Syn.subst ![i,s,x] (graph load) = _
  simp only [graph,subst_eqb,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem selected (save load f h : PTm 2) (N z u x s : PTm n)
    (e : Γ ⊢[PRAAx] stores save load f h N z u x s) :
    Γ ⊢[PRAAx] le (inst2 h s u*inst2 f s z) (inst2 (pB (graph load)) s (pairT N x)) := by
  ipra_rw [pB_at _ _ _ _]
  refine le_trans ?_ (sum_term_le _ e.andE₁)
  rw [inst2_colB,graph_at]
  ipra_rw [fst_pair _ _,snd_pair _ _]
  exact e.andE₂

theorem count (save load f h : PTm 2) (N G z u x : PTm n)
    (e : Γ ⊢[PRAAx] labels save load f h N G z u x) :
    Γ ⊢[PRAAx] le (total f h G z u) N := by
  have t : Γ ⊢[PRAAx] ap2 (sumF (oB (graph load))) N (pairT G x) ≐ N := by
    refine Prf.eqTrans ?_ (sum_one_body N zero)
    apply sum_congr_bounded
    ipra_enter [hi]
    have r := e.andE₂.allOpen.wk.impE hi
    rw [show ∀ (i x : PTm (n+1)), inst2 (one : PTm 2) i x = one by simp [inst2]]
    refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (spike_sum _ _ r))
    apply sum_congr_bounded
    ipra_enter [_hs]
    rw [inst2_rowB,graph_at,spike_at]
    ipra_rw [fst_pair _ _,snd_pair _ _]
  have k := (fubini (graph load) N G x).eqSymm.eqTrans t
  refine le_congr (.eqRefl _) k ?_
  unfold total
  ipra_sum_lin on G [hs]
  ipra_rw [restrict_at f h _ _ _]
  exact selected save load f h _ _ _ _ _ (e.andE₁.allOpen.wk.impE hs)

#print axioms count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkLabels
