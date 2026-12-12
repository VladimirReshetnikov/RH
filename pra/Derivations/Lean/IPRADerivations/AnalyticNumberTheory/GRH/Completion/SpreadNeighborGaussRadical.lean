import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStationary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueKernel

/-! Count stationary shifts by a covering of the radical of the
polar form. The decoder may have repetitions. Only a right inverse
on stationary shifts and a bound on the number of codes are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open SpreadResidueKernel (spike spike_at spike_sum)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def covers (E U V : PTm 2) (N R x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶ lt (inst2 V (var 0) (Syn.shift x)) (Syn.shift N)) ⋏
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (inst2 E (var 0) (Syn.shift x) ≐ zero) ⋎
    (le (inst2 E (var 0) (Syn.shift x)) one ⋏
      lt (inst2 U (var 0) (Syn.shift x)) (Syn.shift R) ⋏
      (inst2 V (inst2 U (var 0) (Syn.shift x)) (Syn.shift x) ≐ var 0)))

ipra_subst covers [Syn.subst_shift,Syn.shift_subst]

private def graph (V : PTm 2) : PTm 3 := eqb (inst2 V (var 1) (var 2)) (var 0)

private theorem graph_at (V : PTm 2) (i j x : PTm n) :
    inst3 (graph V) i j x = eqb (inst2 V j x) i := by
  change Syn.subst ![i,j,x] (graph V) = _
  simp only [graph,subst_eqb,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem columns (V : PTm 2) (N R x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      lt (inst2 V (var 0) (Syn.shift x)) (Syn.shift N))) :
    Γ ⊢[PRAAx] ap2 (sumF (pB (graph V))) R (pairT N x) ≐ R := by
  refine Prf.eqTrans ?_ (sum_one_body R zero)
  apply sum_congr_bounded
  ipra_enter [hj]
  rw [show ∀ (i x : PTm (n+1)), inst2 (one : PTm 2) i x = one by simp [inst2]]
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (spike_sum _ _ (h.allOpen.wk.impE hj)))
  apply sum_congr_bounded
  ipra_enter [_hi]
  rw [inst2_colB,graph_at,spike_at]
  ipra_rw [fst_pair,snd_pair]

private theorem hit (U V : PTm 2) (i R x : PTm n)
    (live : Γ ⊢[PRAAx] lt (inst2 U i x) R)
    (recover : Γ ⊢[PRAAx] inst2 V (inst2 U i x) x ≐ i) :
    Γ ⊢[PRAAx] le one (inst2 (oB (graph V)) i (pairT R x)) := by
  refine le_congr ?_ (oB_at _ _ _ _).eqSymm
    (term_le_sum (rowB (graph V)) (x := pairT i x) live)
  rw [inst2_rowB,graph_at]
  ipra_rw [fst_pair,snd_pair,eqb_of_eq recover]

theorem radical_count (E U V : PTm 2) (N R x : PTm n)
    (h : Γ ⊢[PRAAx] covers E U V N R x) :
    Γ ⊢[PRAAx] le (ap2 (sumF E) N x) R := by
  refine le_congr (.eqRefl _) ((fubini (graph V) N R x).eqTrans
    (columns V N R x h.andE₁)) (sum_le_params _ _ _ _ _ ?_)
  ipra_enter [hi]
  ipra_rcases h.andE₂.allOpen.wk.impE hi as z | ⟨a,b,c⟩
  · exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
  · exact le_trans a (hit U V _ _ _ b c)

theorem rare (E U V : PTm 2) (N R x C : PTm n)
    (h : Γ ⊢[PRAAx] covers E U V N R x)
    (size : Γ ⊢[PRAAx] le (two*C*C*R) N) :
    Γ ⊢[PRAAx] le (two*C*C*ap2 (sumF E) N x) N :=
  le_trans (mul_le_mul_left _ (radical_count E U V N R x h)) size

#print axioms rare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
