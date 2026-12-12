import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueAxes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueCount

/-! Average over the second test vector at fixed first test vector y.
The column counts come from finite linear forms, and the row bounds
from the positive-type inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueMean

open_ipra
open SpreadResidueKernel (spike spike_at spike_sum)
open SpreadResidueOrbit (evaluate hits vanishes_at subst_evaluate subst_hits)
open SpreadResidueAxes (query limit subst_query subst_limit)
open SpreadResidueCount (weighted weighted_at successes total regular exact_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def array (D X Y : PTm 2) : PTm 3 :=
  eqb zero (evaluate D X Y (var 1) (query (fstT (var 2)) (var 0) (sndT (var 2))))

theorem array_at (D X Y : PTm 2) (v s y z : PTm n) :
    Γ ⊢[PRAAx] inst3 (array D X Y) v s (pairT y z) ≐
      eqb zero (evaluate D X Y s (query y v z)) := by
  change Γ ⊢[PRAAx] Syn.subst ![v,s,pairT y z] (array D X Y) ≐ _
  simp only [array,subst_eqb,PTm.subst_zero,subst_evaluate,subst_query,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_evaluate,subst_query]

theorem row (w D X Y : PTm 2) (G v u y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (weighted w (array D X Y))) v (pairT G (pairT u (pairT y z))) ≐
      hits w D X Y G u (query y v z) := by
  refine (oB_at _ _ _ _).eqTrans ?_
  unfold hits
  apply sum_congr_bounded
  ipra_enter [_hs] using [subst_query]
  rw [inst2_rowB]
  ipra_rw [fst_pair _ _,snd_pair _ _,weighted_at w _ _ _ _ _,array_at D X Y _ _ _ _,
    vanishes_at w D X Y _ _ _] using [subst_query,subst_evaluate]

def bounded (w D X Y : PTm 2) (G M q u y z A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    le (Syn.shift q * hits w D X Y (Syn.shift G) (Syn.shift u) (query (Syn.shift y) (var 0) (Syn.shift z)))
      (limit (Syn.shift q) (ap2 (sumF w) (Syn.shift G) (Syn.shift u)) (Syn.shift A) (Syn.shift y) (var 0)))

ipra_subst bounded [Syn.subst_shift,Syn.shift_subst]

theorem sum_bound (w D X Y : PTm 2) (G M q u y z A : PTm n)
    (h : Γ ⊢[PRAAx] bounded w D X Y G M q u y z A) :
    let T := ap2 (sumF w) G u
    Γ ⊢[PRAAx] le (q*successes w (array D X Y) G M u (pairT y z))
      (M*T+pred q*(M*(eqb zero y*T)+ap2 (sumF spike) M zero*T+M*A)) := by
  dsimp only [successes]
  ipra_sum_lin on M [hv]
  rw [spike_at]
  ipra_rw [row w D X Y _ _ _ _ _] using [subst_query,subst_hits]
  have r := h.allOpen.wk.impE hv
  exact r

theorem mean (w D X Y K : PTm 2) (G M q u y z A : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pred q)) (hM : Γ ⊢[PRAAx] le one M)
    (e : Γ ⊢[PRAAx] regular (array D X Y) K G M q (pairT y z))
    (h : Γ ⊢[PRAAx] bounded w D X Y G M q u y z A) :
    let T := ap2 (sumF w) G u
    Γ ⊢[PRAAx] le (M*total w K G u (pairT y z)) (M*(eqb zero y*T)+T+M*A) := by
  dsimp only
  have b := sum_bound w D X Y G M q u y z A h
  have t := exact_weight w K _ _ _ _ u _ e
  have s := spike_sum (Γ := Γ) zero M hM
  apply Common.mul_cancel_le hq
  ipra_rw [t,s] at b using [SpreadResidueCount.subst_successes,SpreadResidueCount.subst_total]
  ipra_le sl b

#print axioms mean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueMean
