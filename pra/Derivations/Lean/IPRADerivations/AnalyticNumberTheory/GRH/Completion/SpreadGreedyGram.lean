import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramCovariance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramPreimage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedySequence

/-!
# Greedy selection with a computed Gram numerator

Use the packed parameter ⟨G−1,⟨d,z⟩⟩ for G translates of d columns.
The argument needs the rank update, the near-isometry estimate for
each translate, and the individual correlation estimates relative to
one common table. The aggregate first and second moments are derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGreedyGram

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadGramProjection (total subst_total)
open SpreadGramCovariance (covariance projection)
open SpreadGramPreimage (near sum_near)
open SpreadGreedySequence (chosen append history ranks cell rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (X : Coordinates) (R : PTm 2) : PTm 2 :=
  total X (inst2 R (var 0) (var 1)) (succ (fstT (var 1))*fstT (sndT (var 1)))
    (pairT (var 0) (var 1))

theorem numerator_read (X : Coordinates) (R : PTm 2) (c d y : PTm n)
    (width : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) :
    Γ ⊢[PRAAx] inst2 (numerator X R) c y ≐
      total X (inst2 R c y) (succ (fstT y)*d) (pairT c y) := by
  change Γ ⊢[PRAAx] Syn.subst ![c,y] (numerator X R) ≐ _
  simp only [numerator,subst_total,subst_inst2,PTm.subst_mul,PTm.subst_succ,subst_fstT,
    subst_sndT,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAp2 _ (.eqRefl _) (congrPairT (congrMul (.eqRefl _) width) (.eqRefl _))

def step (X : Coordinates) (q R B p inv : PTm 2) (E v d s A H L c y : PTm n) : Fm PTm n :=
  let r := inst2 R c y
  let r' := inst2 R (append q c y) y
  let g := succ (fstT y)
  le r r' ⋏ (r'+inst2 q (chosen q c y) (pairT c y) ≐ r+s) ⋏
    (lt ((E+one)*r) (E*v) ⟶ near X q g r d A H (pairT c y) ⋏
      covariance X B p inv g d L (pairT c y) y)

def observations (X : Coordinates) (q R B p inv : PTm 2)
    (K E v d s A H L y : PTm n) : Fm PTm n :=
  .all ((le (var 0) (Syn.shift K) ⟶ le (inst2 (ranks q R) (var 0) (Syn.shift y)) (Syn.shift v)) ⋏
    (lt (var 0) (Syn.shift K) ⟶ step X q R B p inv (Syn.shift E) (Syn.shift v) (Syn.shift d)
      (Syn.shift s) (Syn.shift A) (Syn.shift H) (Syn.shift L)
      (history q (var 0) (Syn.shift y)) (Syn.shift y)))

theorem cell_of_step (X : Coordinates) (q R B p inv : PTm 2) (E v d s A H V L c y : PTm n)
    (width : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hd : Γ ⊢[PRAAx] le one d)
    (hv : Γ ⊢[PRAAx] le one v) (hL : Γ ⊢[PRAAx] le v L)
    (hr : Γ ⊢[PRAAx] le (inst2 R c y) v)
    (ref : Γ ⊢[PRAAx] le (ap2 (sumF B) (d*(succ (fstT y)*d)) y) V)
    (obs : Γ ⊢[PRAAx] step X q R B p inv E v d s A H L c y) :
    Γ ⊢[PRAAx] cell q R (numerator X R) E v d s A H V c y := by
  unfold step at obs
  ipra_rcases obs as ⟨rise,rank,facts⟩
  unfold cell
  refine .andI ?_ (.andI rank (.impI ?_))
  · ipra_le sl rise with natEq rank
  · have data := facts.wk.impE Prf.hyp0
    have hN := Common.pos_mul (Common.succ_pos (fstT y)) (Common.pos_of_one_le hd)
    ipra_rw [numerator_read X R c d y width.wk]
    exact .andI (sum_near X q _ _ _ _ _ _ data.andE₁)
      (projection X B p inv _ _ _ _ _ _ _ (le_trans hr hL).wk
        (Common.pos_of_one_le (le_trans hv hL)).wk hN.wk ref.wk data.andE₂)

theorem rows_of_observations (X : Coordinates) (q R B p inv : PTm 2)
    (K E v d s A H V L y : PTm n)
    (width : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hd : Γ ⊢[PRAAx] le one d)
    (hv : Γ ⊢[PRAAx] le one v) (hL : Γ ⊢[PRAAx] le v L)
    (ref : Γ ⊢[PRAAx] le (ap2 (sumF B) (d*(succ (fstT y)*d)) y) V)
    (obs : Γ ⊢[PRAAx] observations X q R B p inv K E v d s A H L y) :
    Γ ⊢[PRAAx] rows q R (numerator X R) K E v d s A H V y := by
  unfold rows
  ipra_enter with [width,hd,hv,hL,ref]
  have row := obs.allOpen
  refine .andI row.andE₁ (.impI ?_)
  have hr := row.andE₁.wk.impE (le_of_lt Prf.hyp0)
  rw [SpreadGreedySequence.read] at hr
  exact cell_of_step X q R B p inv _ _ _ _ _ _ _ _ _ _ width.wk hd.wk hv.wk hL.wk hr ref.wk
    (row.andE₂.wk.impE Prf.hyp0)

#print axioms rows_of_observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGreedyGram
