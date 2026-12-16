import IPRADerivations.Core.Fubini
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SubstCommand

/-! Finite Fubini for weighted tests. A column is either constant
one or has one success per q trials. The count is recorded by
q·successes = M + (q−1)M·kernel, before applying the weight. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def restrict (w K : PTm 2) : PTm 2 :=
  inst2 K (var 0) (sndT (var 1))*inst2 w (var 0) (fstT (var 1))

def total (w K : PTm 2) (G u z : PTm n) :=
  ap2 (sumF (restrict w K)) G (pairT u z)

def weighted (w : PTm 2) (A : PTm 3) : PTm 3 :=
  inst3 A (var 0) (var 1) (sndT (var 2))*inst2 w (var 1) (fstT (var 2))

def successes (w : PTm 2) (A : PTm 3) (G M u z : PTm n) :=
  ap2 (sumF (oB (weighted w A))) M (pairT G (pairT u z))

def count (A : PTm 3) (M s z : PTm n) := ap2 (sumF (colB A)) M (pairT s z)

def regular (A : PTm 3) (K : PTm 2) (G M q z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    Syn.shift q*count A (Syn.shift M) (var 0) (Syn.shift z) ≐
      Syn.shift M + pred (Syn.shift q)*Syn.shift M*inst2 K (var 0) (Syn.shift z))

ipra_subst total
ipra_subst successes
ipra_subst count
ipra_subst regular [Syn.subst_shift,Syn.shift_subst]

theorem restrict_at (w K : PTm 2) (s u z : PTm n) :
    Γ ⊢[PRAAx] inst2 (restrict w K) s (pairT u z) ≐ inst2 K s z*inst2 w s u := by
  ipra_eval [restrict]
  exact congrMul (congrInst2 _ (.eqRefl _) (snd_pair _ _))
    (congrInst2 _ (.eqRefl _) (fst_pair _ _))

theorem weighted_at (w : PTm 2) (A : PTm 3) (i s u z : PTm n) :
    Γ ⊢[PRAAx] inst3 (weighted w A) i s (pairT u z) ≐ inst3 A i s z*inst2 w s u := by
  change Γ ⊢[PRAAx] Syn.subst ![i,s,pairT u z] (weighted w A) ≐ _
  simp only [weighted,PTm.subst_mul,subst_inst3,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_rw [fst_pair _ _,snd_pair _ _]

theorem factor (w : PTm 2) (A : PTm 3) (M s u z : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (weighted w A)) s (pairT M (pairT u z)) ≐
      count A M s z*inst2 w s u := by
  refine (pB_at _ _ _ _).eqTrans ?_
  unfold count
  ipra_sum_lin on M [_hi]
  rw [inst2_colB,inst2_colB]
  ipra_rw [fst_pair _ _,snd_pair _ _,fst_pair _ _,snd_pair _ _,weighted_at w A _ _ _ _]

theorem exact_weight (w K : PTm 2) (A : PTm 3) (G M q u z : PTm n)
    (h : Γ ⊢[PRAAx] regular A K G M q z) :
    Γ ⊢[PRAAx] q*successes w A G M u z ≐
      M*ap2 (sumF w) G u + pred q*M*total w K G u z := by
  unfold successes total
  ipra_fubini
  ipra_sum_lin on G [hs]
  have r := h.allOpen.wk.impE hs
  ipra_rw [factor w A _ _ _ _,restrict_at w K _ _ _] using [subst_count]
  refine Prf.eqTrans ?_ ((congrMul r (.eqRefl (inst2 w (var 0) (Syn.shift u)))).eqTrans ?_) <;> simp only [Syn.shift] <;> ipra_ring

#print axioms exact_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount
