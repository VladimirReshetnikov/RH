import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovCount
import IPRADerivations.Core.Fubini

/-! The transpose identity for a covector and a vector. Use a
single matrix X with parameter z. In each order the sum is
∑ᵢ ∑ⱼ wᵢ Xᵢⱼ vⱼ, with no modular reduction needed. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def triple (X : PTm 3) (w v : PTm 2) : PTm 3 :=
  let u := var 2
  inst2 w (var 0) (fstT (sndT u)) * inst3 X (var 0) (var 1) (fstT u) *
    inst2 v (var 1) (sndT (sndT u))

theorem triple_at (X : PTm 3) (w v : PTm 2) (i j z x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (triple X w v) i j (state z x y) ≐
      inst2 w i x * inst3 X i j z * inst2 v j y := by
  unfold state
  ipra_eval [triple]
  refine congrMul (congrMul (congrInst2 w (.eqRefl _) ?_) (congrInst3 X (.eqRefl _) (.eqRefl _) ?_))
    (congrInst2 v (.eqRefl _) ?_) <;> ipra_pair_simp

theorem row_at (X : PTm 3) (i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB X) j (pairT i z) ≐ inst3 X i j z := by
  rw [inst2_rowB]
  exact congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)

theorem col_at (X : PTm 3) (i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB X) i (pairT j z) ≐ inst3 X i j z := by
  rw [inst2_colB]
  exact congrInst3 _ (.eqRefl _) (fst_pair _ _) (snd_pair _ _)

theorem left_at (X : PTm 3) (w v : PTm 2) (N j z x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (triple X w v)) j (pairT N (state z x y)) ≐
      dot w (colB X) N x (pairT j z) * inst2 v j y := by
  refine (pB_at _ _ _ _).eqTrans ?_
  unfold dot
  ipra_sum_lin on N [hi] using [subst_state]
  ipra_rw [col_at, triple_at, mixed_at, col_at] using [subst_inst3, subst_inst2, subst_state]

theorem right_at (X : PTm 3) (w v : PTm 2) (N i z x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (triple X w v)) i (pairT N (state z x y)) ≐
      inst2 w i x * dot (rowB X) v N (pairT i z) y := by
  refine (oB_at _ _ _ _).eqTrans ?_
  unfold dot
  ipra_sum_lin on N [hj] using [subst_state]
  ipra_rw [row_at, triple_at, mixed_at, row_at, mul_assoc] using [subst_inst3, subst_inst2, subst_state]

def leftStep (X : PTm 3) (w : PTm 2) (p N z x u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (inst2 w (var 0) (Syn.shift u)) (Syn.shift p) ≐
    rem (dot w (colB X) (Syn.shift N) (Syn.shift x) (pairT (var 0) (Syn.shift z))) (Syn.shift p))

def rightStep (X : PTm 3) (v : PTm 2) (p N z y t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (inst2 v (var 0) (Syn.shift t)) (Syn.shift p) ≐
    rem (dot (rowB X) v (Syn.shift N) (pairT (var 0) (Syn.shift z)) (Syn.shift y)) (Syn.shift p))

ipra_subst leftStep [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]
ipra_subst rightStep [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem adjoint (X : PTm 3) (w v : PTm 2) (p N z x y u t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] leftStep X w p N z x u)
    (k : Γ ⊢[PRAAx] rightStep X v p N z y t) :
    Γ ⊢[PRAAx] rem (dot w v N u y) p ≐ rem (dot w v N x t) p := by
  have e := congrAp2 remF (fubini (Γ := Γ) (triple X w v) N N (state z x y)) (.eqRefl p)
  refine Prf.eqTrans ?_ (e.eqSymm.eqTrans (Prf.eqSymm ?_))
  · refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
    ipra_enter [hj] with [hp] using [subst_state]
    ipra_rw [mixed_at, left_at] using [subst_dot, subst_inst2]
    exact rem_mul_congr (Common.pos_of_two_le hp) (h.allOpen.wk.impE hj) (.eqRefl _)
  · refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
    ipra_enter [hi] with [hp] using [subst_state]
    ipra_rw [mixed_at, right_at] using [subst_dot, subst_inst2]
    exact rem_mul_congr (Common.pos_of_two_le hp) (.eqRefl _) (k.allOpen.wk.impE hi)

#print axioms adjoint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
