import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionLift

/-! Select the first D slots of every K-row class. Repacking the quotient and remainder preserves the class action at both widths. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadRestriction (inclusion)
open SpreadPacketAction (lift lift_at coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scatter : PTm 2 := quo (var 0) (fstT (var 1))*sndT (var 1) + rem (var 0) (fstT (var 1))

def pack : PTm 2 := quo (var 0) (sndT (var 1))*fstT (var 1) + rem (var 0) (sndT (var 1))

theorem scatter_at (D K i : PTm n) :
    Γ ⊢[PRAAx] inst2 scatter i (pairT D K) ≐ quo i D*K+rem i D := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT D K] scatter ≐ _
  simp only [scatter,subst_fstT,subst_sndT,quo,rem,subst_ap2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul,PTm.subst_add]
  ipra_pair_simp

theorem pack_at (D K i : PTm n) :
    Γ ⊢[PRAAx] inst2 pack i (pairT D K) ≐ quo i K*D+rem i K := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT D K] pack ≐ _
  simp only [pack,subst_fstT,subst_sndT,quo,rem,subst_ap2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul,PTm.subst_add]
  ipra_pair_simp

theorem scatter_coordinates (D K i : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K) :
    let j := inst2 scatter i (pairT D K)
    Γ ⊢[PRAAx] quo j K ≐ quo i D ⋏ rem j K ≐ rem i D := by
  dsimp only
  ipra_rw [scatter_at] using [quo,rem,subst_ap2]
  exact BlockSum.qr_block (Common.pos_of_one_le (le_trans hd h))
    (lt_of_lt_of_le (div_mod_at (Common.pos_of_one_le hd)).andE₂ h)

theorem slots (D K C : PTm n) (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K) :
    Γ ⊢[PRAAx] inclusion scatter pack (D*C) (K*C) (pairT D K) := by
  unfold inclusion
  ipra_enter [hi] with [hd,h]
  ipra_scope i sh Δ shifting [D,K,C]
  have p := Common.pos_of_one_le hd
  have a := scatter_coordinates D' K' i hd h
  refine .andI ?_ ((pack_at _ _ _).eqTrans ?_)
  · exact lt_congr (scatter_at _ _ _).eqSymm (mul_comm _ _)
      (Order.mul_add_lt_mul (Division.quo_lt_of_lt_mul p hi)
        (lt_of_lt_of_le (div_mod_at p).andE₂ h))
  · exact (congrAdd (congrMul a.andE₁ (.eqRefl _)) a.andE₂).eqTrans
      ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans (div_mod_at p).andE₁.eqSymm)

theorem scatter_move (r : PTm 2) (D K z i : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K) :
    Γ ⊢[PRAAx] inst2 scatter (inst2 (lift r) i (pairT D z)) (pairT D K) ≐
      inst2 (lift r) (inst2 scatter i (pairT D K)) (pairT K z) := by
  have u := coordinates r D z i hd
  have v := scatter_coordinates D K i hd h
  have e := (congrAdd (congrMul u.andE₁ (.eqRefl K)) u.andE₂)
  exact (scatter_at _ _ _).eqTrans (e.eqTrans
    ((congrAdd (congrMul (congrInst2 r v.andE₁ (.eqRefl z)) (.eqRefl K)) v.andE₂).eqSymm.eqTrans
      (lift_at _ _ _ _).eqSymm))

#print axioms scatter_at
#print axioms pack_at
#print axioms scatter_coordinates
#print axioms slots
#print axioms scatter_move

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
