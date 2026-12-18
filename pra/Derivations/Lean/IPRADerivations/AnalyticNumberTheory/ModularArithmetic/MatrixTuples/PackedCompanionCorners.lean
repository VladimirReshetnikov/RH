import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionPowers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSpliceCorner

/-! # Constant terms of the unique supported companions -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p M N d t k r a A B C z : PTm n}

variable {S D : PTm 2}

theorem chosen_corner_step (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t)
    (ha : Γ ⊢[PRAAx] lt a p) (h : Γ ⊢[PRAAx] rem (corner p d C+a) p ≐ zero)
    (c : Γ ⊢[PRAAx] companion p d C)
    (s : Γ ⊢[PRAAx] singleCompanion p M t d C) (q : Γ ⊢[PRAAx] singleCompanion p M N d C) :
    Γ ⊢[PRAAx] corner p N (chosenCompanion p M N d C) ≐
      rem (corner p t (chosenCompanion p M t d C)*a) p := by
  have b := chosen_supported hp s
  have w := splice_hessenberg hp hn (companion_hessenberg c) (companion_hessenberg b.andE₂.andE₁)
  have e := chosen_unique hp (top_index hn hd) q
    (normalized_supported hp w (splice_supported hp hn b.andE₂.andE₂))
  ipra_rw [e.eqSymm] using [subst_corner]
  exact splice_corner hp hn hd ht ha h c b.andE₂.andE₁

private theorem corner_step {x y : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (e : Γ ⊢[PRAAx] y ≐ rem (x*a) p) (h : Γ ⊢[PRAAx] rem (x+pw a r) p ≐ zero) :
    Γ ⊢[PRAAx] rem (y+pw a (succ r)) p ≐ zero := by
  have u := Common.pos_of_one_le hp
  ipra_rw [pw_succ]
  refine (GRH.rem_add_congr u (GRH.rem_eq_of_eq_rem u e) (.eqRefl _)).eqTrans ?_
  ipra_rw [← IPRA.add_mul]
  exact (GRH.rem_mul_congr u (h.eqTrans (GRH.rem_zero_left hp).eqSymm) (.eqRefl _)).eqTrans
    ((congrAp2 remF (IPRA.zero_mul _) (.eqRefl _)).eqTrans (GRH.rem_zero_left hp))

theorem chosen_corner_succ (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le (d*succ k) M)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z)
    (ha : Γ ⊢[PRAAx] lt a p) (h : Γ ⊢[PRAAx] rem (corner p d C+a) p ≐ zero) :
    Γ ⊢[PRAAx] rem (corner p (d*succ k) (chosenCompanion p M (d*succ k) d C)+pw a (succ k)) p ≐ zero := by
  ipra_induct_upto k using [subst_corner,subst_chosenCompanion]
  · have e := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left d (Common.one_le_succ _))) hm
    have b := singleCompanion_base hp hd e hc chart units
    have w := chosen_unique hp hd b (.andI hc (.andI chart.andE₁ (homSupport_self _ _ _ _)))
    ipra_rw [Common.mul_one_right,w.eqSymm,Common.pw_one] using [subst_corner,subst_chosenCompanion]
    exact h
  ipra_step [ih,hj] with [hp,hd,hm,hc,chart,units,ha,h] using
    [subst_size,subst_corner,subst_chosenCompanion,subst_rowChart,subst_rightUnits]
  have q := singleCompanion_succ hp hd (le_trans (mul_le_mul_left _ (Common.succ_le_succ hj)) hm)
    hc chart units
  have s := singleCompanion_succ hp hd (le_trans (mul_le_mul_left _ (le_of_lt (Common.succ_le_succ hj))) hm)
    hc chart units
  exact corner_step (le_trans Common.one_le_two hp)
    (chosen_corner_step hp ((IPRA.mul_succ _ _).eqTrans (IPRA.add_comm _ _)) hd
      (Common.one_le_mul _ _ hd (Common.one_le_succ _)) ha h chart.andE₁ s q) ih

#print axioms chosen_corner_succ

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
