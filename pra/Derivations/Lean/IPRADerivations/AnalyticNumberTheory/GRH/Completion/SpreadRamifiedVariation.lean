import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedColumn

/-! Each output entry is bounded by the total absolute mass of
the input fibre. Only the two adjacent entries can contribute. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedDifference

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_tri zabs_ofNat zabs_neg)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.SumTactics (sum_split_of_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def absolute (a : ZB) := zabs (⟨a.pos,a.neg⟩ : ZT 2)
def total (a : ZB) (N x : PTm n) := ap2 (sumF (absolute a)) N x

ipra_subst total

theorem absolute_at (a : ZB) (i x : PTm n) :
    inst2 (absolute a) i x = zabs (a.val i x) := by
  simp only [absolute,ZB.val,inst2,zabs,ad,PTm.subst_add,PTm.subst_monus]

private theorem zero_at (a : ZB) (i y : PTm n)
    (h : Γ ⊢[PRAAx] ZT.eq (a.val i y) (ZT.natLit 0)) :
    Γ ⊢[PRAAx] inst2 (absolute a) i y ≐ zero := by
  rw [absolute_at]
  exact (zabs_congr (v := ZT.ofNat zero) (ZT.toZ_eq h)).eqTrans (zabs_ofNat zero)

theorem padded_total (a : ZB) (z x : PTm n) :
    Γ ⊢[PRAAx] total (pad a) (succ (succ z)) (pairT z x) ≐ total a z x := by
  have ends := padded (Γ := Γ) a z x
  have start := zero_at _ _ _ ends.andE₁
  have stop := zero_at _ _ _ ends.andE₂
  unfold total
  ipra_rw [sum_succ',stop,add_zero,sum_shift,start,zero_add]
  apply sum_congr_bounded
  ipra_enter [hi]
  rw [inst2_shiftBody,absolute_at,absolute_at]
  exact zabs_congr (interior_value a _ _ _ hi)

theorem adjacent (g : PTm 2) (i N y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (inst2 g (succ i) y+inst2 g i y) (ap2 (sumF g) (succ N) y) := by
  have room := Order.succ_le_succ hi
  have sub := sum_split_of_le (x := y) g room
  refine le_trans ?_ (le_congr (.eqRefl _) sub.eqSymm (le_add_right _ _))
  ipra_rw [sum_succ']
  exact le_congr (add_comm _ _) (.eqRefl _) (add_le_add_right _ (term_le_sum _ (Order.lt_succ_of_le (le_refl _))))

theorem point (a : ZB) (z i x : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ z)) :
    Γ ⊢[PRAAx] le (zabs ((column a).val i (pairT z x))) (total a z x) := by
  let y := pairT z x
  have e : ZT.toZ Γ ((column a).val i y) =
      ZT.toZ Γ ((pad a).val (succ i) y) + ZT.toZ Γ (-(pad a).val i y) := by
    rw [column,diff_at,ZT.toZ_neg,sub_eq_add_neg]
  have pair := adjacent (absolute (pad a)) i _ y hi
  rw [absolute_at,absolute_at] at pair
  exact le_trans (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (zabs_neg _)) (zabs_tri e))
    (le_congr (.eqRefl _) (padded_total a z x) pair)

#print axioms point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedDifference
