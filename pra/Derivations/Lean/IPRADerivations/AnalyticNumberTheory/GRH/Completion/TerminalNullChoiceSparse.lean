import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceNeighbor

/-! # A sparse upper bound for the charge on a union of rows

The first set X uses the usual neighboring charge. Each row in R
pays one extra unit, sufficient to cover any second set Y inside R. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sparseCharge (M H X R h : PTm n) := neighborCharge M H X h + marked R
ipra_subst sparseCharge

private theorem charge_with_extra (M H X Y h : PTm n)
    (hy : Γ ⊢[PRAAx] neg (Y ≐ zero)) :
    Γ ⊢[PRAAx] neighborCharge M H (X+Y) h ≐ marked H := by
  have pos := OrderTactics.ne_zero_of_one_le
    (le_trans (OrderTactics.one_le_of_ne_zero hy) (le_add_left Y X))
  unfold neighborCharge neighborTerm marked
  ipra_rw [eqb_of_ne pos,monus_zero]
  ipra_ring

theorem sparse_dominates (M M' H X Y R h : PTm n)
    (hm : Γ ⊢[PRAAx] le (marked M') (marked H))
    (hy : Γ ⊢[PRAAx] le (marked Y) (marked R)) :
    Γ ⊢[PRAAx] le (neighborCharge M M' (X+Y) h) (sparseCharge M H X R h) := by
  unfold sparseCharge
  ipra_rcases eq_or_ne Y zero as off | onRow with [hm,hy]
  · ipra_rw [(congrAdd (.eqRefl X) off).eqTrans (add_zero _)] using [subst_neighborCharge]
    exact le_trans (add_le_add_left _ (mul_le_mul_right (marked X) hm)) (le_add_right _ _)
  · have live := le_congr (Common.eqb_compl_one_of_ne onRow) (.eqRefl _) hy
    ipra_rw [charge_with_extra M M' X Y h onRow]
    exact le_trans (le_trans (Common.monus_le_self _ _) live) (le_add_left _ _)

theorem sparse_dominates_swap (M M' H X Y R h : PTm n)
    (hm : Γ ⊢[PRAAx] le (marked M') (marked H))
    (hy : Γ ⊢[PRAAx] le (marked Y) (marked R)) :
    Γ ⊢[PRAAx] le (neighborCharge M M' (Y+X) h) (sparseCharge M H X R h) := by
  ipra_rw [add_comm Y X] using [subst_neighborCharge]
  exact sparse_dominates M M' H X Y R h hm hy

/-- On an extra row, the first charge vanishes by disjointness and the
neighboring mark is present. Off the extra rows the charges coincide. -/
theorem sparse_exact (M H X R h : PTm n)
    (hx : Γ ⊢[PRAAx] marked H * marked X ≐ zero)
    (hr : Γ ⊢[PRAAx] marked M * marked R ≐ zero)
    (sub : Γ ⊢[PRAAx] le (marked R) (marked H)) :
    Γ ⊢[PRAAx] sparseCharge M H X R h ≐ neighborCharge M H (X+R) h := by
  unfold sparseCharge
  ipra_rcases eq_or_ne R zero as off | onRow with [hx,hr,sub]
  · ipra_rw [(congrAdd (.eqRefl X) off).eqTrans (add_zero _)] using [subst_neighborCharge]
    exact (congrAdd (.eqRefl _) (Common.eqb_compl_zero_of_eq off)).eqTrans (add_zero _)
  · have live := Common.eqb_compl_one_of_ne onRow
    have same := le_antisymm sub
      (le_congr (.eqRefl _) live.eqSymm (Common.monus_le_self _ _))
    have gone := (Common.mul_one_right (marked M)).eqSymm.eqTrans
      ((congrMul (.eqRefl (marked M)) live.eqSymm).eqTrans hr)
    refine .eqTrans ?_ (same.eqTrans (charge_with_extra M H X R h onRow).eqSymm)
    unfold neighborCharge neighborTerm
    ipra_rw [gone,hx]
    ipra_ring

#print axioms sparse_dominates
#print axioms sparse_dominates_swap
#print axioms sparse_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
