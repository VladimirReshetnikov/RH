import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTrialHom
import IPRADerivations.Foundations.FilteredInjection

/-! # A companion intertwiner count is bounded by the number of first rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank_bound boundedKeys distinctKeys distinctFrom)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d T : PTm n}

private def rowKey : PTm 2 :=
  let v := fstT (var 1)
  row (fstT v) (fstT (sndT v)) (sndT (sndT v)) (var 0) zero

private theorem rowKey_at (p t d T C i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowKey i (homData p t d T C) ≐ row p t d i zero := by
  unfold homData shape
  ipra_eval [rowKey,subst_row]

theorem homCount_companion_le (d C : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] companion p t T) :
    Γ ⊢[PRAAx] le (homCount p t d T C) (pw p d) := by
  refine le_congr (homCount_rank _ _ _ _ _).eqSymm (.eqRefl _) (rank_bound (key := rowKey) ?_ ?_)
  · unfold boundedKeys
    ipra_enter [_hi,_a] with [hp] using [subst_size,subst_homData]
    exact lt_congr (rowKey_at _ _ _ _ _ _).eqSymm (.eqRefl _) (row_lt _ _ _ _ hp)
  unfold distinctKeys distinctFrom
  ipra_enter [hi,a,hj,b,e] with [hp,h] using [subst_size,subst_homData,subst_companion,subst_inst2]
  exact companion_rect_unique hp h hi hj (mul_of_homTest a) (mul_of_homTest b)
    ((rowKey_at _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (rowKey_at _ _ _ _ _ _)))

#print axioms homCount_companion_le

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
