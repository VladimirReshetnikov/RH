import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTrialHom
import IPRADerivations.Foundations.FilteredInverse

/-! # Reading a companion intertwiner from its first row

The bounded inverse search recovers an intertwiner from its first row.
This gives the count bound and a decoder when every row occurs. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank keepsAll rank_of_all retractsVia rank_le_via inverseKey inverseKey_at one_kept preimage_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d T : PTm n}

def rowKey : PTm 2 :=
  let v := fstT (var 1)
  row (fstT v) (fstT (sndT v)) (sndT (sndT v)) (var 0) zero

theorem rowKey_at (p t d T C i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowKey i (homData p t d T C) ≐ row p t d i zero := by
  unfold homData shape
  ipra_eval [rowKey,subst_row]

theorem rank_rows (p d : PTm n) :
    Γ ⊢[PRAAx] rank one (pw p d) zero ≐ pw p d := by
  refine rank_of_all ?_ (le_refl (pw p d))
  unfold keepsAll
  ipra_enter [_hi]
  exact one_kept _ _

theorem companion_row_retraction (d C : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] companion p t T) :
    Γ ⊢[PRAAx] retractsVia homTest one rowKey (inverseKey homTest rowKey)
      (size p t d) (pw p d) (homData p t d T C) zero
      (homData p t d T C) (pairT (size p t d) (homData p t d T C)) := by
  unfold retractsVia
  ipra_enter [hi,a] with [hp,h] using [subst_size,subst_homData,subst_companion,subst_inst2]
  ipra_scope i sh Δ shifting [p,t,d,T,C]
  have w := preimage_spec rowKey (homData p' t' d' T' C') hi a
  have e := companion_rect_unique hp h w.andE₁ hi (mul_of_homTest w.andE₂.andE₁)
    (mul_of_homTest a) ((rowKey_at _ _ _ _ _ _).eqSymm.eqTrans
      (w.andE₂.andE₂.eqTrans (rowKey_at _ _ _ _ _ _)))
  exact .andI (lt_congr (rowKey_at _ _ _ _ _ _).eqSymm (.eqRefl _) (row_lt _ _ _ _ hp))
    (.andI (one_kept _ _) ((inverseKey_at _ _ _ _ _).eqTrans e))

theorem homCount_companion_le (d C : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] companion p t T) :
    Γ ⊢[PRAAx] le (homCount p t d T C) (pw p d) :=
  le_congr (homCount_rank _ _ _ _ _).eqSymm (rank_rows p d)
    (rank_le_via (companion_row_retraction d C hp h))

#print axioms companion_row_retraction
#print axioms homCount_companion_le

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
