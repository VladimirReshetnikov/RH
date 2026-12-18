import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularMark

/-! Recover the pivot, the extra digit and the original vector.
Only the pivot must be normalized. All other entries are
compared modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pivot_le (v : PTm 2) (p N x y t u a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] lt b (pred p))
    (hx : Γ ⊢[PRAAx] normal v p N x t) (hu : Γ ⊢[PRAAx] lt u N)
    (e : Γ ⊢[PRAAx] mark v p N x t a ≐ mark v p N y u b) :
    Γ ⊢[PRAAx] le t u := by
  ipra_cases (lt_or_le u t) as [early,done] with [hp,hb,hx,hu,e]
  · have cell := equal_change _ _ _ _ _ _ _ _ _ _ hp hu e
    have bad := (hit v p y u b hp hb).eqSymm.eqTrans
      (cell.eqSymm.eqTrans (before_pivot _ _ _ _ _ _ _ hx early))
    exact succ_ne_zero' _ bad
  · exact done

theorem restore (v : PTm 2) (p N x y t a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] normal v p N x t) (hy : Γ ⊢[PRAAx] normal v p N y t)
    (e : Γ ⊢[PRAAx] mark v p N x t a ≐ mark v p N y t b) :
    Γ ⊢[PRAAx] equalMod v p N x y := by
  unfold equalMod
  ipra_enter [hi] with [hp,hx,hy,e] using [subst_normal,subst_mark]
  ipra_scope i sh Δ shifting [t]
  have cell := equal_change _ _ _ _ _ _ _ _ _ _ hp hi e
  ipra_cases (eq_or_ne t' i) as [atPivot,elsewhere] with [cell,hx,hy]
  · exact (congrAp2 remF (congrInst2 v atPivot.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      ((hx.andE₂.andE₁.eqTrans hy.andE₂.andE₁.eqSymm).eqTrans
        (congrAp2 remF (congrInst2 v atPivot (.eqRefl _)) (.eqRefl _)))
  · unfold change at cell
    ipra_rw [sel_zero (eqb_of_ne elsewhere),sel_zero (eqb_of_ne elsewhere)] at cell using [sel,subst_inst2]
    exact cell

theorem unmark (v : PTm 2) (p N x y t u a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a (pred p)) (hb : Γ ⊢[PRAAx] lt b (pred p))
    (hx : Γ ⊢[PRAAx] normal v p N x t) (hy : Γ ⊢[PRAAx] normal v p N y u)
    (e : Γ ⊢[PRAAx] mark v p N x t a ≐ mark v p N y u b) :
    Γ ⊢[PRAAx] t ≐ u ⋏ a ≐ b ⋏ equalMod v p N x y := by
  have same := le_antisymm (pivot_le _ _ _ _ _ _ _ _ _ hp hb hx hy.andE₁ e)
    (pivot_le _ _ _ _ _ _ _ _ _ hp ha hy hx.andE₁ e.eqSymm)
  ipra_rw [← same] at hy using [subst_normal]
  ipra_rw [← same] at e using [subst_mark]
  have cell := equal_change _ _ _ _ _ _ _ _ _ _ hp hx.andE₁ e
  have digit := (hit _ _ _ _ _ hp ha).eqSymm.eqTrans (cell.eqTrans (hit _ _ _ _ _ hp hb))
  exact .andI same (.andI (succ_inj digit) (restore _ _ _ _ _ _ _ _ hp hx hy e))

#print axioms unmark

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
