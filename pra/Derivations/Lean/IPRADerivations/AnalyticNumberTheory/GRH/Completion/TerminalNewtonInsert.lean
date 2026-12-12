import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonFactors

/-! The interior of the triangular coefficient table. The shifted
coefficient from the old row cannot cancel the new product term
at a strict drop in the ordered valuations. At ties only the
lower bound is asserted. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonFactors.Table

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalNewtonEnvelope (tail)
open TerminalNewtonPrefix (sorted subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem bounded (R : Table) (V : ZB) (i j y : PTm n)
    (cmp : Γ ⊢[PRAAx] zle (V.val i y) (V.val j y))
    (d : Γ ⊢[PRAAx] R.interior V i j y)
    (left : Γ ⊢[PRAAx] R.bound V i j y)
    (right : Γ ⊢[PRAAx] R.bound V i (succ j) y) :
    Γ ⊢[PRAAx] R.bound V (succ i) (succ j) y := by
  unfold bound
  ipra_enter [nz] with [cmp,d,left,right]
  ipra_cases (d.andE₁.impE nz) as [first,second] with [cmp,left,right]
  · have a := left.impE first.andE₁
    ipra_zle [tail] zsl a + zsl cmp + zsl first.andE₂ with
      ZB.toZ_sum_succ (Γ := _) V j y - ZB.toZ_sum_succ (Γ := _) V i y
  · have b := right.impE second.andE₁
    ipra_zle [tail] zsl b + zsl second.andE₂ with -ZB.toZ_sum_succ (Γ := _) V i y

theorem collision (R : Table) (V : ZB) (i j y : PTm n)
    (cmp : Γ ⊢[PRAAx] zle (V.val i y) (V.val (succ j) y))
    (left : Γ ⊢[PRAAx] R.bound V i j y)
    (right : Γ ⊢[PRAAx] R.sharp V i (succ j) y)
    (nz : Γ ⊢[PRAAx] R.present i j y)
    (h : Γ ⊢[PRAAx] zle (R.val i j y) (R.val i (succ j) y+V.val i y)) :
    Γ ⊢[PRAAx] zle (V.val j y) (V.val (succ j) y) := by
  have a := left.impE nz
  ipra_zle [tail,ZB.toZ_sum_succ] zsl cmp + zsl a + zsl h with -ZT.toZ_eq right.andE₂

theorem advance (R : Table) (V : ZB) (m i j y : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j i)
    (d : Γ ⊢[PRAAx] R.interior V i j y)
    (left : Γ ⊢[PRAAx] R.record V i j y)
    (right : Γ ⊢[PRAAx] R.record V i (succ j) y) :
    Γ ⊢[PRAAx] R.record V (succ i) (succ j) y := by
  have cmp := TerminalNewtonPrefix.compare _ _ _ _ _ ord (le_of_lt hj) hi
  have next := TerminalNewtonPrefix.compare _ _ _ _ _ ord hj hi
  refine .andI (bounded R V i j y cmp d left.andE₁ right.andE₁) ?_
  ipra_cases right.andE₂ as [eq,flat] with [d,next,hj,left]
  · ipra_cases (d.andE₂.impE eq.andE₁) as [keep,mix] with [eq,next,hj,left]
    · refine .orI₁ (.andI keep.andE₁ (ZT.derive ?_))
      simp only [ZT.toZ_eq keep.andE₂,ZT.toZ_add,ZT.toZ_eq eq.andE₂,tail,ZT.toZ_sub,ZB.toZ_sum_succ]
      ring
    · have limit := collision R V i j y next left.andE₁ eq mix.andE₁ mix.andE₂
      refine .orI₂ (.andI (Order.succ_le_succ (zero_le j)) (.andI (Order.succ_le_succ hj) ?_))
      ipra_rw [pred_succ j] using [subst_zle,TerminalNewtonPrefix.subst_val]
      exact limit
  · exact .orI₂ (.andI flat.andE₁ (.andI (Order.succ_le_succ hj) flat.andE₂.andE₂))

#print axioms advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonFactors.Table
