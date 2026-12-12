import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitTriangular

/-! Each support matrix lies in the group after addition of the
identity. It suffices that the addresses on and below the
diagonal point past the end of the support word. -/

set_option autoImplicit false
set_option maxHeartbeats 215000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blankRow (D : PTm 3) (m z l i : PTm n) :=
  Fm.all (le (var 0) (Syn.shift i) ⟶
    le (Syn.shift m) (inst3 D (Syn.shift i) (var 0) (pairT (Syn.shift l) (Syn.shift z))))

def blankAt (D : PTm 3) (N m z l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    blankRow D (Syn.shift m) (Syn.shift z) (Syn.shift l) (var 0))

def triangular (D : PTm 3) (N s m z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    blankAt D (Syn.shift N) (Syn.shift m) (Syn.shift z) (var 0))

ipra_subst blankRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst blankAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst triangular [Syn.subst_shift,Syn.shift_subst]

theorem strict_layout (D : PTm 3) (p N s m z u l : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hu : Γ ⊢[PRAAx] lt u (pw p m)) (hl : Γ ⊢[PRAAx] lt l s)
    (h : Γ ⊢[PRAAx] blankAt D N m z l) :
    Γ ⊢[PRAAx] strictAt p N (layout D p N s u z) l := by
  unfold strictAt
  ipra_enter [hi] with [hp,hu,hl] using [subst_layout,subst_strictRow]
  have row := h.allOpen.wk.impE hi
  unfold strictRow
  ipra_enter [hj] with [hp,hu,hl,hi,row] using [subst_layout,subst_cell,subst_blankRow]
  ipra_specialize row at (var 0) as e with [hj] using [blankRow,subst_inst3]
  exact (layout_cell _ _ _ _ _ _ _ _ _ hp hl hi (lt_of_le_of_lt hj hi)).eqTrans
    (coef_high_zero (le_trans Common.one_le_two hp) hu e)

theorem layout_belongs (D : PTm 3) (p N s m z u : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] triangular D N s m z) (hu : Γ ⊢[PRAAx] lt u (pw p m)) :
    Γ ⊢[PRAAx] belongs p N s (affine p N s (layout D p N s u z)) := by
  have hp := f.andE₁
  refine .andI (add_lt _ _ _ _ _ hp f.andE₂.andE₁) (permute_all _ _ _ _ hp ?_)
  unfold regular
  ipra_enter [hl] with [hp,hu] using [subst_regularAt,subst_layout,subst_affine]
  have a := strict_layout _ _ _ _ _ _ _ _ hp hu hl (h.allOpen.wk.impE hl)
  unfold regularAt
  ipra_enter [hv,zeroRow] with [hp,hl,a] using [subst_strictAt,subst_affine,subst_layout,subst_vanishes]
  exact strict_kernel _ _ _ _ _ _ hp hl hv a zeroRow

#print axioms strict_layout
#print axioms layout_belongs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
