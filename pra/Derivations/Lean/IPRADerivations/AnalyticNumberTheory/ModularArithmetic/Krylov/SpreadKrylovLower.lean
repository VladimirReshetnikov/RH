import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovFaithful

/-! Descend the fixed last row through UX = YU. At level t
we track columns whose original level is at most t, except the
chain coordinate t. A column in this set cannot cross the cut
under X. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowerBlock (U : PTm 3) (h : PTm 2) (p N L z x t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (inst2 h (var 0) (Syn.shift z)) (Syn.shift t) ⟶
    neg (Syn.shift t ≐ var 0) ⟶
    clearFrom (colB U) (Syn.shift p) (Syn.shift L) (Syn.shift t) (pairT (var 0) (Syn.shift x)))

ipra_subst lowerBlock [Syn.subst_shift,Syn.shift_subst,neg]

theorem lower_at (U : PTm 3) (h : PTm 2) (p N L z x t j : PTm n)
    (b : Γ ⊢[PRAAx] lowerBlock U h p N L z x t)
    (hj : Γ ⊢[PRAAx] lt j N) (lo : Γ ⊢[PRAAx] le (inst2 h j z) t)
    (off : Γ ⊢[PRAAx] neg (t ≐ j)) :
    Γ ⊢[PRAAx] clearFrom (colB U) p L t (pairT j x) := by
  ipra_elim b at j with [hj,lo,off] using [lowerBlock,neg,subst_clearFrom]

theorem lower_next (U : PTm 3) (h : PTm 2) (p N L z x t j : PTm n)
    (b : Γ ⊢[PRAAx] lowerBlock U h p N L z x (succ t))
    (level : Γ ⊢[PRAAx] inst2 h (succ t) z ≐ succ t)
    (hj : Γ ⊢[PRAAx] lt j N) (lo : Γ ⊢[PRAAx] le (inst2 h j z) t) :
    Γ ⊢[PRAAx] clearFrom (colB U) p L (succ t) (pairT j x) := by
  refine lower_at _ _ _ _ _ _ _ _ _ b hj (le_trans lo (le_succ_self _)) (.impI ?_)
  have hit : (succ t ≐ j) :: Γ ⊢[PRAAx] succ t ≐ j := .hyp0
  exact not_succ_le_self _ _ (le_congr ((congrInst2 h hit.eqSymm (.eqRefl _)).eqTrans level.wk) (.eqRefl _) lo.wk)

theorem cut_column (X : PTm 3) (h d : PTm 2) (p N z t j : PTm n)
    (a : Γ ⊢[PRAAx] cutAt X h d p N z t) (hj : Γ ⊢[PRAAx] lt j N)
    (lo : Γ ⊢[PRAAx] le (inst2 h j z) t) (off : Γ ⊢[PRAAx] neg (t ≐ j)) :
    Γ ⊢[PRAAx] supported (colB X) h p N z t (pairT j z) := by
  unfold supported
  ipra_enter [hi,high] with [hj,lo,off] using [neg]
  have row := (a.allOpen.wk2.impE hi).impE high
  have e := at_cut _ _ _ _ _ _ _ _ _ row hj lo
  ipra_rw [eqb_of_ne off,zero_mul,rem_zero] at e
  ipra_rw [col_at] using [subst_inst2,subst_inst3]
  exact e

theorem lower_row (U : PTm 3) (h : PTm 2) (p N L z x t j : PTm n)
    (b : Γ ⊢[PRAAx] lowerBlock U h p N L z x (succ t))
    (level : Γ ⊢[PRAAx] inst2 h (succ t) z ≐ succ t)
    (ht : Γ ⊢[PRAAx] lt t L) (hj : Γ ⊢[PRAAx] lt j N) (lo : Γ ⊢[PRAAx] le (inst2 h j z) t) :
    Γ ⊢[PRAAx] rem (inst3 U (succ t) j x) p ≐ zero := by
  have m := lower_next _ _ _ _ _ _ _ _ _ b level hj lo
  exact (congrAp2 remF (col_at _ _ _ _).eqSymm (.eqRefl _)).eqTrans
    (cleared _ _ _ _ _ _ m (le_refl _) ht)

#print axioms lower_row
#print axioms cut_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
