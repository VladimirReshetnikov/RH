import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovDescend

/-! In reference coordinates the common last covector is the
last chain row. Start there and descend to level r. This proves
the vanishing of the entire omitted block directly from UX = YU. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fixedLast (U : PTm 3) (p N L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (Syn.shift L ≐ var 0) ⟶
    rem (inst3 U (Syn.shift L) (var 0) (Syn.shift x)) (Syn.shift p) ≐ zero)

ipra_subst fixedLast [Syn.subst_shift,Syn.shift_subst,neg,subst_inst3,rem,subst_ap2]

theorem lower_start (U : PTm 3) (h : PTm 2) (p N L z x : PTm n)
    (last : Γ ⊢[PRAAx] fixedLast U p N L x) :
    Γ ⊢[PRAAx] lowerBlock U h p N L z x L := by
  unfold lowerBlock
  ipra_enter [hj,_lo,off] using [neg,subst_clearFrom]
  have a := ((last.allOpen.wk2.wk).impE hj).impE off
  unfold clearFrom
  ipra_enter [hi,lo] with [a] using [subst_inst3]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hi) lo,col_at] using [subst_inst2,subst_inst3]
  exact a

theorem lower_induction (U X Y : PTm 3) (v b h d : PTm 2) (p N r R z x i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt (r+R) N)
    (a : Γ ⊢[PRAAx] frame X v h d p N (r+R) z) (c : Γ ⊢[PRAAx] fitted Y b h d p N (r+R) r x)
    (e : Γ ⊢[PRAAx] intertwines U X Y p N z x)
    (last : Γ ⊢[PRAAx] fixedLast U p N (r+R) x) (hi : Γ ⊢[PRAAx] le i R) :
    Γ ⊢[PRAAx] lowerBlock U h p N (r+R) z x (r+monus R i) := by
  ipra_binduct_upto i using [subst_lowerBlock,subst_clearFrom]
  · ipra_rw [monus_zero] using [subst_lowerBlock]
    exact lower_start _ _ _ _ _ _ _ last
  · ipra_step [ih,hj] with [hp,hn,a,c,e,hi] using [subst_frame,subst_fitted,subst_intertwines,subst_lowerBlock]
    ipra_scope j sh Δ shifting [r,R]
    have small := lt_of_lt_of_le hj hi
    have fit : Δ ⊢[PRAAx] lt (r'+monus R' (succ j)) (r'+R') :=
      le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ (Common.monus_succ_lt _ _ small))
    ipra_rw [Common.monus_succ_of_lt small,add_succ] at ih using [subst_lowerBlock]
    exact lower_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hn a c e (le_add_right _ _) fit ih

theorem vanishing (U X Y : PTm 3) (v b h d : PTm 2) (p N r R z x : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt (r+R) N)
    (a : Γ ⊢[PRAAx] fitted X v h d p N (r+R) r z) (c : Γ ⊢[PRAAx] fitted Y b h d p N (r+R) r x)
    (e : Γ ⊢[PRAAx] intertwines U X Y p N z x)
    (last : Γ ⊢[PRAAx] fixedLast U p N (r+R) x) :
    Γ ⊢[PRAAx] zeroBlock U p N (r+R) r x := by
  have all := lower_induction _ _ _ _ _ _ _ _ _ _ _ _ _ R hp hn a.andE₁ c e last (le_refl _)
  ipra_rw [monus_self,add_zero] at all using [subst_lowerBlock]
  unfold zeroBlock
  ipra_enter [hj,late] with [a,all] using [subst_fitted,subst_lowerBlock,subst_clearFrom]
  have level := extra_level _ _ _ _ _ _ a.andE₂ hj late
  exact lower_at _ _ _ _ _ _ _ _ _ all hj (le_congr level.eqSymm (.eqRefl _) (le_refl _))
    (Common.ne_of_lt (lt_of_le_of_lt (le_add_right _ _) late))

#print axioms vanishing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
