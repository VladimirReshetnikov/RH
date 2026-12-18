import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovRectangle

/-! For each extra index e, keep the first r entries of
column e of U, the e-th coordinate of each late orbit column
and the extra entries of column e of U. This costs 2r+k digits. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def panelEntry (U : PTm 3) (b : PTm 2) (r z a c : PTm n) :=
  let e := succ (r+r)+a
  cut c r (inst3 U c e z) (cut c (r+r) (inst2 b e (pairT (succ c) z)) (inst3 U (succ c) e z))

ipra_subst panelEntry [subst_inst3]

def panelBody (U : PTm 3) (b : PTm 2) : PTm 3 :=
  panelEntry U b (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

def panel (U : PTm 3) (b : PTm 2) (p r k z : PTm n) :=
  rectangle (panelBody U b) p k (r+r+k) (pairT r z)

ipra_subst panel

theorem panel_at (U : PTm 3) (b : PTm 2) (r z a c : PTm n) :
    Γ ⊢[PRAAx] inst3 (panelBody U b) a c (pairT r z) ≐ panelEntry U b r z a c := by
  ipra_eval [panelBody,subst_panelEntry]

theorem panel_cell (U : PTm 3) (b : PTm 2) (p r k x y a c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a k) (hc : Γ ⊢[PRAAx] lt c (r+r+k))
    (e : Γ ⊢[PRAAx] panel U b p r k x ≐ panel U b p r k y) :
    Γ ⊢[PRAAx] rem (panelEntry U b r x a c) p ≐ rem (panelEntry U b r y a c) p := by
  have same := cell_at _ _ _ _ _ _ _ _ hp ha hc e
  ipra_rw [panel_at,panel_at] at same using [subst_inst3,subst_panelEntry]
  exact same

theorem low_cell (U : PTm 3) (b : PTm 2) (p r k x y a i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a k) (hi : Γ ⊢[PRAAx] lt i r)
    (e : Γ ⊢[PRAAx] panel U b p r k x ≐ panel U b p r k y) :
    Γ ⊢[PRAAx] rem (inst3 U i (succ (r+r)+a) x) p ≐ rem (inst3 U i (succ (r+r)+a) y) p := by
  have same := panel_cell _ _ _ _ _ _ _ _ i hp ha (by ipra_le! with [hi]) e
  unfold panelEntry at same
  ipra_rw [cut_before _ _ hi,cut_before _ _ hi] at same using [subst_cut,subst_inst3,subst_inst2]
  exact same

theorem orbit_cell (U : PTm 3) (b : PTm 2) (p r k x y a j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a k)
    (late : Γ ⊢[PRAAx] lt r j) (hj : Γ ⊢[PRAAx] le j (r+r))
    (e : Γ ⊢[PRAAx] panel U b p r k x ≐ panel U b p r k y) :
    Γ ⊢[PRAAx] rem (inst2 b (succ (r+r)+a) (pairT j x)) p ≐
      rem (inst2 b (succ (r+r)+a) (pairT j y)) p := by
  have eq := Common.pos_of_one_le (le_trans (Common.one_le_succ _) late)
  have lo := Order.le_of_lt_succ (le_congr (.eqRefl _) eq late)
  have hi := le_congr eq (.eqRefl _) hj
  have same := panel_cell _ _ _ _ _ _ _ _ _ hp ha (le_trans hi (le_add_right _ k)) e
  unfold panelEntry at same
  ipra_rw [cut_after _ _ lo,cut_after _ _ lo,cut_before _ _ hi,cut_before _ _ hi,← eq] at same
    using [subst_cut,subst_inst3,subst_inst2]
  exact same

theorem high_cell (U : PTm 3) (b : PTm 2) (p r k x y a i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a k)
    (late : Γ ⊢[PRAAx] lt (r+r) i) (hi : Γ ⊢[PRAAx] lt i (succ (r+r)+k))
    (e : Γ ⊢[PRAAx] panel U b p r k x ≐ panel U b p r k y) :
    Γ ⊢[PRAAx] rem (inst3 U i (succ (r+r)+a) x) p ≐ rem (inst3 U i (succ (r+r)+a) y) p := by
  have eq := Common.pos_of_one_le (le_trans (Common.one_le_succ _) late)
  have lo := Order.le_of_lt_succ (le_congr (.eqRefl _) eq late)
  have fit : Γ ⊢[PRAAx] lt (pred i) (r+r+k) := by ipra_le! with [hi,eq]
  have same := panel_cell _ _ _ _ _ _ _ _ _ hp ha fit e
  unfold panelEntry at same
  have early := le_trans (le_add_right _ _) lo
  ipra_rw [cut_after _ _ early,cut_after _ _ early,cut_after _ _ lo,cut_after _ _ lo,← eq] at same
    using [subst_cut,subst_inst3,subst_inst2]
  exact same

#print axioms low_cell
#print axioms orbit_cell
#print axioms high_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
