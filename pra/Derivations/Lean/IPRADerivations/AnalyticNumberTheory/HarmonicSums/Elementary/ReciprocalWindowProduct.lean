import IPRADerivations.Core.ProductFactors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindow
import IPRADerivations.Core.EvalTactics

/-! # Integer reciprocal weights as a product of initial segments

At layer `r`, keep a copy of each factor `b(j)` with `r j ≤ X Y`.
As `r` runs from `X + 1` to `Y`, the factor at `j` occurs exactly
`width X Y j` times. Both products include `j = 0`. Set `b(0) = 1`
to index just the positive integers. No cancellation is used, so
any of the factors may be zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace AnalyticNumberTheory.ReciprocalWindow

open LeanProofs.IPRA.Foundations.RangeMaximum
  (maxT le_maxT_l le_maxT_r maxT_le subst_maxT)

def layerInput (X Y z : PTm n) := pairT (pairT X Y) z

ipra_subst layerInput

/-- Layer `t` uses the divisor `X + t + 1`, including every index up to
the quotient. The extra successor accounts for index zero. -/
def layer (b : PTm 2) : PTm 2 :=
  let X := fstT (fstT (var 1))
  let Y := sndT (fstT (var 1))
  ap2 (prodF b) (succ (quo (X*Y) (succ (X + var 0)))) (sndT (var 1))

theorem layer_at (b : PTm 2) (X Y t z : PTm n) :
    Γ ⊢[PRAAx] inst2 (layer b) t (layerInput X Y z) ≐
      ap2 (prodF b) (succ (quo (X*Y) (succ (X+t)))) z := by
  unfold layerInput
  ipra_eval [layer,quo]

/-- At row `r`, retain copies strictly above that row. -/
def column (b : PTm 2) : PTm 2 :=
  let X := fstT (fstT (var 1))
  let Y := sndT (fstT (var 1))
  let r := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  pw (inst2 b (var 0) z) (monus (quo (X*Y) (maxT X (var 0))) r)

theorem column_at (b : PTm 2) (X Y r j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (column b) j (layerInput X Y (pairT r z)) ≐
      pw (inst2 b j z) (monus (quo (X*Y) (maxT X j)) r) := by
  unfold layerInput
  ipra_eval! [column,pw,quo,subst_maxT,subst_inst2]

theorem initial_column (b : PTm 2) (X Y j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (column b) j (layerInput X Y (pairT X z)) ≐
      pw (inst2 b j z) (width X Y j) :=
  column_at b X Y X j z

def remaining (b : PTm 2) (X Y r z : PTm n) :=
  ap2 (prodF (column b)) (succ Y) (layerInput X Y (pairT r z))

ipra_subst remaining [subst_layerInput]

private theorem remaining_congr (b : PTm 2) (X Y z : PTm n) {r s : PTm n}
    (h : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] remaining b X Y r z ≐ remaining b X Y s z :=
  congrAp2 (prodF (column b)) (.eqRefl _) (congrPairT (.eqRefl _) (congrPairT h (.eqRefl _)))

private theorem quotient_le (X Y d : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hd : Γ ⊢[PRAAx] le X d) : Γ ⊢[PRAAx] le (quo (X*Y) d) Y :=
  Common.mul_cancel_le hx (le_trans (mul_le_mul_right _ hd)
    (Division.mul_quo_le (Common.pos_of_one_le (le_trans hx hd))))

private theorem before_cut (X Y r j : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hy : Γ ⊢[PRAAx] lt r Y) (hj : Γ ⊢[PRAAx] lt j (succ (quo (X*Y) (succ r)))) :
    Γ ⊢[PRAAx] lt r (quo (X*Y) (maxT X j)) := by
  have low : Γ ⊢[PRAAx] le X (quo (X*Y) (succ r)) :=
    Division.le_quo_of_mul_le (.eqRefl (succ r))
      (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left X hy))
  have fit := maxT_le low (Order.le_of_lt_succ hj)
  exact Division.le_quo_of_mul_le (Common.pos_of_one_le (le_trans hx (le_maxT_l X j)))
    (le_congr (mul_comm _ _) (.eqRefl _) (Division.mul_le_of_le_quo (.eqRefl (succ r)) fit))

private theorem after_cut (X Y r j : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hj : Γ ⊢[PRAAx] lt (quo (X*Y) (succ r)) j) :
    Γ ⊢[PRAAx] monus (quo (X*Y) (maxT X j)) r ≐ monus (quo (X*Y) (maxT X j)) (succ r) := by
  have high := Division.lt_mul_of_quo_lt (.eqRefl (succ r)) (lt_of_lt_of_le hj (le_maxT_r X j))
  have done := Order.le_of_lt_succ (Division.quo_lt_of_lt_mul
    (Common.pos_of_one_le (le_trans hx (le_maxT_l X j)))
    (lt_congr (.eqRefl _) (mul_comm _ _) high))
  exact Prf.eqTrans done (Prf.eqSymm (le_trans done (le_succ_self r)))

/-- Advancing the cutoff by one removes exactly the next prefix product. -/
theorem remaining_step (b : PTm 2) (X Y r z : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hr : Γ ⊢[PRAAx] le X r) (hy : Γ ⊢[PRAAx] lt r Y) :
    Γ ⊢[PRAAx] remaining b X Y r z ≐
      remaining b X Y (succ r) z * ap2 (prodF b) (succ (quo (X*Y) (succ r))) z := by
  have cut := Order.succ_le_succ (quotient_le X Y (succ r) hx (le_trans hr (le_succ_self r)))
  unfold remaining
  refine prod_mul_prefix _ _ _ _ _ _ _ _ cut ?_ ?_
  · ipra_enter [hj] with [hx,hy] using [subst_layerInput,quo]
    have next := Common.monus_succ_of_lt (before_cut _ _ _ _ hx hy hj)
    exact (column_at b _ _ _ _ _).eqTrans ((congrAp2 powF next (.eqRefl _)).eqTrans
      ((pw_succ _ _).eqTrans (congrMul (column_at b _ _ _ _ _).eqSymm (.eqRefl _))))
  · ipra_enter [] with [hx] using [subst_layerInput,quo]
    ipra_scope i _ _ shifting [X,Y,r]
    have stop := after_cut X' Y' r' _ hx (le_add_right _ i)
    exact (column_at b _ _ _ _ _).eqTrans ((congrAp2 powF stop (.eqRefl _)).eqTrans
      (column_at b _ _ _ _ _).eqSymm)

theorem remaining_done (b : PTm 2) (X Y z : PTm n) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] remaining b X Y Y z ≐ one := by
  unfold remaining
  refine (prod_const_of _ _ one _ ?_).eqTrans (pw_base_one _)
  ipra_enter [_hj] with [hx] using [subst_layerInput,one]
  ipra_scope j _ _ shifting [X,Y]
  have done := quotient_le X' Y' _ hx (le_maxT_l X' j)
  exact (column_at b _ _ _ _ _).eqTrans ((congrAp2 powF done (.eqRefl _)).eqTrans (pw_zero _))

/-- Product over `0 ≤ j ≤ Y` with exponents `width X Y j` equals the
product over `X < r ≤ Y` of the products over `0 ≤ j ≤ ⌊X Y / r⌋`.
The empty outer interval gives one. -/
theorem product_layers (b : PTm 2) (X Y z : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] remaining b X Y X z ≐
      ap2 (prodF (layer b)) (monus Y X) (layerInput X Y z) := by
  have split : Γ ⊢[PRAAx] remaining b X Y X z ≐
      remaining b X Y (X + monus Y X) z * ap2 (prodF (layer b)) (monus Y X) (layerInput X Y z) := by
    ipra_induct_upto (monus Y X) using [subst_remaining,subst_layerInput]
    · exact ((congrMul (remaining_congr b X Y z (add_zero X)) (prod_zero _ _)).eqTrans
        (Common.mul_one_right _)).eqSymm
    · ipra_step [ih,ht] with [hx,hxy] using [subst_remaining,subst_layerInput]
      ipra_scope t _ Δ shifting [X,Y,z]
      have room : Δ ⊢[PRAAx] lt (X'+t) Y' :=
        le_congr (add_succ _ _) (eq_add_of_le hxy).eqSymm (add_le_add_left X' ht)
      have step := (remaining_step b X' Y' (X'+t) z' hx (le_add_right _ _) room).eqTrans
        (congrMul (remaining_congr b X' Y' z' (add_succ X' t).eqSymm) (layer_at b X' Y' t z').eqSymm)
      exact ih.eqTrans ((congrMul step (.eqRefl _)).eqTrans ((mul_assoc _ _ _).eqTrans
        (congrMul (.eqRefl _) ((mul_comm _ _).eqTrans (prod_succ' _ _ _).eqSymm))))
  have last := (remaining_congr b X Y z (eq_add_of_le hxy).eqSymm).eqTrans
    (remaining_done b X Y z hx)
  exact split.eqTrans ((congrMul last (.eqRefl _)).eqTrans (one_mul _))

/-- A precomputed factor table only needs the stated values on its support. -/
theorem product_layers_of (f b : PTm 2) (X Y w z : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift Y)) ⟶
      inst2 f (var 0) (Syn.shift w) ≐ pw (inst2 b (var 0) (Syn.shift z))
        (width (Syn.shift X) (Syn.shift Y) (var 0)))) :
    Γ ⊢[PRAAx] ap2 (prodF f) (succ Y) w ≐
      ap2 (prodF (layer b)) (monus Y X) (layerInput X Y z) := by
  refine Prf.eqTrans ?_ (product_layers b X Y z hx hxy)
  unfold remaining
  ipra_prod_congr [hj] using [subst_layerInput]
  exact (h.allOpen.wk.impE hj).eqTrans (initial_column b _ _ _ _).eqSymm

#print axioms product_layers
#print axioms product_layers_of

end AnalyticNumberTheory.ReciprocalWindow
end LeanProofs.IPRA
