import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.GridDigit

/-! # A separate weight function for each coordinate of a finite grid

The index c runs through words of length f in radix m. At digit i
evaluate W on the digit with parameter (i,x). -/

set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.Grid

open_ipra
open LeanProofs.IPRA.Probability.ProductPower (dg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m f x c : PTm n}

def factor (W : PTm 2) : PTm 2 :=
  inst2 W (dg (fstT (sndT (var 1))) (var 0) (fstT (var 1)))
    (pairT (var 0) (sndT (sndT (var 1))))

def weight (W : PTm 2) : PTm 2 :=
  ap2 (prodF (factor W)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def totals (W : PTm 2) : PTm 2 :=
  ap2 (sumF W) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem factor_at (W : PTm 2) (i c m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (factor W) i (pairT c (pairT m x)) ≐ inst2 W (dg m i c) (pairT i x) := by
  ipra_eval [factor,dg,subst_inst2]
  refine congrInst2 W ?_ ?_ <;> ipra_pair_simp

theorem weight_at (W : PTm 2) (c f m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (weight W) c (pairT f (pairT m x)) ≐
      ap2 (prodF (factor W)) f (pairT c (pairT m x)) := by
  ipra_eval [weight]

theorem totals_at (W : PTm 2) (i m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (totals W) i (pairT m x) ≐ ap2 (sumF W) m (pairT i x) := by
  ipra_eval [totals]

theorem weight_step (W : PTm 2) (x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] lt c (m*pw m f)) :
    Γ ⊢[PRAAx] inst2 (weight W) c (pairT (succ f) (pairT m x)) ≐
      inst2 (weight W) (rem c (pw m f)) (pairT f (pairT m x)) *
        inst2 W (quo c (pw m f)) (pairT f x) := by
  refine (weight_at W _ _ _ _).eqTrans ((prod_succ _ _ _).eqTrans (congrMul ?_ ?_))
  · refine Prf.eqTrans ?_ (weight_at W _ _ _ _).eqSymm
    ipra_prod_congr [hi] with [hm]
    exact (factor_at W _ _ _ _).eqTrans ((congrInst2 W (digit_prefix hm hi).eqSymm
      (.eqRefl _)).eqTrans (factor_at W _ _ _ _).eqSymm)
  exact (factor_at W _ _ _ _).eqTrans (congrInst2 W (digit_head hm hc) (.eqRefl _))

#print axioms weight_step

end LeanProofs.IPRA.Foundations.Grid
