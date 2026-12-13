import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadZetaGeometric

/-! A finite Euler majorant with f slots over each integer from 2 through L+1. The denominator records the contribution of the zero exponent vector. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadZeta

open_ipra
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

def top : PTm 2 :=
  let x := var 1
  pw (geom (factor (var 0) (fstT (sndT x))) (sndT (sndT x))) (fstT x)

def bottom : PTm 2 :=
  let x := var 1
  pw (pw (factor (var 0) (fstT (sndT x))) (sndT (sndT x))) (fstT x)

def total (f d h L : PTm n) := ap2 (prodF top) L (pairT f (pairT d h))
def principal (f d h L : PTm n) := ap2 (prodF bottom) L (pairT f (pairT d h))

ipra_subst total
ipra_subst principal

theorem next_total (f d h L : PTm n) :
    Γ ⊢[PRAAx] total f d h (succ L) ≐ total f d h L*pw (geom (factor L d) h) f := by
  refine (prod_succ top _ _).eqTrans (congrMul (.eqRefl _) ?_)
  ipra_eval [top,subst_geom,subst_factor]

theorem next_principal (f d h L : PTm n) :
    Γ ⊢[PRAAx] principal f d h (succ L) ≐ principal f d h L*pw (pw (factor L d) h) f := by
  refine (prod_succ bottom _ _).eqTrans (congrMul (.eqRefl _) ?_)
  ipra_eval [bottom,subst_factor]

theorem combine (T i U V a b : PTm n) (ht : Γ ⊢[PRAAx] le one T)
    (ih : Γ ⊢[PRAAx] le (T*(i+T+one)*U) (succ T*(i+T)*V))
    (cur : Γ ⊢[PRAAx] le ((i+T)*(i+T+two)*a) ((i+T+one)*(i+T+one)*b)) :
    Γ ⊢[PRAAx] le (T*(succ i+T+one)*(U*a)) (succ T*(succ i+T)*(V*b)) := by
  have pos : Γ ⊢[PRAAx] le one (i+T) := le_trans ht (le_add_left _ _)
  apply Common.mul_cancel_le (Common.one_le_mul _ _ pos (show Γ ⊢[PRAAx] le one (i+T+one) by ipra_le!))
  exact le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul ih cur)

#print axioms next_total
#print axioms next_principal
#print axioms combine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadZeta
