import IPRADerivations.Core.EvalTactics
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenFactors
import IPRADerivations.Core.SumTactics

/-! # Rational frame columns for the open cell

At column i the scale is (M/D)^(2(ρ−i)) divided by N. The comparison
uses the ratio M/D directly, so it does not grow with the denominator
chosen for the approximation. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {ρ M D N b : PTm n}

def columnData (ρ M D N : PTm n) := pairT ρ (pairT M (pairT D N))

def columnShift : PTm 2 := two*monus (fstT (var 1)) (var 0)

def columnNum : PTm 2 := pw (fstT (sndT (var 1))) columnShift

def columnDen : PTm 2 :=
  let dn := sndT (sndT (var 1))
  sndT dn * pw (fstT dn) columnShift

ipra_subst columnData

theorem columnShift_at (ρ M D N i : PTm n) :
    Γ ⊢[PRAAx] inst2 columnShift i (columnData ρ M D N) ≐ two*monus ρ i := by
  ipra_eval [columnShift,columnData]

theorem columnNum_at (ρ M D N i : PTm n) :
    Γ ⊢[PRAAx] inst2 columnNum i (columnData ρ M D N) ≐ pw M (two*monus ρ i) := by
  ipra_eval [columnNum,columnShift,columnData]

theorem columnDen_at (ρ M D N i : PTm n) :
    Γ ⊢[PRAAx] inst2 columnDen i (columnData ρ M D N) ≐ N*pw D (two*monus ρ i) := by
  ipra_eval [columnDen,columnShift,columnData]

theorem columns_positive (ρ : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (dm : Γ ⊢[PRAAx] le D M) (hn : Γ ⊢[PRAAx] le one N) :
    let x := columnData ρ M D N
    Γ ⊢[PRAAx] le one (ap2 (prodF columnNum) (succ ρ) x) ⋏
      le one (ap2 (prodF columnDen) (succ ρ) x) := by
  intro x
  unfold x
  refine .andI ?_ ?_
  · ipra_prod_pos [_hi] with [hd,dm] using [subst_columnData]
    ipra_rw [columnNum_at]
    exact pw_one_le (le_trans hd dm) _
  · ipra_prod_pos [_hi] with [hd,hn] using [subst_columnData]
    ipra_rw [columnDen_at]
    exact Common.one_le_mul _ _ hn (pw_one_le hd _)

private theorem rational_column {t r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (dm : Γ ⊢[PRAAx] le D M)
    (hm : Γ ⊢[PRAAx] le M (D*pw b (num 23)))
    (hn : Γ ⊢[PRAAx] le one N) (cap : Γ ⊢[PRAAx] le N (pw b (num 60*t)))
    (hr : Γ ⊢[PRAAx] le r (two*t)) :
    Γ ⊢[PRAAx] le (N*pw D r) (pw M r*pw b (num 60*t)) ⋏
      le (pw M r) (N*pw D r*pw b (num 46*t)) ⋏ le r (two*t) := by
  refine .andI (le_congr (.eqRefl _) (mul_comm _ _) (Common.mul_le_mul cap (pw_le_pw r dm))) (.andI ?_ hr)
  have exp : Γ ⊢[PRAAx] le (num 23*r) (num 46*t) := by ipra_le 23*sl hr
  refine le_trans (pw_le_pw r hm) ?_
  exact le_congr (by ipra_pow_eq) (.eqRefl _)
    (Common.mul_le_mul (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw D r) hn))
      (pw_le_pw_exp hb exp))

theorem rational_columns (hb : Γ ⊢[PRAAx] le one b)
    (dm : Γ ⊢[PRAAx] le D M) (hm : Γ ⊢[PRAAx] le M (D*pw b (num 23)))
    (hn : Γ ⊢[PRAAx] le one N) (cap : Γ ⊢[PRAAx] le N (pw b (num 60*succ ρ))) :
    Γ ⊢[PRAAx] columnBounds columnNum columnDen columnShift (columnData ρ M D N) (succ ρ) b := by
  unfold columnBounds factorBounds
  ipra_enter [_hi] with [hb,dm,hm,hn,cap] using [subst_columnData]
  ipra_rw [columnNum_at,columnDen_at,columnShift_at]
  exact rational_column hb dm hm hn cap
    (mul_le_mul_left two (le_trans (Common.monus_le_self _ _) (le_succ_self _)))

theorem rational_factors (k : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (dm : Γ ⊢[PRAAx] le D M) (hm : Γ ⊢[PRAAx] le M (D*pw b (num 23)))
    (hn : Γ ⊢[PRAAx] le one N) (cap : Γ ⊢[PRAAx] le N (pw b (num 60*succ ρ))) :
    let x := columnData ρ M D N
    let t := succ ρ
    let S := ap2 (prodF columnNum) t x
    let T := ap2 (prodF columnDen) t x
    let L := weightedProduct columnNum columnShift x k t
    let K := weightedProduct columnDen columnShift x k t
    Γ ⊢[PRAAx] le T (S*pw b (num 60*pw t two)) ⋏
      le S (T*pw b (num 46*pw t two)) ⋏
      le (L*pw T k) (K*pw S k*pw b (num 92*pw t (num 3))) :=
  open_factors k hb (rational_columns hb dm hm hn cap)

#print axioms columns_positive
#print axioms rational_columns
#print axioms rational_factors

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
