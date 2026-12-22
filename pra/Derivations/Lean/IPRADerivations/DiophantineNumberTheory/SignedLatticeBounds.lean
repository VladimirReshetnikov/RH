import IPRADerivations.Core.OrderCertificates
import IPRADerivations.DiophantineNumberTheory.SignedLatticeParity
import IPRADerivations.Core.IntOrder

/-! # Bounds for squares under the two lattice parametrizations -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedLatticeBounds

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_ofNat zabs_tri zabs_neg zabs_scale zabs_congr)
open SignedLatticeParity (column first second cover comesFrom)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "u" => ZT.ofNat one

theorem plus (x y : ZT n) : Γ ⊢[PRAAx] le (zabs (x+y)) (zabs x+zabs y) :=
  zabs_tri (ZT.toZ_add _ _)

theorem minus (x y : ZT n) : Γ ⊢[PRAAx] le (zabs (x-y)) (zabs x+zabs y) :=
  le_congr (.eqRefl _) (congrAdd (.eqRefl _) (zabs_neg y)) (plus x (-y))

theorem add_both {x y a b : PTm n} (h : Γ ⊢[PRAAx] le x a) (k : Γ ⊢[PRAAx] le y b) :
    Γ ⊢[PRAAx] le (x+y) (a+b) := Common.add_le_add h k

private theorem half (L : PTm n) (z w : ZT n)
    (hw : Γ ⊢[PRAAx] le (zabs w) (L+L+one))
    (e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat two*z) w) :
    Γ ⊢[PRAAx] le (zabs z) L := by
  have h := le_congr ((zabs_congr (ZT.toZ_eq e).symm).eqTrans (zabs_scale _ _)) (.eqRefl _) hw
  apply Order.le_of_lt_succ
  apply Order.lt_of_mul_lt_mul_left (c := two)
  ipra_le sl h

private theorem branch (odd : Bool) (L : PTm n) (i j x y : ZT n)
    (hi : Γ ⊢[PRAAx] le (zabs i) L) (hj : Γ ⊢[PRAAx] le (zabs j) L)
    (h : Γ ⊢[PRAAx] comesFrom odd i j x y) :
    Γ ⊢[PRAAx] le (zabs x) L ⋏ le (zabs y) L := by
  have a := le_trans (plus i j) (add_both hi hj)
  have b := le_trans (minus i j) (add_both hi hj)
  have e := ZT.toZ_eq h.andE₁
  have q := ZT.toZ_eq h.andE₂
  have hu : Γ ⊢[PRAAx] le (zabs u) one := le_congr (zabs_ofNat one).eqSymm (.eqRefl _) (le_refl one)
  cases odd
  · simp only [column,Bool.false_eq_true,ite_false] at q
    exact .andI (half L x (i+j+u) (le_trans (plus _ _) (add_both a hu)) (by ipra_lc -e-q))
      (half L y (i-j-u) (le_trans (minus _ _) (add_both b hu)) (by ipra_lc -e+q))
  · simp only [column,ite_true] at q
    exact .andI (half L x (i+j) (le_trans a (le_add_right _ _)) (by ipra_lc -e-q))
      (half L y (i-j) (le_trans b (le_add_right _ _)) (by ipra_lc -e+q))

theorem inside (L : PTm n) (i j : ZT n)
    (hi : Γ ⊢[PRAAx] le (zabs i) L) (hj : Γ ⊢[PRAAx] le (zabs j) L) :
    Γ ⊢[PRAAx] le (zabs (first i j)) L ⋏ le (zabs (second i j)) L :=
  .orE (cover i j) (branch false L i j _ _ hi.wk hj.wk Prf.hyp0)
    (branch true L i j _ _ hi.wk hj.wk Prf.hyp0)

private theorem outside_branch (odd : Bool) (L : PTm n) (i j x y : ZT n)
    (hx : Γ ⊢[PRAAx] le (zabs x) L) (hy : Γ ⊢[PRAAx] le (zabs y) L)
    (h : Γ ⊢[PRAAx] comesFrom odd i j x y) :
    Γ ⊢[PRAAx] le (zabs i) (L+L+one) ⋏ le (zabs j) (L+L+one) := by
  refine .andI (le_congr (zabs_congr (ZT.toZ_eq h.andE₁).symm) (.eqRefl _)
    (le_trans (le_trans (plus x y) (add_both hx hy)) (le_add_right _ _))) ?_
  refine le_congr (zabs_congr (ZT.toZ_eq h.andE₂).symm) (.eqRefl _) ?_
  have a := le_trans (minus x y) (add_both hx hy)
  cases odd
  · exact le_trans (minus (x-y) u) (add_both a
      (le_congr (zabs_ofNat one).eqSymm (.eqRefl _) (le_refl one)))
  · exact le_trans a (le_add_right _ _)

theorem outside (L : PTm n) (i j : ZT n)
    (hx : Γ ⊢[PRAAx] le (zabs (first i j)) L) (hy : Γ ⊢[PRAAx] le (zabs (second i j)) L) :
    Γ ⊢[PRAAx] le (zabs i) (L+L+one) ⋏ le (zabs j) (L+L+one) :=
  .orE (cover i j) (outside_branch false L i j _ _ hx.wk hy.wk Prf.hyp0)
    (outside_branch true L i j _ _ hx.wk hy.wk Prf.hyp0)

#print axioms plus
#print axioms minus
#print axioms inside
#print axioms outside

end LeanProofs.IPRA.DiophantineNumberTheory.SignedLatticeBounds

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBounds
export LeanProofs.IPRA.DiophantineNumberTheory.SignedLatticeBounds (plus minus add_both inside outside)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBounds
