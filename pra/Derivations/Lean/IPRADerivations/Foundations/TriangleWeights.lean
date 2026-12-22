import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Foundations.SumLinear

/-! # Supporting lines of truncated triangular weights

The weight at `j` sums the first `j` entries of `N-1, N-2, …, 0, 0, …`.
The line through index `i` with slope `N-i` also touches at `i-1` when
`i > 0`. It strictly dominates every later weight, including past `N`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.TriangleWeights

open_ipra
open SumLinear (idB inst2_idB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tri (j : PTm n) := ap2 (sumF idB) j zero
def slope (N i : PTm n) := monus N i
def weight (N j : PTm n) := monus (tri N) (tri (slope N j))

ipra_subst tri [subst_ap2, ConciseIPRA.PTm.subst_zero]
ipra_subst slope [PTm.subst_monus]
ipra_subst weight [PTm.subst_monus, subst_tri, subst_slope]

theorem tri_zero : Γ ⊢[PRAAx] tri (zero : PTm n) ≐ zero :=
  sum_zero idB zero

theorem tri_congr {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] tri x ≐ tri y :=
  congrAp2 (sumF idB) h (.eqRefl zero)

theorem tri_step (d : PTm n) : Γ ⊢[PRAAx] tri (succ d) ≐ tri d + d := by
  simpa only [tri, inst2_idB] using sum_succ' (Γ := Γ) idB d zero

theorem tri_add (x y : PTm n) : Γ ⊢[PRAAx] tri (x + y) ≐ tri x + tri y + x * y := by
  refine Common.two_mul_cancel ?_
  ipra_lc [tri, two] natEq (SumLinear.tri (Γ := Γ) (x + y) zero) -
    natEq (SumLinear.tri (Γ := Γ) x zero) - natEq (SumLinear.tri (Γ := Γ) y zero)

theorem le_succ_tri (d : PTm n) : Γ ⊢[PRAAx] le d (succ (tri d)) := by
  refine .orE (zero_or_succ d) (Common.le_of_eq_zero Prf.hyp0) ?_
  have h : (d ≐ succ (pred d)) :: Γ ⊢[PRAAx] d ≐ succ (pred d) := Prf.hyp0
  exact le_congr h.eqSymm (congrSucc ((tri_congr h).eqTrans (tri_step _))).eqSymm
    (Order.succ_le_succ (le_add_left _ _))

theorem double_le_succ_tri (d : PTm n) : Γ ⊢[PRAAx] le (d + d) (succ (tri (succ d))) :=
  le_congr (.eqRefl _) ((succ_add _ _).eqTrans (congrSucc (tri_step d).eqSymm))
    (add_le_add_right d (le_succ_tri d))

private theorem split_tri {N i : PTm n} (h : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] tri N ≐ tri (slope N i) + (tri i + slope N i * i) :=
  (tri_congr ((eq_add_of_le h).eqTrans (add_comm _ _))).eqTrans
    ((tri_add _ _).eqTrans (add_assoc _ _ _))

theorem tri_mono {x y : PTm n} (h : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] le (tri x) (tri y) :=
  le_congr (.eqRefl _) (split_tri h).eqSymm (le_trans (le_add_right _ _) (le_add_left _ _))

theorem weight_le (N j : PTm n) : Γ ⊢[PRAAx] le (weight N j) (tri N) :=
  Common.monus_le_self _ _

theorem weight_top (N : PTm n) : Γ ⊢[PRAAx] weight N N ≐ tri N :=
  monus_eq_of_right_zero ((tri_congr (monus_self N)).eqTrans tri_zero)

private theorem tangent_le {N i : PTm n} (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] weight N i ≐ tri i + slope N i * i :=
  Common.monus_of_eq (split_tri hi)

theorem tangent (N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] weight N i ≐ tri i + slope N i * i :=
  tangent_le (le_of_lt hi)

private theorem split_slope {N i j : PTm n} (hi : Γ ⊢[PRAAx] le i N) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] slope N j ≐ slope N i + slope i j := by
  ipra_lc [slope] natEq (eq_add_of_le hi) + natEq (eq_add_of_le hj) -
    natEq (eq_add_of_le (le_trans hj hi))

/-- The gap on the left equals `tri (i-j)`. -/
theorem before (N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] le (weight N j) (tri i + slope N i * j) := by
  have a := le_of_lt hi
  have b := le_of_lt hj
  refine le_of_eq_add (d := tri (slope i j)) ?_
  ipra_lc natEq (split_tri b) - natEq (tangent_le (le_trans b a)) - 𝔞 j * natEq (split_slope a b)

/-- Up to the endpoint the gap on the right equals `tri (j-i) + (j-i)`. -/
private theorem after_inside {N i j : PTm n} (hj : Γ ⊢[PRAAx] lt i j) (h : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] lt (weight N j) (tri i + slope N i * j) := by
  let d := slope j i
  have b := le_of_lt hj
  have gap : Γ ⊢[PRAAx] tri i + slope N i * j ≐ weight N j + (tri d + d) := by
    ipra_lc [tri, d, slope] 𝔞 j * natEq (split_slope h b) - natEq (split_tri b) - natEq (tangent_le h) +
      𝔞 d * natEq (eq_add_of_le b) - natEq (SumLinear.tri (Γ := Γ) d zero)
  exact le_congr (succ_eq_add_one _).eqSymm gap.eqSymm
    (add_le_add_left _ (le_trans (Common.one_le_monus_of_lt i j hj) (le_add_left _ _)))

theorem after (N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] lt (weight N j) (tri i + slope N i * j) := by
  refine .orE (lt_or_le N j) ?_ (after_inside hj.wk Prf.hyp0)
  have top : lt N j :: Γ ⊢[PRAAx] lt (tri N) (tri i + slope N i * N) :=
    lt_congr (weight_top N) (.eqRefl _) (after_inside hi.wk (le_refl N))
  exact lt_of_lt_of_le (lt_of_le_of_lt (weight_le N j) top)
    (add_le_add_left _ (mul_le_mul_left _ (le_of_lt Prf.hyp0)))

end LeanProofs.IPRA.Foundations.TriangleWeights
