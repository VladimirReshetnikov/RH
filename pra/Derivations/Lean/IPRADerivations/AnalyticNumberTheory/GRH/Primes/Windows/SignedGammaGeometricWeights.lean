import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaMomentBudget
import IPRADerivations.Analysis.Exponential.FiniteSeries.BinomialComparison.ExponentialBinomialSum

/-! The rational geometric approximation to the exponential weight has
one denominator for the whole finite grid. Its central mass has an
explicit positive lower bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricWeights

open_ipra
open LeanProofs.IPRA.Analysis.ExponentialBinomialSum (eb_lower en_le)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.Foundations.MixedRadix (pos_of_lt)
open SignedGammaWindowSelection (Grid)
open SignedGammaMomentBudget (centralMass central_mass_of_weight_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of `(S/(S+1))^i` at the common denominator
`9*(S+1)^N`, for `i ≤ N`. The common factor of nine makes
the central lower bound integral without rounding. -/
def weight (i S N : PTm n) : PTm n :=
  num 9*pw S i*pw (succ S) (monus N i)

/-- The existing factorial-normalized Euler bound gives
`(S+1)^S ≤ 3*S^S` for `S ≥ 1`. -/
private theorem euler_bound (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (pw (succ S) S) (num 3*pw S S) := by
  let T := succ (pred S)
  have e : Γ ⊢[PRAAx] S ≐ T := pos_of_lt hS
  have atT := en_le (Γ := Γ) (pred S)
  have atS := le_congr (congrAp2 _ e.eqSymm (.eqRefl _))
    (congrMul (.eqRefl (num 3)) (congrAp2 factF e.eqSymm (.eqRefl _))) atT
  have bound : Γ ⊢[PRAAx] le (fact S*pw (succ S) S)
      (fact S*(num 3*pw S S)) :=
    le_trans (eb_lower S) (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (pw S S) atS))
  exact mul_le_cancel_at (fact_pos S) bound

private theorem upper_at_two (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (pw (succ S) (S+S)) (num 9*pw S (S+S)) := by
  have e := euler_bound S hS
  have mul : Γ ⊢[PRAAx] le (pw (succ S) S*pw (succ S) S)
      ((num 3*pw S S)*(num 3*pw S S)) := Common.mul_le_mul e e
  exact le_congr (pw_add (succ S) S S).eqSymm
    ((by ipra_ring : Γ ⊢[PRAAx] (num 3*pw S S)*(num 3*pw S S) ≐ num 9*(pw S S*pw S S)).eqTrans
      (congrMul (.eqRefl _) (pw_add S S S).eqSymm)) mul

/-- The same bound holds for all earlier exponents, since the base ratio
`(S+1)/S` is at least one. -/
private theorem upper_before_two (i S : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i (S+S)) : Γ ⊢[PRAAx] le (pw (succ S) i) (num 9*pw S i) := by
  let d := monus (S+S) i
  have relation : Γ ⊢[PRAAx] (S+S) ≐ i+d := eq_add_of_le hi
  have rise := pw_le_pw d (le_succ_self (Γ := Γ) S)
  have changes (r : PTm n) : Γ ⊢[PRAAx] pw r (S+S) ≐ pw r i*pw r d :=
    (congrAp2 powF relation (.eqRefl _)).eqTrans (pw_add r i d)
  have common : Γ ⊢[PRAAx] le (pw (succ S) i*pw S d) (num 9*(pw S i*pw S d)) :=
    le_trans (le_congr (.eqRefl _) (changes (succ S)).eqSymm (mul_le_mul_left (pw (succ S) i) rise))
      (le_congr (.eqRefl _) (congrMul (.eqRefl _) (changes S)) (upper_at_two S hS))
  have positive : Γ ⊢[PRAAx] le one (pw S d) := pw_one_le hS d
  exact mul_le_cancel_at (pos_of_lt positive) (le_congr (by ipra_ring) (by ipra_ring) common)

/-- On the central interval the geometric weight is at least one ninth,
uniformly in the grid denominator and horizon. -/
theorem weight_lower (i S N : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i (S+S)) (hcut : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] le (pw (succ S) N) (weight i S N) := by
  have split := (congrAp2 powF (eq_add_of_le hcut) (.eqRefl (succ S))).eqTrans
    (pw_add (succ S) i (monus N i))
  exact le_congr split.eqSymm (.eqRefl _)
    (mul_le_mul_right (pw (succ S) (monus N i)) (upper_before_two i S hS hi))

/-- Use the exact rational geometric samples with the specified horizon. -/
def geometricGrid (grid : Grid) (horizon : PTm 1) : Grid :=
  let w := weight (var 0) (Grid.scalarAt grid.denominator (var 1)) (Grid.scalarAt horizon (var 1))
  { grid with weight := w }

/-- The central mass bound for the actual geometric grid. It includes
the full interval of `S` consecutive rows at the common denominator,
and supplies the mass term in the signed moment budget. -/
theorem central_mass (grid : Grid) (horizon : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (Grid.scalarAt grid.denominator x+Grid.scalarAt grid.denominator x)
      (Grid.scalarAt horizon x)) :
    let S := Grid.scalarAt grid.denominator x
    let N := Grid.scalarAt horizon x
    let k := Grid.scalarAt grid.order x
    let a := Grid.scalarAt grid.scale x
    Γ ⊢[PRAAx] le (S*pw S (k+k)*pw (succ S) N*pw a k)
      (centralMass (geometricGrid grid horizon) N x) := by
  intro S N k a
  apply central_mass_of_weight_floor (geometricGrid grid horizon) N x (pw (succ S) N) hN
  refine .allI (.impI ?_)
  let s := Syn.shift S
  let u : PTm (n+1) := s+var 0
  let T := Syn.shift N
  let Δ := lt (var 0) s :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] le one s := (Order.shift_one_le hS).wk
  have hi : Δ ⊢[PRAAx] le u (s+s) := add_le_add_left s (le_of_lt Prf.hyp0)
  have hn : Δ ⊢[PRAAx] le (s+s) T := by
    simpa only [s, S, T, N, Syn.shift, PTm.subst_add] using (Order.shift_le hN).wk
  have lower := weight_lower u s T hs hi (le_trans hi hn)
  simpa only [Δ, geometricGrid, weight, inst2, Grid.scalarAt, S, N, s, T, u, Syn.shift, Syn.subst_subst,
    PTm.subst_mul, subst_ap2, PTm.subst_monus, PTm.subst_num, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_one, Matrix.cons_val_zero] using lower

/-- The next weight at horizon `N+1` pays the current weight at horizon
`N` and leaves the same expression at horizon `N+1`. -/
private theorem weight_step (i S N : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] weight i S N+weight (succ i) S (succ N) ≐ weight i S (succ N) := by
  let d := monus N i
  have next : Γ ⊢[PRAAx] weight (succ i) S (succ N) ≐
      num 9*(pw S i*S)*pw (succ S) d :=
    congrMul (congrMul (.eqRefl _) (pw_succ S i))
      (congrAp2 powF (succ_monus_succ N i) (.eqRefl _))
  have old : Γ ⊢[PRAAx] weight i S (succ N) ≐
      num 9*pw S i*(pw (succ S) d*succ S) :=
    congrMul (.eqRefl _)
      ((congrAp2 powF (Common.monus_succ_of_le hi) (.eqRefl _)).eqTrans (pw_succ _ _))
  exact (congrAdd (.eqRefl _) next).eqTrans
    ((by unfold weight d; ipra_ring : Γ ⊢[PRAAx]
      weight i S N+num 9*(pw S i*S)*pw (succ S) d ≐ num 9*pw S i*(pw (succ S) d*succ S)).eqTrans old.eqSymm)

private theorem weight_at (grid : Grid) (horizon : PTm 1) (i x : PTm n) :
    inst2 (geometricGrid grid horizon).weight i x =
      weight i (Grid.scalarAt grid.denominator x) (Grid.scalarAt horizon x) := by
  simp only [geometricGrid, weight, inst2, Grid.scalarAt, PTm.subst_mul, subst_ap2, PTm.subst_monus,
    PTm.subst_num, ConciseIPRA.PTm.subst_succ, Syn.subst_subst, Syn.subst_var, Matrix.cons_val_one,
    Matrix.cons_val_zero]

/-- The exact geometric prefix weighs at most `S+1` times its common
denominator. This is the zeroth moment used in bounding the tails. -/
theorem total_mass (grid : Grid) (horizon : PTm 1) (x : PTm n) :
    let S := Grid.scalarAt grid.denominator x
    let N := Grid.scalarAt horizon x
    Γ ⊢[PRAAx] le (ap2 (sumF (geometricGrid grid horizon).weight) N x)
      (num 9*pw (succ S) (succ N)) := by
  intro S N
  let f := (geometricGrid grid horizon).weight
  let g := (geometricGrid grid (succ horizon)).weight
  have bound := sum_le_of_decrease (Γ := Γ) f g N x (.allI (.impI (by
    rw [weight_at, weight_at, weight_at]
    have hs : Grid.scalarAt (succ horizon) (Syn.shift x) = succ (Syn.shift N) := by
      simp only [Grid.scalarAt, N, Syn.shift, ConciseIPRA.PTm.subst_succ, Syn.subst_subst]
    have hd : Grid.scalarAt grid.denominator (Syn.shift x) = Syn.shift S := by
      simp only [Grid.scalarAt, S, Syn.shift, Syn.subst_subst]
    have hn : Grid.scalarAt horizon (Syn.shift x) = Syn.shift N := by
      simp only [Grid.scalarAt, N, Syn.shift, Syn.subst_subst]
    rw [hs, hd, hn]
    exact le_congr (weight_step (var 0) (Syn.shift S) (Syn.shift N) (le_of_lt Prf.hyp0)).eqSymm
      (.eqRefl _) (le_refl _))))
  rw [show inst2 g zero x = weight zero S (succ N) by
    unfold g
    rw [weight_at]
    simp only [Grid.scalarAt, N, S, ConciseIPRA.PTm.subst_succ]] at bound
  have atZero : Γ ⊢[PRAAx] weight zero S (succ N) ≐ num 9*pw (succ S) (succ N) := by
    unfold weight
    refine (congrMul (congrMul (.eqRefl _) (pw_zero S))
      (congrAp2 powF (monus_zero (succ N)) (.eqRefl _))).eqTrans ?_
    ipra_ring
  exact le_trans (le_add_right _ _) (le_congr (.eqRefl _) atZero bound)

open SignedGammaMomentBudget (componentMoment grid_moment_gap_scaled order tailMass)

/-- The central mass scale before multiplication by `a^k`. -/
def centralScale (S N k : PTm n) : PTm n :=
  S*pw S (k+k)*pw (succ S) N

/-- The geometric weights supply the central mass at every admissible
horizon. The signed moment and tail bounds are measured in units of
`S * centralScale S N k`, matching the extra `S` in the exact growth
bound. The remaining threshold is a comparison with the window scale. -/
theorem geometric_moment_gap (grid : Grid) (horizon : PTm 1) (x b Bf Bg G J : PTm n)
    (hS : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (Grid.scalarAt grid.denominator x+Grid.scalarAt grid.denominator x)
      (Grid.scalarAt horizon x))
    (ha : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.scale x))
    (hUpos : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] Grid.scalarAt grid.order x ≐ order b)
    (hU : Γ ⊢[PRAAx] Grid.scalarAt grid.multiplier x*Grid.scalarAt grid.denominator x ≐
      Grid.scalarAt grid.tolerance x*pw (Grid.scalarAt grid.scale x) b)
    (hc : Γ ⊢[PRAAx] le (Grid.scalarAt grid.place x)
      (Grid.scalarAt grid.multiplier x*pw (Grid.scalarAt grid.scale x) (num 12))) :
    let g := geometricGrid grid horizon
    let S := Grid.scalarAt grid.denominator x
    let N := Grid.scalarAt horizon x
    let m := centralScale S N (Grid.scalarAt grid.order x)
    (Γ ⊢[PRAAx] le (componentMoment g g.fpos N x) (componentMoment g g.fneg N x+Bf)) →
    (Γ ⊢[PRAAx] le (componentMoment g g.gneg N x) (componentMoment g g.gpos N x+Bg)) →
    (Γ ⊢[PRAAx] le (Bf+Bg) (S*m*G)) →
    (Γ ⊢[PRAAx] le (tailMass g N x) (S*m*J)) →
    (Γ ⊢[PRAAx] lt (G+two*Grid.scalarAt grid.growth x*J) (Grid.scalarAt grid.scale x)) →
    (Γ ⊢[PRAAx] lt (ap2 (sumF g.paidColumn) N x) (ap2 (sumF g.targetColumn) N x)) := by
  intro g S N m hf hg moments tail bound
  let C := Grid.scalarAt grid.growth x
  have hmass : Γ ⊢[PRAAx] le one m := by
    unfold m centralScale
    refine Common.one_le_mul _ _ ?_ (pw_one_le (Common.one_le_succ _) _)
    exact Common.one_le_mul _ _ hS (pw_one_le hS _)
  have total : Γ ⊢[PRAAx] le (Bf+Bg+two*C*tailMass g N x) (S*m*(G+two*C*J)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ moments (mul_le_mul_left (two*C) tail))
  have threshold := lt_of_le_of_lt total (Order.mul_lt_mul_left (Common.one_le_mul _ _ hS hmass) bound)
  exact grid_moment_gap_scaled g N x b S Bf Bg m ha hUpos hk hU hc hf hg
    (central_mass grid horizon x hS hN) threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricWeights
