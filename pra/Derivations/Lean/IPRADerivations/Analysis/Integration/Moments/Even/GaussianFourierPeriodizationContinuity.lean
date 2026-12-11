import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodization

/-! The finite Gaussian periodization has a shared bound and small
oscillation near either side of its seam. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierPeriodizationContinuity

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianFourierPeriodization (paired pairedBody paired_at rowData subst_rowData period gaussian_increment)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (canonical positive_product qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianUniformFiniteSumBound (uniform_sum_bound summandsBounded)
open MetricTactics (bounded_sum_same)
open QSumTactics (qsum_distance_add_same qsum_distance_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

theorem period_canonical (p c d P K r : PTm n) : Γ ⊢[PRAAx] canonical (period p c d P K r) := sum_canonical _ _ _

theorem period_bound (p c d P K r : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (period p c d P K r) (num 4*K) one := by
  have hB := positive_product (Γ := Γ) d (P*P) hd (positive_product _ _ hP hP)
  have rows : Γ ⊢[PRAAx] summandsBounded pairedBody K (rowData p c d P r) (two+two) one := by
    ipra_enter [_live] with [hB] using [Syn.shift, subst_rowData, PTm.subst_mul]
    let sh (u : PTm n) := Syn.shift u
    let k : PTm (n+1) := var 0
    let N := sh d*(sh P*sh P)
    have front := observation_bound (sh p) (sh c*((k*sh P+sh r)*(k*sh P+sh r))) N hB
    let a := monus (succ k*sh P) (sh r)
    have back := observation_bound (sh p) (sh c*(a*a)) N hB
    exact GaussianRationalReciprocal.bound_congr (paired_at (sh p) (sh c) (sh d) (sh P) k (sh r)).eqSymm
      (.eqRefl _) (.eqRefl _) (bounded_sum_same (le_refl one) front back)
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (uniform_sum_bound pairedBody K (rowData p c d P r) (two+two) one (le_refl one) rows)

private theorem weight_congr (p P c d : PTm n) {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] weight p a P c d ≐ weight p b P c d := by
  ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl p, e, .eqRefl P, .eqRefl c, .eqRefl d] using [subst_weight]

private theorem paired_reflect (p c d P k r : PTm n) (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] paired p c d P k (monus P r) ≐ paired p c d P k r := by
  let a := succ k*P
  let u := monus P r
  have span : Γ ⊢[PRAAx] a ≐ k*P+P := by unfold a; ipra_ring
  have range : Γ ⊢[PRAAx] le P a := le_congr (.eqRefl _) span.eqSymm (le_add_left _ _)
  have left := eq_add_of_le (Γ := Γ) (le_trans hr range)
  have right := eq_add_of_le (Γ := Γ) (le_trans (GaussianMonicResidualRadius.monus_le_left P r) range)
  have point := eq_add_of_le (Γ := Γ) hr
  have front : Γ ⊢[PRAAx] k*P+u ≐ monus a r := by ipra_lc natEq left-natEq span-natEq point
  have back : Γ ⊢[PRAAx] monus a u ≐ k*P+r := by ipra_lc -natEq right+natEq span+natEq point
  exact (qadd_congr (weight_congr p P c d front) (weight_congr p P c d back)).eqTrans (qadd_commutative _ _)

theorem period_reflect (p c d P K r : PTm n) (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] period p c d P K (monus P r) ≐ period p c d P K r := by
  unfold period
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] with [hr] using [Syn.shift, subst_rowData, PTm.subst_monus]
  let sh (u : PTm n) := Syn.shift u
  let k : PTm (n+1) := var 0
  exact (paired_at (sh p) (sh c) (sh d) (sh P) k (monus (sh P) (sh r))).eqTrans
    ((paired_reflect (sh p) (sh c) (sh d) (sh P) k (sh r) hr).eqTrans
      (paired_at (sh p) (sh c) (sh d) (sh P) k (sh r)).eqSymm)

private theorem paired_near (p c d P K k r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] lt k K) (hr : Γ ⊢[PRAAx] le r P) : Γ ⊢[PRAAx]
    distanceBounded (paired p c d P k r) (paired p c d P k zero)
      (two*(num 16*c*K*r*unit p+num 14*d*P)) (d*P*unit p) := by
  let u := k*P
  let v := succ k*P
  let w := monus v r
  let N := d*P*unit p
  let E := num 16*c*K*r*unit p+num 14*d*P
  have hN := positive_product (Γ := Γ) (d*P) (unit p) (positive_product _ _ hd hP) (unit_positive p)
  have step : Γ ⊢[PRAAx] v ≐ u+P := by unfold v u; ipra_ring
  have right := mul_le_mul_right (Γ := Γ) P (show Γ ⊢[PRAAx] le (succ k) K from hk)
  have ht : Γ ⊢[PRAAx] le (u+r) (K*P) := le_trans (add_le_add_left u hr) (le_congr step (.eqRefl _) right)
  have first := distance_congr (.eqRefl _) (weight_congr p P c d (add_zero u).eqSymm) (.eqRefl _) (.eqRefl _)
    (gaussian_increment p u r P c d K hP hd ht)
  have cut : Γ ⊢[PRAAx] le r v := le_trans hr (le_congr (.eqRefl _) step.eqSymm (le_add_left _ _))
  have split : Γ ⊢[PRAAx] w+r ≐ v := (add_comm w r).eqTrans (eq_add_of_le cut).eqSymm
  have hw : Γ ⊢[PRAAx] le (w+r) (K*P) := le_congr split.eqSymm (.eqRefl _) right
  have second := distance_symmetric _ _ E N hN (gaussian_increment p w r P c d K hP hd hw)
  have moved := distance_congr (.eqRefl _)
    (weight_congr p P c d (split.eqTrans (monus_eq_of_right_zero (.eqRefl (zero : PTm n))).eqSymm))
    (.eqRefl _) (.eqRefl _) second
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold E; ipra_ring) (.eqRefl _)
    (qsum_distance_add_same hN first moved)

/-- On either side of the period seam, the full paired sum inherits
the finite Gaussian's uniform spatial continuity. -/
theorem period_near_zero (p c d P K r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le r P) : Γ ⊢[PRAAx]
    distanceBounded (period p c d P K r) (period p c d P K zero)
      (K*(two*(num 16*c*K*r*unit p+num 14*d*P))) (d*P*unit p) := by
  let N := d*P*unit p
  let E := two*(num 16*c*K*r*unit p+num 14*d*P)
  have hN := positive_product (Γ := Γ) (d*P) (unit p) (positive_product _ _ hd hP) (unit_positive p)
  apply qsum_distance_bounded pairedBody pairedBody K (rowData p c d P r) (rowData p c d P zero) E N hN
  ipra_enter [hk] with [hP, hd, hr] using [Syn.shift, subst_rowData, E, N, PTm.subst_mul,
    GaussianCoefficientNameBounds.subst_unit]
  let sh (u : PTm n) := Syn.shift u
  let k : PTm (n+1) := var 0
  exact distance_congr (paired_at (sh p) (sh c) (sh d) (sh P) k (sh r)).eqSymm
    (paired_at (sh p) (sh c) (sh d) (sh P) k zero).eqSymm (.eqRefl _) (.eqRefl _)
    (paired_near (sh p) (sh c) (sh d) (sh P) (sh K) k (sh r) hP hd hk hr)

theorem period_near_wrap (p c d P K r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le r P) : Γ ⊢[PRAAx]
    distanceBounded (period p c d P K r) (period p c d P K zero)
      (K*(two*(num 16*c*K*(monus P r)*unit p+num 14*d*P))) (d*P*unit p) :=
  distance_congr (period_reflect p c d P K r hr) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (period_near_zero p c d P K (monus P r) hP hd (GaussianMonicResidualRadius.monus_le_left P r))

#print axioms period_bound
#print axioms period_near_wrap

end LeanProofs.IPRA.Analysis.GaussianFourierPeriodizationContinuity
