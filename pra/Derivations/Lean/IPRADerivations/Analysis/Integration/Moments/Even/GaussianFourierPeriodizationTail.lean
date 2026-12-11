import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationContinuity
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareInterval

/-! The actual finite periodization has a cutoff error uniform over
a whole circle, once its observation clock pays for the last row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierPeriodizationTail

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerDecayFactorBounds (original_decay_matches_reciprocal)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianEulerWeightedHalfDecay (radius_reciprocal)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierPeriodization (paired paired_at pairedBody rowData subst_rowData period)
open GaussianNameEquivalence (cross_symm cross_diagonal_at)
open GaussianPositiveRationalExponentialDecay (expF expData inverseData exact_reciprocal_weighted_decay)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (power_one)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open MetricTactics (bounded_sum_same)
open Products (fact)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open QSumTactics (qsum_split_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem inverse_decay_bound (p a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] bounded (ap2 (GaussianNameReciprocal.nameF expF) p (inverseData a b one)) b a := by
  let y := ap2 (GaussianNameReciprocal.nameF expF) p (inverseData a b one)
  let w := radiusPoint a b
  let v := radiusPoint b a
  have canon := GaussianRationalHorner.ofGaussian_canonical (Γ := Γ) (GaussianDominantPairAlgebra.radiusNumerator a) b hb
  have fact1 : Γ ⊢[PRAAx] fact one ≐ one :=
    (fact_succ zero zero).eqTrans ((congrMul (fact_zero zero) (.eqRefl _)).eqTrans (by ipra_ring))
  have product : Γ ⊢[PRAAx] bounded (qmul w y) one one :=
    bound_congr (qmul_congr (power_one w canon) (.eqRefl _)) fact1 (.eqRefl _)
      (exact_reciprocal_weighted_decay a b one p ha hb)
  have raw := bounded_product v (qmul w y) b a one one ha (le_refl one) (radius_bounded b a ha) product
  have yCan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical y :=
    GaussianNameReciprocal.name_canonical expF zero (expData a b one) p
  have cancel : Γ ⊢[PRAAx] qmul v (qmul w y) ≐ y :=
    (qmul_associative v w y).eqSymm.eqTrans
      ((qmul_congr (radius_reciprocal a b ha hb) (.eqRefl y)).eqTrans
        (one_mul_canonical y yCan))
  exact bound_congr cancel (Common.mul_one_right _) (Common.mul_one_right _) raw

private theorem node_decay (p a P c d k K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) (space : Γ ⊢[PRAAx] le (k*P) a) (range : Γ ⊢[PRAAx] le k K)
    (hour : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit p)) :
    Γ ⊢[PRAAx] bounded (weight p a P c d) (two*d) (c*(k*k)) := by
  let A := c*(a*a)
  let B := d*(P*P)
  let E := c*(k*k)
  let U := unit p
  let x := weight p a P c d
  let y := ap2 (GaussianNameReciprocal.nameF expF) p (inverseData A B one)
  have ha := le_trans (positive_product (Γ := Γ) k P hk hP) space
  have hA := positive_product (Γ := Γ) c (a*a) hc (positive_product _ _ ha ha)
  have hB := positive_product (Γ := Γ) d (P*P) hd (positive_product _ _ hP hP)
  have hE := positive_product (Γ := Γ) c (k*k) hc (positive_product _ _ hk hk)
  have hU := unit_positive (Γ := Γ) p
  have expCap : Γ ⊢[PRAAx] le (B*E) (d*A) := by
    have square := Common.mul_le_mul space space
    unfold A B E
    ipra_le 𝔞 c*𝔞 d*sl square
  have doubled : Γ ⊢[PRAAx] le (two*E) U := by
    unfold E
    exact le_trans (le_congr (by ipra_ring) (.eqRefl _)
      (mul_le_mul_left (two*c) (Common.mul_le_mul range range))) hour
  have upper := bounded_radius_mono _ _ _ _ _ hA hE expCap (inverse_decay_bound p A B hA hB)
  have near := cross_diagonal_at p (cross_symm _ _ _ _ (original_decay_matches_reciprocal A B one hB))
  have oneRow : Γ ⊢[PRAAx] bounded (GaussianRationalMetric.qsub x y) d E :=
    bounded_radius_mono _ _ _ _ _ hU hE
      (le_trans doubled (le_congr (Common.mul_one_right U) (mul_comm U d) (mul_le_mul_left U hd))) near
  have recovered := GaussianRationalLinearProduct.add_sub_right (Γ := Γ) y x
    (GaussianRadiusExponentialName.sample_canonical _ _ _ (decayPoint A B))
  exact bound_congr recovered (by ipra_ring) (.eqRefl _) (bounded_sum_same hE upper oneRow)

private theorem paired_decay (p c d P r k K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) (hr : Γ ⊢[PRAAx] le r P) (range : Γ ⊢[PRAAx] le k K)
    (hour : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit p)) :
    Γ ⊢[PRAAx] bounded (paired p c d P k r) (num 4*d) (c*(k*k)) := by
  have left : Γ ⊢[PRAAx] le (k*P) (k*P+r) := le_add_right _ _
  have right : Γ ⊢[PRAAx] le (k*P) (monus (succ k*P) r) := by
    have rWithin : Γ ⊢[PRAAx] le r (succ k*P) :=
      le_trans hr (le_congr (one_mul P) (.eqRefl _) (mul_le_mul_right P (Common.one_le_succ k)))
    have cut := eq_add_of_le rWithin
    have shorter := eq_add_of_le hr
    have read : Γ ⊢[PRAAx] monus (succ k*P) r ≐ k*P+monus P r := by
      ipra_lc natEq shorter-natEq cut
    exact le_congr (.eqRefl _) read.eqSymm (le_add_right _ _)
  have g := node_decay p (k*P+r) P c d k K hP hc hd hk left range hour
  have h := node_decay p (monus (succ k*P) r) P c d k K hP hc hd hk right range hour
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_sum_same (positive_product _ _ hc (positive_product _ _ hk hk)) g h)

/-- Truncating the original even periodization after a fixed positive
number of rows changes every point of the period by at most 16d/(cN). -/
theorem periodization_tail (p c d P r N L : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le r P)
    (hour : Γ ⊢[PRAAx] le (two*c*((N+L)*(N+L))) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P (N+L) r) (period p c d P N r) (num 16*d) (c*N) := by
  let x := rowData p c d P r
  let f := pairedBody
  have rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB f) N L (num 16*d) c (pairT N x) := by
    unfold scaledRowsBoundedOn
    ipra_enter [hi] with [hP, hc, hd, hN, hr, hour] using [x, Syn.shift, subst_rowData, subst_pairT, unit, PTm.subst_mul, PTm.subst_add]
    let sh (w : PTm n) := Syn.shift w
    let i : PTm (n+1) := var 0
    let k := sh N+i
    let x' := rowData (sh p) (sh c) (sh d) (sh P) (sh r)
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    have entry := (inst2_offB_pair (Γ := Δ) f i (sh N) x').eqTrans
      (paired_at (sh p) (sh c) (sh d) (sh P) k (sh r))
    have positive := le_trans hN (le_add_right (sh N) i)
    have body := paired_decay (sh p) (sh c) (sh d) (sh P) (sh r) k (sh N+sh L)
      hP hc hd positive hr (add_le_add_left (sh N) (le_of_lt hi)) hour
    have doubled : Δ ⊢[PRAAx] le (succ k) (two*k) := by
      change Δ ⊢[PRAAx] le one k at positive
      ipra_le sl positive
    have radius : Δ ⊢[PRAAx] le ((num 4*sh d)*(sh c*(succ k*succ k))) ((num 16*sh d)*(sh c*(k*k))) := by
      have sq := Common.mul_le_mul doubled doubled
      ipra_le 4*𝔞 (sh d)*𝔞 (sh c)*sl sq
    have hK := positive_product (Γ := Δ) (sh c) (k*k) hc (positive_product _ _ positive positive)
    have hK1 := positive_product (Γ := Δ) (sh c) (succ k*succ k) hc
      (positive_product _ _ (Common.one_le_succ _) (Common.one_le_succ _))
    exact bound_congr entry.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono _ _ _ _ _ hK hK1 radius body)
  have tail := scaled_tail_bound_on (offB f) N L (num 16*d) c (pairT N x) hN hc rows
  have split := qsum_split_of_eq f (Γ := Γ) (x := x) (.eqRefl (N+L))
  have suffixCanon := GaussianRationalFiniteSum.sum_canonical (Γ := Γ) (offB f) L (pairT N x)
  have read := (qsub_congr split (.eqRefl _)).eqTrans
    (qadd_sub_cancel (sum f N x) (sum (offB f) L (pairT N x)) suffixCanon)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) tail

#print axioms periodization_tail

end LeanProofs.IPRA.Analysis.GaussianFourierPeriodizationTail
