import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddPeriodization
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationTail
import IPRADerivations.Analysis.Euler.CompactExhaustion.ParameterBounds.GaussianEulerExponentCompactBounds

/-! A uniform, summable tail bound for the original odd periodization.
Use the second exponential monomial before multiplying by the coordinate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierOddPeriodizationTail

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_power radius_congr)
open GaussianEulerDecayFactorBounds (original_decay_matches_reciprocal)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianEulerIntegrandName (decayPoint)
open GaussianEulerWeightedHalfDecay (radius_reciprocal)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierOddPeriodization (firstWeight paired paired_at pairedBody rowData subst_rowData period)
open GaussianNameEquivalence (cross_symm cross_diagonal_at)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianPositiveRationalExponentialDecay (expF expData inverseData exact_reciprocal_weighted_decay)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open MetricTactics (bounded_sum_same bounded_difference_same)
open Products (fact)
open QSumTactics (qsum_split_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def clockCost (c K : PTm n) : PTm n := two*((c*(K*K))*(c*(K*K)))
ipra_subst clockCost [two]

private theorem inverse_square_decay (p a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] bounded (ap2 (GaussianNameReciprocal.nameF expF) p (inverseData a b two))
      (two*(b*b)) (a*a) := by
  let y := ap2 (GaussianNameReciprocal.nameF expF) p (inverseData a b two)
  let w := radiusPoint (a*a) (b*b)
  let v := radiusPoint (b*b) (a*a)
  have hA := positive_product (Γ := Γ) a a ha ha
  have hB := positive_product (Γ := Γ) b b hb hb
  have fact1 : Γ ⊢[PRAAx] fact one ≐ one :=
    (fact_succ zero zero).eqTrans ((congrMul (fact_zero zero) (.eqRefl _)).eqTrans (one_mul one))
  have fact2 : Γ ⊢[PRAAx] fact two ≐ two :=
    (fact_succ one zero).eqTrans ((congrMul fact1 (.eqRefl _)).eqTrans (one_mul two))
  have square := (radius_power a b two hb).eqTrans (radius_congr (Common.pw_two a) (Common.pw_two b))
  have product : Γ ⊢[PRAAx] bounded (qmul w y) two one :=
    bound_congr (qmul_congr square (.eqRefl _)) fact2 (.eqRefl _)
      (exact_reciprocal_weighted_decay a b two p ha hb)
  have raw := bounded_product v (qmul w y) (b*b) (a*a) two one hA (le_refl one)
    (radius_bounded _ _ hA) product
  have yCan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical y :=
    GaussianNameReciprocal.name_canonical expF zero (expData a b two) p
  have cancel : Γ ⊢[PRAAx] qmul v (qmul w y) ≐ y :=
    (qmul_associative v w y).eqSymm.eqTrans
      ((qmul_congr (radius_reciprocal _ _ hA hB) (.eqRefl y)).eqTrans (one_mul_canonical y yCan))
  exact bound_congr cancel (mul_comm _ _) (Common.mul_one_right _) raw

theorem weight_decay (p a P c d k K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) (space : Γ ⊢[PRAAx] le (k*P) a)
    (range : Γ ⊢[PRAAx] le k K)
    (hour : Γ ⊢[PRAAx] le (clockCost c K) (unit p)) :
    Γ ⊢[PRAAx] bounded (weight p a P c d) (num 3*(d*d)) ((c*(k*k))*(c*(k*k))) := by
  let A := c*(a*a)
  let B := d*(P*P)
  let E := c*(k*k)
  let U := unit p
  let x := weight p a P c d
  let y := ap2 (GaussianNameReciprocal.nameF expF) p (inverseData A B two)
  have ha := le_trans (positive_product (Γ := Γ) k P hk hP) space
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [hc, ha] using [A]
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos with [hd, hP] using [B]
  have hEE : Γ ⊢[PRAAx] le one (E*E) := by ipra_pos with [hc, hk] using [E]
  have hU := unit_positive (Γ := Γ) p
  have expCap : Γ ⊢[PRAAx] le (B*E) (d*A) := by
    unfold A B E
    ipra_le 𝔞 c*𝔞 d*sl (Common.mul_le_mul space space)
  have expSquared : Γ ⊢[PRAAx] le (two*(B*B)*(E*E)) (two*(d*d)*(A*A)) := by
    ipra_le 2*sl (Common.mul_le_mul expCap expCap)
  have scale := mul_le_mul_left c (Common.mul_le_mul range range)
  have doubled : Γ ⊢[PRAAx] le (two*(E*E)) U := le_trans
    (mul_le_mul_left two (Common.mul_le_mul scale scale)) hour
  have upper := bounded_radius_mono _ _ _ _ _ (positive_product _ _ hA hA) hEE expSquared
    (inverse_square_decay p A B hA hB)
  have near := cross_diagonal_at p (cross_symm _ _ _ _ (original_decay_matches_reciprocal A B two hB))
  have oneRow : Γ ⊢[PRAAx] bounded (GaussianRationalMetric.qsub x y) (d*d) (E*E) :=
    bounded_radius_mono _ _ _ _ _ hU hEE
      (le_trans doubled (le_congr (one_mul U) (.eqRefl _) (mul_le_mul_right U (positive_product _ _ hd hd)))) near
  have recovered := GaussianRationalLinearProduct.add_sub_right (Γ := Γ) y x
    (GaussianRadiusExponentialName.sample_canonical _ _ _ (decayPoint A B))
  exact bound_congr recovered (by ipra_ring) (.eqRefl _) (bounded_sum_same hEE upper oneRow)

theorem node_decay (p a P c d k K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) (space : Γ ⊢[PRAAx] le (k*P) a)
    (cap : Γ ⊢[PRAAx] le a (succ k*P)) (range : Γ ⊢[PRAAx] le k K)
    (hour : Γ ⊢[PRAAx] le (clockCost c K) (unit p)) :
    Γ ⊢[PRAAx] bounded (firstWeight p a P c d) (num 6*(d*d)) ((c*c)*(k*k)) := by
  let E := c*(k*k)
  let x := weight p a P c d
  have hEE : Γ ⊢[PRAAx] le one (E*E) := by ipra_pos with [hc, hk] using [E]
  have small := weight_decay p a P c d k K hP hc hd hk space range hour
  have coordinate := fraction_bound a P (two*k) hP (le_trans cap (mul_le_mul_right P (by ipra_le sl hk)))
  have raw := bounded_product (fraction a P) x _ _ _ _ (le_refl one) hEE coordinate small
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl _) hEE)
    (by ipra_pos with [hk, hc]) ?_ raw
  unfold E
  ipra_le 6*(𝔞 d)^2*(𝔞 c)^2*(𝔞 k)^3*sl hk

private theorem paired_decay (p c d P r k K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) (hr : Γ ⊢[PRAAx] le r P) (range : Γ ⊢[PRAAx] le k K)
    (hour : Γ ⊢[PRAAx] le (clockCost c K) (unit p)) :
    Γ ⊢[PRAAx] bounded (paired p c d P k r) (num 12*(d*d)) ((c*c)*(k*k)) := by
  have left : Γ ⊢[PRAAx] le (k*P) (k*P+r) := le_add_right _ _
  have right : Γ ⊢[PRAAx] le (k*P) (monus (succ k*P) r) := by
    have rWithin : Γ ⊢[PRAAx] le r (succ k*P) :=
      le_trans hr (le_congr (one_mul P) (.eqRefl _) (mul_le_mul_right P (Common.one_le_succ k)))
    have cut := eq_add_of_le rWithin
    have shorter := eq_add_of_le hr
    have read : Γ ⊢[PRAAx] monus (succ k*P) r ≐ k*P+monus P r := by
      ipra_lc natEq shorter-natEq cut
    exact le_congr (.eqRefl _) read.eqSymm (le_add_right _ _)
  have leftCap : Γ ⊢[PRAAx] le (k*P+r) (succ k*P) := by ipra_le sl hr
  have rightCap := Common.monus_le_self (Γ := Γ) (succ k*P) r
  have g := node_decay p (k*P+r) P c d k K hP hc hd hk left leftCap range hour
  have h := node_decay p (monus (succ k*P) r) P c d k K hP hc hd hk right rightCap range hour
  have denom : Γ ⊢[PRAAx] le one ((c*c)*(k*k)) := by ipra_pos with [hc, hk]
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (bounded_difference_same denom g h)

/-- On every residue, a fixed head of length `N` approximates the two
signed finite rows uniformly in the appended length `L`. -/
theorem periodization_tail (p c d P r N L : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le r P)
    (hour : Γ ⊢[PRAAx] le (clockCost c (N+L)) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P (N+L) r) (period p c d P N r) (num 48*(d*d)) ((c*c)*N) := by
  let x := rowData p c d P r
  let f := pairedBody
  have rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB f) N L (num 48*(d*d)) (c*c) (pairT N x) := by
    unfold scaledRowsBoundedOn
    ipra_enter [hi] with [hP, hc, hd, hN, hr, hour] using [x, Syn.shift, subst_rowData, subst_pairT, subst_clockCost, unit, PTm.subst_mul, PTm.subst_add]
    ipra_scope i sh Δ
    let k := sh N+i
    let x' := rowData (sh p) (sh c) (sh d) (sh P) (sh r)
    have entry := (inst2_offB_pair (Γ := Δ) f i (sh N) x').eqTrans
      (paired_at (sh p) (sh c) (sh d) (sh P) k (sh r))
    have positive : Δ ⊢[PRAAx] le one k := le_trans hN (le_add_right (sh N) i)
    have body := paired_decay (sh p) (sh c) (sh d) (sh P) (sh r) k (sh N+sh L)
      hP hc hd positive hr (add_le_add_left (sh N) (le_of_lt hi)) hour
    have doubled : Δ ⊢[PRAAx] le (succ k) (two*k) := by
      change Δ ⊢[PRAAx] le one k at positive
      ipra_le sl positive
    let C := sh c*sh c
    let D := sh d*sh d
    have radius : Δ ⊢[PRAAx] le ((num 12*D)*(C*(succ k*succ k))) ((num 48*D)*(C*(k*k))) := by
      ipra_le 12*𝔞 D*𝔞 C*sl (Common.mul_le_mul doubled doubled)
    have hK : Δ ⊢[PRAAx] le one (C*(k*k)) := positive_product _ _ (positive_product _ _ hc hc) (positive_product _ _ positive positive)
    have hK1 : Δ ⊢[PRAAx] le one (C*(succ k*succ k)) := by ipra_pos with [hc] using [C]
    exact bound_congr entry.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono _ _ _ _ _ hK hK1 radius body)
  have tail := scaled_tail_bound_on (offB f) N L (num 48*(d*d)) (c*c) (pairT N x) hN (positive_product _ _ hc hc) rows
  have split := qsum_split_of_eq f (Γ := Γ) (x := x) (.eqRefl (N+L))
  have suffixCanon := GaussianRationalFiniteSum.sum_canonical (Γ := Γ) (offB f) L (pairT N x)
  have read := (qsub_congr split (.eqRefl _)).eqTrans
    (qadd_sub_cancel (sum f N x) (sum (offB f) L (pairT N x)) suffixCanon)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) tail

#print axioms weight_decay
#print axioms node_decay
#print axioms periodization_tail

end LeanProofs.IPRA.Analysis.GaussianFourierOddPeriodizationTail
