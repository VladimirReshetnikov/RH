import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapCoefficients
import IPRADerivations.Combinatorics.BinomialTwo
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail

/-!
# The truncated part of the recentred short window

Notation as in `FinitePolePilotDisk` and `WideCapCoefficients`: `c_e(M)` is the `e`-th Taylor
coefficient of the positive quadrature over its first `M` nodes at the stage datum `y`, `F_M` its
Taylor polynomial of degree `d`, and `v` the chart coordinate about the next centre, `z = (4+v)/8`.
Expanding `F_M((4+v)/8) = ∑_e c_e (1/2 + v/8)^e` in powers of `v` gives the recentred coefficients

  `r_i = ∑_{i ≤ e ≤ d} c_e · C(e,i) 4^(e-i) / 8^e`                         (`recentred`),

and the part of the recentred polynomial of degrees `h ≤ i ≤ d` is

  `T_h(v) = ∑_{h ≤ i ≤ d} r_i v^i`                                         (`tailValue`).

With `h = d'+1` this is the part of `F_M((4+v)/8)` that the next chart, of degree `d'`, does not
carry. Proved here, as object derivations for free terms:

* `recentred_bound`: if `c_e ≤ (B+1)/2^(5e)` for `e ≤ I` and `c_e ≤ (B+1)/2^e` for `e ≤ d`, and
  `5h ≤ I+1`, then `|r_i| ≤ (d+1)(B+1)/2^(7h)` for every `i ≥ h`. Each summand is at most
  `(B+1)/2^(7h)`: by the binomial theorem `C(e,i) 4^(e-i) 4^i ≤ 8^e`, so the summand is at most
  `(B+1)/(2^(5e) 4^i)` for `e ≤ I` and `(B+1)/(2^e 4^i)` for `e > I`, and `7h ≤ 2i + 5e`,
  respectively `7h ≤ 2i + e` because `e ≥ I+1 ≥ 5h`.
* `tail_bound`: `|T_h(v)| ≤ (d+1)^2 (B+1)/2^(7h)` for `|v| ≤ 1`, under the same caps.
* `truncation_bound`: the caps follow from the germ cap `|C| ≤ B` on the disk `|z| ≤ 32` and the
  coefficient table of a longer window `N ≥ M` at precision `p` (`WideCapCoefficients.low_caps`,
  `high_caps`) when `I ≤ d`, `8I ≤ p`, `4d ≤ p`; with the guard `(d+1)^2 (B+1) 2^s ≤ 2^(7h)` the
  tail is at most `2^-s` on the unit disk of `v`.

This is the truncation estimate of design (b) (germ cap on a disk of radius thirty-two, see
`WideCapCoefficients`): on the pilot's disk of radius four the summands only decay like `28^-i`,
while the next degree is about `k/5` for the demand `k`; with radius thirty-two the decay `2^(-7h)`
beats the demand `k ≈ 5h` with a margin `2h` that pays for `log((d+1)^2 (B+1))`.

Not proved here: nothing beyond the displayed hypotheses (the caps, or the germ inputs, positivity
and the coefficient table from which they follow; the order relations between `h`, `I`, `d`, `p`;
the guard; `|v| ≤ 1`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideCapTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open LeanProofs.IPRA.Combinatorics.BinomialTwo (bt bt_at binomial_two)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (column subst_column)
open GaussianRationalHorner (qmul subst_qmul positive_product)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right power subst_power bounded_power)
open GaussianScalarExponentialProductTail (termsBounded subst_termsBounded sum_bound)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (coefficientRows)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open WideCapCoefficients (columnCaps subst_columnCaps caps_at low_caps high_caps disk_circle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Natural-number facts -/

/-- One term of the binomial theorem: `C(M,k) X^k Y^(M-k) ≤ (X+Y)^M` for `k ≤ M`. -/
theorem binom_term {k M : PTm n} (X Y : PTm n) (hk : Γ ⊢[PRAAx] le k M) :
    Γ ⊢[PRAAx] le (gb M k*pw X k*pw Y (monus M k)) (pw (X+Y) M) :=
  le_congr (bt_at k M X Y) (binomial_two M X Y)
    (term_le_sum bt (x := pairT M (pairT X Y)) (Common.lt_succ_of_le hk))

/-- The numerator `C(e,i) 4^(e-i)` of the chart weight of `c_e` in `r_i`. -/
def chartNumerator (e i : PTm n) : PTm n := gb e i*pw (num 4) (monus e i)
ipra_subst chartNumerator

private theorem four_power (i : PTm n) : Γ ⊢[PRAAx] pw (num 4) i ≐ unit (two*i) := by
  have four : Γ ⊢[PRAAx] pw two two ≐ num 4 := (Common.pw_two two).eqTrans (by ipra_ring)
  exact (congrAp2 powF (.eqRefl i) four.eqSymm).eqTrans (pw_pow two two i)

/-- `C(e,i) 4^(e-i) · 4^i ≤ 8^e` for `i ≤ e`. -/
theorem numerator_cap (e i : PTm n) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] le (chartNumerator e i*pw (num 4) i) (pw (num 8) e) :=
  le_congr (by unfold chartNumerator; ipra_ring) (congrAp2 powF (.eqRefl e) (by ipra_ring))
    (binom_term (num 4) (num 4) hi)

/-- `l < S ∸ i` gives `i + l < S`. -/
theorem offset_range {l S i : PTm n} (hl : Γ ⊢[PRAAx] lt l (monus S i)) : Γ ⊢[PRAAx] lt (i+l) S := by
  refine .orE (le_total i S) ?_ ?_
  · have split : (le i S :: Γ) ⊢[PRAAx] S ≐ i+monus S i := eq_add_of_le Prf.hyp0
    have step : (le i S :: Γ) ⊢[PRAAx] le (i+succ l) (i+monus S i) :=
      Common.add_le_add (le_refl i) hl.wk
    exact le_congr (by ipra_ring) split.eqSymm step
  · have split : (le S i :: Γ) ⊢[PRAAx] i ≐ S+monus i S := eq_add_of_le Prf.hyp0
    have zero' : (le S i :: Γ) ⊢[PRAAx] monus S i ≐ zero :=
      (congrMonus (.eqRefl S) split).eqTrans (monus_add S _)
    have bad : (le S i :: Γ) ⊢[PRAAx] le (succ l) zero := le_congr (.eqRefl _) zero' hl.wk
    have e := eq_add_of_le bad
    exact succ_ne_zero' _ (show (le S i :: Γ) ⊢[PRAAx] succ (l+monus zero (succ l)) ≐ zero from
      (by ipra_ring : (le S i :: Γ) ⊢[PRAAx] succ (l+monus zero (succ l)) ≐ succ l+monus zero (succ l)).eqTrans e.eqSymm)

/-- The payment shape `A·G·X ≤ A·(U·E)` from `G·F ≤ E` and `X ≤ F·U`. -/
private theorem pay (A G F E X U : PTm n) (key : Γ ⊢[PRAAx] le (G*F) E) (hx : Γ ⊢[PRAAx] le X (F*U)) :
    Γ ⊢[PRAAx] le (A*G*X) (A*(U*E)) :=
  le_trans (mul_le_mul_left (A*G) hx)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (A*U) key))

/-- `2^a ≤ 4^i · 2^b` from `a ≤ 2i + b`. -/
private theorem exponent_pay (a i b : PTm n) (h : Γ ⊢[PRAAx] le a (two*i+b)) :
    Γ ⊢[PRAAx] le (unit a) (pw (num 4) i*unit b) :=
  le_congr (.eqRefl _) ((pw_add two (two*i) b).eqTrans (congrMul (four_power i).eqSymm (.eqRefl _)))
    (pw_le_pw_exp Common.one_le_two h)

/-! ### The recentred coefficients -/

/-- The summand `c_(i+l) · C(i+l,i) 4^l / 8^(i+l)` of `r_i`. -/
def recentredTerm (weight argument : PTm 2) (M y i l : PTm n) : PTm n :=
  qmul (column (matrix weight argument) (i+l) M y) (radiusPoint (chartNumerator (i+l) i) (pw (num 8) (i+l)))
ipra_subst recentredTerm [subst_qmul,subst_column,subst_radiusPoint,subst_chartNumerator]

def recentredData (i M y : PTm n) : PTm n := pairT i (pairT M y)
ipra_subst recentredData

def recentredBody (weight argument : PTm 2) : PTm 2 :=
  recentredTerm weight argument (fstT (sndT (var 1))) (sndT (sndT (var 1))) (fstT (var 1)) (var 0)

/-- The recentred coefficient `r_i = ∑_{l ≤ d-i} c_(i+l) C(i+l,i) 4^l / 8^(i+l)`. -/
def recentred (weight argument : PTm 2) (M d y i : PTm n) : PTm n :=
  sum (recentredBody weight argument) (monus (succ d) i) (recentredData i M y)
ipra_subst recentred [subst_sum,subst_recentredData]

theorem recentred_body_at (weight argument : PTm 2) (i M y l : PTm n) :
    Γ ⊢[PRAAx] inst2 (recentredBody weight argument) l (recentredData i M y) ≐
      recentredTerm weight argument M y i l := by
  have tail := snd_pair (Γ := Γ) i (pairT M y)
  simp only [inst2,recentredBody,recentredData,subst_recentredTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (recentredTerm weight argument (var 1) (var 2) (var 0) (var 3) : PTm 4) with
    [fst_pair i (pairT M y), (congrFst tail).eqTrans (fst_pair M y), (congrSnd tail).eqTrans (snd_pair M y),
      .eqRefl l]

/-- One summand of `r_i`, for `i ≥ h`, is at most `(B+1)/2^(7h)`. -/
private theorem recentred_term (weight argument : PTm 2) (M d I y B h i l : PTm n)
    (low : Γ ⊢[PRAAx] columnCaps weight argument M (succ I) y (B+one) (num 5))
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (h5 : Γ ⊢[PRAAx] le (num 5*h) (succ I)) (hhi : Γ ⊢[PRAAx] le h i)
    (hl : Γ ⊢[PRAAx] lt l (monus (succ d) i)) :
    Γ ⊢[PRAAx] bounded (inst2 (recentredBody weight argument) l (recentredData i M y)) (B+one) (unit (num 7*h)) := by
  let e := i+l
  let G := chartNumerator e i
  have he : Γ ⊢[PRAAx] lt e (succ d) := offset_range hl
  have h8 : Γ ⊢[PRAAx] le one (pw (num 8) e) :=
    GaussianPolynomialPerturbation.power_positive (num 8) e (le_of_eq_add (d := num 7) (by ipra_ring))
  have rp : Γ ⊢[PRAAx] bounded (radiusPoint G (pw (num 8) e)) G (pw (num 8) e) := radius_bounded G _ h8
  have key : Γ ⊢[PRAAx] le (G*pw (num 4) i) (pw (num 8) e) := numerator_cap e i (le_add_right i l)
  refine bound_congr (recentred_body_at weight argument i M y l).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine .orE (lt_or_le I e) ?_ ?_
  · -- `e > I`: the cap `(B+1)/2^e`
    let Δ := lt I e :: Γ
    have ce : Δ ⊢[PRAAx] bounded (column (matrix weight argument) e M y) (B+one) (unit (one*e)) :=
      caps_at weight argument M (succ d) y (B+one) one e high.wk he.wk
    have prod := bounded_product _ _ _ _ _ _ (unit_positive _) h8.wk ce rp.wk
    have linear : Δ ⊢[PRAAx] le (num 7*h) (two*i+one*e) := by
      have a : Δ ⊢[PRAAx] le (two*h) (two*i) := mul_le_mul_left two hhi.wk
      have b : Δ ⊢[PRAAx] le (num 5*h) (one*e) :=
        le_trans h5.wk (le_congr (.eqRefl _) (one_mul e).eqSymm (Prf.hyp0 : Δ ⊢[PRAAx] lt I e))
      exact le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add a b)
    exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ (unit_positive _) h8.wk) (unit_positive _)
      (pay (B+one) G (pw (num 4) i) (pw (num 8) e) (unit (num 7*h)) (unit (one*e)) key.wk
        (exponent_pay _ _ _ linear)) prod
  · -- `e ≤ I`: the cap `(B+1)/2^(5e)`
    let Δ := le e I :: Γ
    have ce : Δ ⊢[PRAAx] bounded (column (matrix weight argument) e M y) (B+one) (unit (num 5*e)) :=
      caps_at weight argument M (succ I) y (B+one) (num 5) e low.wk (Common.lt_succ_of_le Prf.hyp0)
    have prod := bounded_product _ _ _ _ _ _ (unit_positive _) h8.wk ce rp.wk
    have linear : Δ ⊢[PRAAx] le (num 7*h) (two*i+num 5*e) := by
      have a : Δ ⊢[PRAAx] le (two*h) (two*i) := mul_le_mul_left two hhi.wk
      have b : Δ ⊢[PRAAx] le (num 5*h) (num 5*e) := mul_le_mul_left (num 5) (le_trans hhi.wk (le_add_right i l))
      exact le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add a b)
    exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ (unit_positive _) h8.wk) (unit_positive _)
      (pay (B+one) G (pw (num 4) i) (pw (num 8) e) (unit (num 7*h)) (unit (num 5*e)) key.wk
        (exponent_pay _ _ _ linear)) prod

/-- `|r_i| ≤ (d+1)(B+1)/2^(7h)` for `i ≥ h`. -/
theorem recentred_bound (weight argument : PTm 2) (M d I y B h i : PTm n)
    (low : Γ ⊢[PRAAx] columnCaps weight argument M (succ I) y (B+one) (num 5))
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (h5 : Γ ⊢[PRAAx] le (num 5*h) (succ I)) (hhi : Γ ⊢[PRAAx] le h i) :
    Γ ⊢[PRAAx] bounded (recentred weight argument M d y i) (succ d*(B+one)) (unit (num 7*h)) := by
  have terms : Γ ⊢[PRAAx] termsBounded (recentredBody weight argument) (monus (succ d) i) (recentredData i M y)
      (B+one) (unit (num 7*h)) := by
    unfold termsBounded
    ipra_enter [hl] with [low,high,h5,hhi] using [subst_columnCaps,subst_recentredData,subst_unit,PTm.subst_num]
    exact recentred_term weight argument _ _ _ _ _ _ _ (var 0) low high h5 hhi hl
  have s := sum_bound _ _ _ _ _ (unit_positive _) terms
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive _)
    (mul_le_mul_right _ (mul_le_mul_right _ (Common.monus_le_self _ _))) s

/-! ### The tail of the recentred polynomial -/

def tailData (h v d M y : PTm n) : PTm n := pairT h (pairT v (pairT d (pairT M y)))
ipra_subst tailData

def tailTerm (weight argument : PTm 2) (M d y v i : PTm n) : PTm n :=
  qmul (recentred weight argument M d y i) (power v i)
ipra_subst tailTerm [subst_qmul,subst_recentred,subst_power]

def tailBody (weight argument : PTm 2) : PTm 2 :=
  tailTerm weight argument (fstT (sndT (sndT (sndT (var 1))))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (sndT (var 1))))) (fstT (sndT (var 1))) (fstT (var 1)+var 0)

/-- `T_h(v) = ∑_{j ≤ d-h} r_(h+j) v^(h+j)`. -/
def tailValue (weight argument : PTm 2) (M d h y v : PTm n) : PTm n :=
  sum (tailBody weight argument) (monus (succ d) h) (tailData h v d M y)
ipra_subst tailValue [subst_sum,subst_tailData]

theorem tail_body_at (weight argument : PTm 2) (h v d M y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (tailBody weight argument) j (tailData h v d M y) ≐ tailTerm weight argument M d y v (h+j) := by
  have t1 := snd_pair (Γ := Γ) h (pairT v (pairT d (pairT M y)))
  have t2 := (congrSnd t1).eqTrans (snd_pair (Γ := Γ) v (pairT d (pairT M y)))
  have t3 := (congrSnd t2).eqTrans (snd_pair (Γ := Γ) d (pairT M y))
  simp only [inst2,tailBody,tailData,subst_tailTerm,PTm.subst_add,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (tailTerm weight argument (var 3) (var 2) (var 4) (var 1) (var 0+var 5) : PTm 6) with
    [fst_pair h (pairT v (pairT d (pairT M y))), (congrFst t1).eqTrans (fst_pair v (pairT d (pairT M y))),
      (congrFst t2).eqTrans (fst_pair d (pairT M y)), (congrFst t3).eqTrans (fst_pair M y),
      (congrSnd t3).eqTrans (snd_pair M y), .eqRefl j]

private theorem tail_term (weight argument : PTm 2) (M d I y B h v j : PTm n)
    (low : Γ ⊢[PRAAx] columnCaps weight argument M (succ I) y (B+one) (num 5))
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (h5 : Γ ⊢[PRAAx] le (num 5*h) (succ I)) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (inst2 (tailBody weight argument) j (tailData h v d M y)) (succ d*(B+one))
      (unit (num 7*h)) := by
  have r := recentred_bound weight argument M d I y B h (h+j) low high h5 (le_add_right h j)
  have pv : Γ ⊢[PRAAx] bounded (power v (h+j)) one one :=
    bound_congr (.eqRefl _) (Order.pw_one_base _) (Order.pw_one_base _) (bounded_power v one one (h+j) (le_refl one) hv)
  exact bound_congr (tail_body_at weight argument h v d M y j).eqSymm (Common.mul_one_right _) (.eqRefl _)
    (bounded_product_one_right (unit_positive _) r pv)

/-- `|T_h(v)| ≤ (d+1)^2 (B+1)/2^(7h)` on `|v| ≤ 1`. -/
theorem tail_bound (weight argument : PTm 2) (M d I y B h v : PTm n)
    (low : Γ ⊢[PRAAx] columnCaps weight argument M (succ I) y (B+one) (num 5))
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (h5 : Γ ⊢[PRAAx] le (num 5*h) (succ I)) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (tailValue weight argument M d h y v) (succ d*(succ d*(B+one))) (unit (num 7*h)) := by
  have terms : Γ ⊢[PRAAx] termsBounded (tailBody weight argument) (monus (succ d) h) (tailData h v d M y)
      (succ d*(B+one)) (unit (num 7*h)) := by
    unfold termsBounded
    ipra_enter [hj] with [low,high,h5,hv] using [subst_columnCaps,subst_tailData,subst_bounded,subst_unit,
      PTm.subst_num]
    exact tail_term weight argument _ _ _ _ _ _ _ (var 0) low high h5 hv
  have s := sum_bound _ _ _ _ _ (unit_positive _) terms
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive _)
    (mul_le_mul_right _ (mul_le_mul_right _ (Common.monus_le_self _ _))) s

/-! ### From the wide germ cap -/

/-- Part 1 of the overlap: the tail `T_h` of the recentred short window is at most `2^-s` on the
unit disk of the chart coordinate, from the germ cap on `|z| ≤ 32`, the coefficient table of the
longer window `N` at precision `p`, the order relations `I ≤ d`, `8I ≤ p`, `4d ≤ p`, `5h ≤ I+1`
and the guard `(d+1)^2 (B+1) 2^s ≤ 2^(7h)`. -/
theorem truncation_bound (weight argument : PTm 2) (M N d I h y C B p s v : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (wide : Γ ⊢[PRAAx] diskCap C (num 32) one B one)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p)
    (hI : Γ ⊢[PRAAx] le I d) (h8 : Γ ⊢[PRAAx] le (num 8*I) p) (h4 : Γ ⊢[PRAAx] le (num 4*d) p)
    (h5 : Γ ⊢[PRAAx] le (num 5*h) (succ I))
    (guard : Γ ⊢[PRAAx] le (succ d*(succ d*(B+one))*unit s) (unit (num 7*h)))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (tailValue weight argument M d h y v) one (unit s) := by
  have circle := disk_circle C (num 32) B wide
  have low := low_caps weight argument M N d I y C B p hMN hw ha hC hcan circle obs hI h8
  have high := high_caps weight argument M N d y C B p hMN hw ha hC hcan circle obs h4
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive _)
    (le_congr (.eqRefl _) (one_mul _).eqSymm guard) (tail_bound weight argument M d I y B h v low high h5 hv)

#print axioms recentred_bound
#print axioms tail_bound
#print axioms truncation_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideCapTruncation
