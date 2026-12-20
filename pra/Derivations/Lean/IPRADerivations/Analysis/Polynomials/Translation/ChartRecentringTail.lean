import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.Exponential.FiniteSeries.GaussianFiniteLaplaceMoments
import IPRADerivations.Analysis.Polynomials.Translation.ChartWeights
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics

/-!
# Tails of finite Laplace polynomials in the coordinate `z = (4+v)/8`

Let `c_e` be the moment of order `e` of a finite weighted quadrature and `F_M` its degree `d` polynomial.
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
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.ChartRecentringTail

open_ipra
open GaussianCoefficientNameBounds (unit subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (column subst_column)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right power subst_power)
open GaussianScalarExponentialProductTail (termsBounded sum_bound)
open GaussianFiniteLaplaceMoments (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export ChartWeights (binom_term chartNumerator subst_chartNumerator numerator_cap offset_range)

/-- `|c_j(M)| ≤ A / 2^(s j)` for every `j < J`. -/
def columnCaps (weight argument : PTm 2) (M J y A s : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    bounded (column (matrix weight argument) (var 0) (Syn.shift M) (Syn.shift y)) (Syn.shift A)
      (unit (Syn.shift s*var 0)))
ipra_subst columnCaps [Syn.shift_subst,Syn.subst_shift]

theorem caps_at (weight argument : PTm 2) (M J y A s j : PTm n)
    (h : Γ ⊢[PRAAx] columnCaps weight argument M J y A s) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] bounded (column (matrix weight argument) j M y) A (unit (s*j)) := by
  ipra_elim h at j with [hj] using [columnCaps]

/-- The payment shape `A·G·X ≤ A·(U·E)` from `G·F ≤ E` and `X ≤ F·U`. -/
private theorem pay (A G F E X U : PTm n) (key : Γ ⊢[PRAAx] le (G*F) E) (hx : Γ ⊢[PRAAx] le X (F*U)) :
    Γ ⊢[PRAAx] le (A*G*X) (A*(U*E)) := by ipra_le!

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
  ipra_eval [recentredBody, recentredData, subst_recentredTerm]

/-- One summand of `r_i`, for `i ≥ h`, is at most `(B+1)/2^(7h)`. -/
private theorem recentred_term (weight argument : PTm 2) (M d I y B h i l : PTm n)
    (low : Γ ⊢[PRAAx] columnCaps weight argument M (succ I) y (B+one) (num 5))
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (h5 : Γ ⊢[PRAAx] le (num 5*h) (succ I)) (hhi : Γ ⊢[PRAAx] le h i)
    (hl : Γ ⊢[PRAAx] lt l (monus (succ d) i)) :
    Γ ⊢[PRAAx] bounded (inst2 (recentredBody weight argument) l (recentredData i M y)) (B+one) (unit (num 7*h)) := by
  let G := chartNumerator (i+l) i
  have he : Γ ⊢[PRAAx] lt (i+l) (succ d) := offset_range hl
  have rp := radius_bounded G _ (by ipra_pos : Γ ⊢[PRAAx] le one (pw (num 8) (i+l)))
  have key := numerator_cap (i+l) i (le_add_right (Γ := Γ) i l)
  refine bound_congr (recentred_body_at weight argument i M y l).eqSymm (.eqRefl _) (.eqRefl _) ?_
  ipra_cases lt_or_le I (i+l) as [hlt,hle] with [h5,hhi,key,high,low,he,rp]
  · exact bounded_radius_mono _ _ _ _ _ (by ipra_pos) (by ipra_pos)
      (pay (B+one) G (pw (num 4) i) (pw (num 8) (i+l)) (unit (num 7*h)) (unit (one*(i+l))) key
        (by ipra_pow_le with [h5, hhi, hlt] using [unit]))
      (bounded_product _ _ _ _ _ _ (by ipra_pos) (by ipra_pos)
        (caps_at weight argument M (succ d) y (B+one) one (i+l) high he) rp)
  · exact bounded_radius_mono _ _ _ _ _ (by ipra_pos) (by ipra_pos)
      (pay (B+one) G (pw (num 4) i) (pw (num 8) (i+l)) (unit (num 7*h)) (unit (num 5*(i+l))) key
        (by ipra_pow_le with [hhi] using [unit]))
      (bounded_product _ _ _ _ _ _ (by ipra_pos) (by ipra_pos)
        (caps_at weight argument M (succ I) y (B+one) (num 5) (i+l) low (Common.lt_succ_of_le hle)) rp)

/-- `|r_i| ≤ (d+1)(B+1)/2^(7h)` for `i ≥ h`. -/
theorem recentred_bound (weight argument : PTm 2) (M d I y B h i : PTm n)
    (low : Γ ⊢[PRAAx] columnCaps weight argument M (succ I) y (B+one) (num 5))
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (h5 : Γ ⊢[PRAAx] le (num 5*h) (succ I)) (hhi : Γ ⊢[PRAAx] le h i) :
    Γ ⊢[PRAAx] bounded (recentred weight argument M d y i) (succ d*(B+one)) (unit (num 7*h)) := by
  have terms : Γ ⊢[PRAAx] termsBounded (recentredBody weight argument) (monus (succ d) i) (recentredData i M y)
      (B+one) (unit (num 7*h)) := by
    unfold termsBounded; ipra_enter [hl] with [low,high,h5,hhi] using [subst_columnCaps,subst_recentredData,
      subst_unit,PTm.subst_num]
    exact recentred_term weight argument _ _ _ _ _ _ _ (var 0) low high h5 hhi hl
  exact bounded_radius_mono _ _ _ _ _ (by ipra_pos) (by ipra_pos)
    (mul_le_mul_right _ (mul_le_mul_right _ (Common.monus_le_self _ _)))
    (sum_bound _ _ _ _ _ (by ipra_pos) terms)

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
  ipra_eval [tailBody, tailData, subst_tailTerm]

private theorem tail_term (weight argument : PTm 2) (M d I y B h v j : PTm n)
    (low : Γ ⊢[PRAAx] columnCaps weight argument M (succ I) y (B+one) (num 5))
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (h5 : Γ ⊢[PRAAx] le (num 5*h) (succ I)) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (inst2 (tailBody weight argument) j (tailData h v d M y)) (succ d*(B+one))
      (unit (num 7*h)) := by
  exact bound_congr (tail_body_at weight argument h v d M y j).eqSymm (Common.mul_one_right _) (.eqRefl _)
    (bounded_product_one_right (by ipra_pos)
      (recentred_bound weight argument M d I y B h (h+j) low high h5 (le_add_right h j))
      (MetricTactics.bounded_power_one_one hv))

/-- `|T_h(v)| ≤ (d+1)^2 (B+1)/2^(7h)` on `|v| ≤ 1`. -/
theorem tail_bound (weight argument : PTm 2) (M d I y B h v : PTm n)
    (low : Γ ⊢[PRAAx] columnCaps weight argument M (succ I) y (B+one) (num 5))
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (h5 : Γ ⊢[PRAAx] le (num 5*h) (succ I)) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (tailValue weight argument M d h y v) (succ d*(succ d*(B+one))) (unit (num 7*h)) := by
  have terms : Γ ⊢[PRAAx] termsBounded (tailBody weight argument) (monus (succ d) h) (tailData h v d M y)
      (succ d*(B+one)) (unit (num 7*h)) := by
    unfold termsBounded; ipra_enter [hj] with [low,high,h5,hv] using [subst_columnCaps,subst_tailData,
      subst_bounded,subst_unit,PTm.subst_num]
    exact tail_term weight argument _ _ _ _ _ _ _ (var 0) low high h5 hv
  exact bounded_radius_mono _ _ _ _ _ (by ipra_pos) (by ipra_pos)
    (mul_le_mul_right _ (mul_le_mul_right _ (Common.monus_le_self _ _)))
    (sum_bound _ _ _ _ _ (by ipra_pos) terms)

#print axioms recentred_bound
#print axioms tail_bound

end LeanProofs.IPRA.Analysis.ChartRecentringTail
