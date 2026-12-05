import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedSampledIntegerLogarithm
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Combinatorics.BinomialTwo

/-! The original harmonic observations of logarithm powers satisfy
an approximate product rule with an exact binomial fold on one denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterLogProductPowers

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BinomialTwo (bt bt_at binomial_two)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open Products (fact)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open ComplexPhase (logSample subst_logSample)
open GammaEulerConstantName (mesh subst_mesh)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_power)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (positive_product qadd qmul subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product)
open GaussianRationalPowerDifference (budget bounded_sum_one power_distance_bound)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open NonprincipalHarmonicLogDyadicBound (log_sample_bounded)
open RetainedHarmonicCommonScale (commonLogNumerator subst_commonLogNumerator log_at_common_scale
  radiusBody radius_body_at sum_at_common_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le')

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def foldData (l a b k : PTm n) : PTm n :=
  let Q := mesh l
  let J := a*b
  let F := fact (Q*J)
  pairT (pw F k) (pairT k (pairT (commonLogNumerator Q J a) (commonLogNumerator Q J b)))

ipra_subst foldData [subst_mesh,subst_commonLogNumerator,pw,fact]

/-- The ordinary binomial convolution of the two original log samples. -/
def fold (l a b k : PTm n) : PTm n := sum (radiusBody bt) (succ k) (foldData l a b k)

ipra_subst fold [subst_sum,subst_foldData]

private theorem log_ranges (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le a (a*b) ⋏ le b (a*b) :=
  .andI (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left a hb))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right b ha))

/-- Each row is precisely the binomial coefficient times the two sampled
log powers, with the remaining exponent evaluated in the object calculus. -/
theorem fold_row (l a b k j : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] inst2 (radiusBody bt) j (foldData l a b k) ≐
      natScale (gb k j) (qmul (power (logSample l a) j) (power (logSample l b) (monus k j))) := by
  let Q := mesh l
  let J := a*b
  let A := commonLogNumerator Q J a
  let B := commonLogNumerator Q J b
  let F := fact (Q*J)
  let e := monus k j
  let c := gb k j
  let Y := qmul (power (logSample l a) j) (power (logSample l b) e)
  have r := log_ranges a b ha hb
  have f : Γ ⊢[PRAAx] le one F := factorial_positive _
  have scaleA := (congrAp2 powerF (.eqRefl j) (log_at_common_scale l a J ha r.andE₁)).eqTrans
    (radius_power A F j f)
  have scaleB := (congrAp2 powerF (.eqRefl e) (log_at_common_scale l b J hb r.andE₂)).eqTrans
    (radius_power B F e f)
  have d : Γ ⊢[PRAAx] pw F j*pw F e ≐ pw F k :=
    (pw_add F j e).eqSymm.eqTrans (congrAp2 powF (eq_add_of_le hj).eqSymm (.eqRefl F))
  have prod : Γ ⊢[PRAAx] Y ≐ radiusPoint (pw A j*pw B e) (pw F k) :=
    (qmul_congr scaleA scaleB).eqTrans
      ((radius_multiply _ _ _ _ (pw_one_le f j) (pw_one_le f e)).eqTrans (radius_congr (.eqRefl _) d))
  have cn : Γ ⊢[PRAAx] naturalPoint c ≐ radiusPoint c one :=
    fraction_is_radius_point c one (le_refl one)
  have eq : Γ ⊢[PRAAx] natScale c Y ≐ radiusPoint (c*pw A j*pw B e) (pw F k) :=
    (natScale_as_product c Y).eqTrans ((qmul_congr cn prod).eqTrans
      ((radius_multiply _ _ _ _ (le_refl one) (pw_one_le f k)).eqTrans
        (radius_congr (by ipra_ring) (one_mul _))))
  exact (radius_body_at bt (pw F k) (pairT k (pairT A B)) j).eqTrans
    ((radius_congr (bt_at j k A B) (.eqRefl _)).eqTrans eq.eqSymm)

/-- The actual sampled power of `log(a*b)` is close to the literal
binomial convolution at any internal numerical order. -/
theorem log_power_product (l a b T k : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le (a*b) (pw two T)) :
    Γ ⊢[PRAAx] distanceBounded (power (logSample l (a*b)) k) (fold l a b k)
      (budget (T+T) two k) (unit l) := by
  let Q := mesh l
  let J := a*b
  let A := commonLogNumerator Q J a
  let B := commonLogNumerator Q J b
  let F := fact (Q*J)
  let Y := qadd (logSample l a) (logSample l b)
  have r := log_ranges a b ha hb
  have f : Γ ⊢[PRAAx] le one F := factorial_positive _
  have read : Γ ⊢[PRAAx] Y ≐ radiusPoint (A+B) F :=
    (qadd_congr (log_at_common_scale l a J ha r.andE₁)
      (log_at_common_scale l b J hb r.andE₂)).eqTrans (radius_add_same A B F f)
  have compare : Γ ⊢[PRAAx] fold l a b k ≐ power Y k :=
    (sum_at_common_scale bt (succ k) (pw F k) (pairT k (pairT A B)) (pw_one_le f k)).eqTrans
      ((radius_congr (binomial_two k A B) (.eqRefl _)).eqTrans
        ((radius_power (A+B) F k f).eqSymm.eqTrans (congrAp2 powerF (.eqRefl _) read.eqSymm)))
  have fine := log_sample_bounded l (a*b) T (positive_product _ _ ha hb) hab
  have both := bounded_sum_one (log_sample_bounded l a T ha (le_trans r.andE₁ hab))
    (log_sample_bounded l b T hb (le_trans r.andE₂ hab))
  have near := RetainedSampledIntegerLogarithm.log_product l a b ha hb
  exact distance_congr (.eqRefl _) compare.eqSymm (.eqRefl _) (.eqRefl _)
    (power_distance_bound _ Y (T+T) two (unit l) k (unit_positive _)
      (bounded_radius_mono_one (le_add_right _ _) fine) both near)

/-- The same binomial row applies to an actual divisor and its quotient
in the numerical Dirichlet convolution. -/
theorem log_power_at_divisor (l m d T k : PTm n)
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hm : Γ ⊢[PRAAx] le one m)
    (hr : Γ ⊢[PRAAx] rem m d ≐ zero) (hT : Γ ⊢[PRAAx] le m (unit T)) :
    Γ ⊢[PRAAx] distanceBounded (power (logSample l m) k) (fold l d (quo m d) k)
      (budget (T+T) two k) (unit l) := by
  let e := quo m d
  have hd₁ := Common.one_le_of_pos hd
  have he : Γ ⊢[PRAAx] le one e :=
    AnalyticNumberTheory.BlockCross.one_le_quo hd₁ (dvd_le' hd hr (Common.pos_of_one_le hm))
  have prod : Γ ⊢[PRAAx] d*e ≐ m := (eq_of_dvd' hd hr).eqSymm
  have log : Γ ⊢[PRAAx] logSample l (d*e) ≐ logSample l m := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [.eqRefl l,prod] using [subst_logSample]
  exact distance_congr (congrAp2 powerF (.eqRefl _) log) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (log_power_product l d e T k hd₁ he (le_congr prod.eqSymm (.eqRefl _) hT))

/-- Attach a fixed observed factor to each of the two sampled log powers. -/
def weightedRow (l a b k A B j : PTm n) : PTm n :=
  natScale (gb k j)
    (qmul (qmul (power (logSample l a) j) A) (qmul (power (logSample l b) (monus k j)) B))

ipra_subst weightedRow

def weightedData (l a b k A B : PTm n) : PTm n := pack ![l,a,b,k,A,B]

ipra_subst weightedData [subst_pack]

private def field (i : Fin 6) (x : PTm n) : PTm n := at1 (projections 6 i) x

private theorem subst_field {r : ℕ} (i : Fin 6) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field i x) = field i (Syn.subst σ x) := at1_subst _ _ _

def weightedBody : PTm 2 :=
  let x := var 1
  weightedRow (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (var 0)

theorem weighted_body_at (l a b k A B j : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedBody j (weightedData l a b k A B) ≐ weightedRow l a b k A B j := by
  let xs : Fin 6 → PTm n := ![l,a,b,k,A,B]
  let x := weightedData l a b k A B
  have read (i : Fin 6) : Γ ⊢[PRAAx] field i x ≐ xs i := projections_pack xs i
  change Γ ⊢[PRAAx] inst2 weightedBody j x ≐ weightedRow (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) j
  simp only [weightedBody,inst2,subst_weightedRow,subst_field,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (weightedRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [read 0,read 1,read 2,read 3,read 4,read 5,.eqRefl j] using [subst_weightedRow]

private theorem multiply_weighted_row (l a b k A B j : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] inst2 (multiplyBody (radiusBody bt)) j (pairT (qmul A B) (foldData l a b k)) ≐
      weightedRow l a b k A B j := by
  let P := power (logSample l a) j
  let Q := power (logSample l b) (monus k j)
  let c := gb k j
  let C := naturalPoint c
  have row := (multiply_body_at (radiusBody bt) (qmul A B) j (foldData l a b k)).eqTrans
    (qmul_congr (.eqRefl _) (fold_row l a b k j ha hb hj))
  have grouped : Γ ⊢[PRAAx] qmul (qmul P Q) (qmul A B) ≐ qmul (qmul P A) (qmul Q B) := by
    have rotate : Γ ⊢[PRAAx] qmul Q (qmul A B) ≐ qmul A (qmul Q B) :=
      (qmul_associative Q A B).eqSymm.eqTrans
        ((qmul_congr (qmul_commutative Q A) (.eqRefl B)).eqTrans (qmul_associative A Q B))
    exact (qmul_associative P Q (qmul A B)).eqTrans
      ((qmul_congr (.eqRefl P) rotate).eqTrans (qmul_associative P A (qmul Q B)).eqSymm)
  refine row.eqTrans ((qmul_congr (.eqRefl _) (natScale_as_product c (qmul P Q))).eqTrans ?_)
  refine (qmul_commutative (qmul A B) (qmul C (qmul P Q))).eqTrans ?_
  refine (qmul_associative C (qmul P Q) (qmul A B)).eqTrans ?_
  exact (qmul_congr (.eqRefl C) grouped).eqTrans (natScale_as_product c _).eqSymm

/-- At the original finite cutoff, multiplication of the binomial logarithm
fold by the observed product equals the sum of independently weighted factors. -/
theorem weighted_fold (l a b k A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] sum weightedBody (succ k) (weightedData l a b k A B) ≐
      qmul (fold l a b k) (qmul A B) := by
  have rows : Γ ⊢[PRAAx] termsEqual weightedBody (multiplyBody (radiusBody bt)) (succ k)
      (weightedData l a b k A B) (pairT (qmul A B) (foldData l a b k)) := by
    refine .allI (.impI ?_)
    simp only [Syn.shift,subst_weightedData,subst_pairT,subst_qmul,subst_foldData,PTm.subst_succ]
    let sh (w : PTm n) := Syn.shift w
    let j : PTm (n+1) := var 0
    let Δ := lt j (succ (sh k)) :: Γ.map Fm.shift
    exact (weighted_body_at (Γ := Δ) (sh l) (sh a) (sh b) (sh k) (sh A) (sh B) j).eqTrans
      (multiply_weighted_row (sh l) (sh a) (sh b) (sh k) (sh A) (sh B) j
        (Order.shift_one_le ha).wk (Order.shift_one_le hb).wk (Order.le_of_lt_succ Prf.hyp0)).eqSymm
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ rows).eqTrans
    ((sum_multiply _ _ _ _).eqTrans (qmul_commutative (qmul A B) (fold l a b k)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterLogProductPowers
