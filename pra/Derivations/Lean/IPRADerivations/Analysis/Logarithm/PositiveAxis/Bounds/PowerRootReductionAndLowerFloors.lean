import IPRADerivations.Foundations.PowerRemainderAndFloorBudgets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.CrossGramStackingAndSamples
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.Polynomials.Products.Powers.GaussianRationalPolynomialPowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingNormResidual
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingProductCaps
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingSlackStage
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeSeparationReciprocal
import IPRADerivations.Core.InductTactics

/-! # Power-root remainder reduction, quantitative lower floors, and nonvanishing norms

Zero-`GRH` extraction and generalization to arbitrary arity `n` of:
- `TerminalCrossPower`, `TerminalCrossPowerCell`,
- `TerminalCrossStrictCell`, `TerminalCrossStrictCost`,
- `TerminalCrossProduct.multiply`, `TerminalCrossLower`, `TerminalCrossSamples`,
- `TerminalCrossEmbeddings.{query, paid, roots}`.

Structured into two namespaces matching Waves 25–29:
1. `LeanProofs.IPRA.Analysis.PowerRootReductionAndLowerFloors`
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.Analysis.PowerRootReductionAndLowerFloors

open_ipra
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at subst_finiteMaximum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.PowerRemainderAndFloorBudgets
  (double_floor_lt_den floor_mul_two_le floor_product_den_pos query_margin_split
   strict_cost_room_mono strict_remainder_paid)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ComplexLogarithmRemainder
  (normSq normSq_mul normSq_one power power_zero power_succ subst_power subst_normSq)
open GaussianCharacteristicRootSlackProduct (productSlack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianExactMonicSampleBounds (samples samples_length radius_positive)
open GaussianExactMonicSampleSeparation (bezoutIdentity sourceRadius exact_sample_separation)
open GaussianFieldTactics (power_represents)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalFiniteLowerProduct (factorsLower uniform_product_lower)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalHorner (evaluate qzero positive_product)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerOrder (lower_mono lower_upper_order)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded bounded_iff distanceBounded)
open GaussianRationalMonicReduction
  (reducedQuotient reducedRemainder reduction_evaluation subst_reducedQuotient subst_reducedRemainder)
open GaussianRationalPolynomialPowers (power_length power_evaluation)
open GaussianRationalReciprocal (bounded_product bounded_sum bound_congr qone_bounded)
open GaussianRationalSlackRemoval (precision)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalVariableHornerBudget
  (size denominator size_prefix denominator_positive subst_size subst_denominator)
open GaussianReconstructionRoots (distance_zero_iff)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarListedDiagonal (listBody)
open GaussianVandermondeSeparationReciprocal (reciprocal_of_separated_roots)
open RationalDeterminantPrimeProduct (determinant_numerator_positive)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicEmbeddingDiagonal (sampledValues)
open RationalMonicEmbeddingNormResidual (norm_against_sampled_embedding_product)
open RationalMonicEmbeddingProductCaps (all_product_caps)
open RationalMonicEmbeddingSlackStage (fixed_integer_cap)
open RationalMonicExactEmbeddingCap
  (polynomial pairGap residualNumerator stageDenominator stageValueCaps stage_payments
   pair_gap_positive actual_root_rows subst_polynomial)
open RationalMonicScalarNorm (norm norm_embedding multiplicationMatrix)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalNonnegativePowerOrder (natural_power_order_reflect)
open RationalPolynomialDot (value)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length subst_coefficients)
open CrossGramStackingAndSamples (stackedCrossTerm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Power-root reflection & modular remainder cell bounds
-- ============================================================================

private theorem normSq_congr {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] normSq u ≐ normSq v := by
  ipra_congr (normSq (var 0) : PTm 1) with [h] using [subst_normSq]

/-- Multiplicativity of squared Gaussian norm under integer powers. -/
theorem normSq_power (u k : PTm n) :
    Γ ⊢[PRAAx] normSq (power u k) ≐ pw (normSq u) k := by
  ipra_induct_upto k
  · exact (normSq_congr (power_zero _)).eqTrans (normSq_one.eqTrans (pw_zero _).eqSymm)
  · ipra_step [ih, _hk] using [subst_power, subst_normSq]
    exact (normSq_congr (power_succ _ _)).eqTrans ((normSq_mul _ _).eqTrans
      ((congrMul ih (.eqRefl _)).eqTrans (pw_succ _ _).eqSymm))

/-- Reflect a Gaussian rational disk bound through a positive integer power `k`. -/
theorem bounded_of_power (q A B k : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (GaussianRationalReciprocal.power q k) (pw A k) (pw B k)) :
    Γ ⊢[PRAAx] bounded q A B := by
  let u := rawGaussian q
  let D := rawDen q
  have hd := raw_den_positive (Γ := Γ) q
  have rep := raw_represents (Γ := Γ) q
  have high := (bounded_iff _ _ _ _ _ (pw_one_le hd k) (pw_one_le hB k)
    (power_represents k hd rep)).iffMp h
  apply (bounded_iff q u D A B hd hB rep).iffMpr
  apply natural_power_order_reflect _ _ _ hk
  refine le_congr ?_ ?_ high
  · exact (congrMul (pw_mul_bases B B k).eqSymm (normSq_power u k)).eqTrans (pw_mul_bases _ _ k).eqSymm
  · exact (congrMul (pw_mul_bases A A k).eqSymm (pw_mul_bases D D k).eqSymm).eqTrans
      (pw_mul_bases _ _ k).eqSymm

def powerCellPrice (Q T R N L A B s : PTm n) :=
  let U := size Q R (length Q)
  let V := denominator Q
  let W := size T R (length T)
  let Z := denominator T
  le ((N * U * Z + W * (L * V)) * pw B s) (pw A s * ((L * V) * Z))

def powerCellSmall (P d F m R N L A B s : PTm n) :=
  let H := GaussianRationalPolynomialPowers.power (coefficients P (succ d)) d s
  powerCellPrice (reducedQuotient F H m (s * d)) (reducedRemainder F H m (s * d)) R N L A B s

ipra_subst powerCellPrice [subst_size, subst_length, subst_denominator]
ipra_subst powerCellSmall
  [subst_powerCellPrice, subst_reducedQuotient, subst_reducedRemainder,
   GaussianRationalPolynomialPowers.subst_power, subst_coefficients]

/-- Bound a polynomial cell evaluation at an approximate root by reducing its `s`-th power mod `F`. -/
theorem powerCell_bound (P d F m R N L A B s z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ succ m)
    (monic : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hs : Γ ⊢[PRAAx] le one s) (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le one L)
    (hz : Γ ⊢[PRAAx] bounded z R one) (root : Γ ⊢[PRAAx] bounded (evaluate F z) N L)
    (h : Γ ⊢[PRAAx] powerCellSmall P d F m R N L A B s) :
    Γ ⊢[PRAAx] bounded (value P d z) A B := by
  let C := coefficients P (succ d)
  let H := GaussianRationalPolynomialPowers.power C d s
  let Q := reducedQuotient F H m (s * d)
  let T := reducedRemainder F H m (s * d)
  have pos := positive_product _ _ hL (denominator_positive Q)
  have first := bounded_product _ _ _ _ _ _ hL (denominator_positive Q) root
    (size_prefix Q R z (length Q) hz (le_refl _))
  have both := bounded_sum _ _ _ _ _ _ pos (denominator_positive T) first
    (size_prefix T R z (length T) hz (le_refl _))
  have eq := (power_evaluation C d s z (coefficients_length _ _)).eqSymm.eqTrans
    (reduction_evaluation F H m (s * d) z hm len monic (power_length _ _ _))
  apply bounded_of_power _ _ _ s hs hB
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ pos (denominator_positive T))
    (pw_one_le hB s) h (bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) both)

-- ============================================================================
-- Section 2: Strict remainder tests & rectangular matrix quotient cost
-- ============================================================================

def strictQuotient (P d F m s : PTm n) :=
  reducedQuotient (polynomial F m)
    (GaussianRationalPolynomialPowers.power (coefficients P (succ d)) d s) m (s * d)

def strictRemainder (P d F m s : PTm n) :=
  reducedRemainder (polynomial F m)
    (GaussianRationalPolynomialPowers.power (coefficients P (succ d)) d s) m (s * d)

def strictCharge (P d F m R s : PTm n) :=
  let Q := strictQuotient P d F m s
  size Q R (length Q) * denominator (strictRemainder P d F m s)

def strictCell (P d F m R A B s : PTm n) :=
  let T := strictRemainder P d F m s
  lt (size T R (length T) * pw B s) (pw A s * denominator T)

ipra_subst strictQuotient
  [subst_reducedQuotient, GaussianRationalPolynomialPowers.subst_power,
   subst_coefficients, subst_polynomial]
ipra_subst strictRemainder
  [subst_reducedRemainder, GaussianRationalPolynomialPowers.subst_power,
   subst_coefficients, subst_polynomial]
ipra_subst strictCharge [subst_size, subst_length, subst_denominator, subst_strictQuotient, subst_strictRemainder]
ipra_subst strictCell [subst_size, subst_length, subst_denominator, subst_strictRemainder]

/-- A strict remainder inequality implies `powerCellSmall` once `strictCharge` fits under `L`. -/
theorem strict_affordable (P d F m R N L A B s : PTm n)
    (room : Γ ⊢[PRAAx] le (N * strictCharge P d F m R s * pw B s) L)
    (test : Γ ⊢[PRAAx] strictCell P d F m R A B s) :
    Γ ⊢[PRAAx] powerCellSmall P d (polynomial F m) m R N L A B s :=
  strict_remainder_paid _ _ _ _ _ _ _ _ (denominator_positive (strictQuotient P d F m s)) room test

def strictPack (P d F m R s : PTm n) := pairT (pairT P d) (pairT (pairT F m) (pairT R s))

def strictInner : PTm 2 :=
  let x := fstT (var 1)
  let t := sndT (var 1)
  strictCharge (cell (fstT (fstT x)) t (var 0)) (sndT (fstT x))
    (fstT (fstT (sndT x))) (sndT (fstT (sndT x))) (fstT (sndT (sndT x))) (sndT (sndT (sndT x)))

def strictRow (x k t : PTm n) := finiteMaximum strictInner k (pairT x t)
def strictOuter : PTm 2 := strictRow (fstT (var 1)) (sndT (var 1)) (var 0)
def strictCost (P d h F m R s k : PTm n) := finiteMaximum strictOuter h (pairT (strictPack P d F m R s) k)
def strictAllowance (P d h F m R N s k B D : PTm n) :=
  N * strictCost P d h F m R s k * (pw B s + pw D s)

ipra_subst strictPack
ipra_subst strictRow [subst_finiteMaximum]
ipra_subst strictCost [subst_finiteMaximum, subst_strictPack]
ipra_subst strictAllowance [subst_strictCost]

/-- Every cell's `strictCharge` is bounded by `strictCost`. -/
theorem strictCost_below (P d h F m R s k i t : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] le (strictCharge (cell P t i) d F m R s) (strictCost P d h F m R s k) := by
  let x := strictPack P d F m R s
  have a := fst_pair (Γ := Γ) (pairT (pairT P d) (pairT (pairT F m) (pairT R s))) t
  apply le_trans (b := strictRow x k t)
  · refine le_congr ?_ (.eqRefl _) (finiteMaximum_at strictInner (x := pairT x t) hi)
    ipra_congr (strictCharge (cell (var 0) (var 1) (var 2)) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [a.fstE.fstE, snd_pair x t, .eqRefl i, a.fstE.sndE,
        a.sndE.fstE.fstE, a.sndE.fstE.sndE, a.sndE.sndE.fstE, a.sndE.sndE.sndE]
      using [inst2, strictInner, subst_strictCharge, subst_cell, x, strictPack]
  · refine le_congr ?_ (.eqRefl _) (finiteMaximum_at strictOuter (x := pairT x k) ht)
    ipra_congr (strictRow (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair x k, snd_pair x k, .eqRefl t] using [inst2, strictOuter, subst_strictRow]

/-- A single `strictAllowance` budget pays both `B^s` and `D^s` room conditions at every cell `(t, i)`. -/
theorem strictCost_budget (P d h F m R N L s k i t B D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (ht : Γ ⊢[PRAAx] lt t h)
    (room : Γ ⊢[PRAAx] le (strictAllowance P d h F m R N s k B D) L) :
    Γ ⊢[PRAAx] le (N * strictCharge (cell P t i) d F m R s * pw B s) L ⋏
      le (N * strictCharge (cell P t i) d F m R s * pw D s) L :=
  strict_cost_room_mono N (strictCharge (cell P t i) d F m R s) (strictCost P d h F m R s k) B D s L
    (strictCost_below P d h F m R s k i t hi ht) room

-- ============================================================================
-- Section 3: Quantitative lower floors & monic norm nonvanishing
-- ============================================================================

/-- Finite Gaussian rational product bound from uniform factor caps. -/
theorem qprod_bounded_of_factors (f : PTm 2) (m x U V : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift U) (Syn.shift V))) :
    Γ ⊢[PRAAx] bounded (qprod f m x) (pw U m) (pw V m) := by
  ipra_induct_upto m (by simp [bounded, RationalArgmin.rationalLE, le_QF])
  · exact bound_congr (product_zero f x).eqSymm (pw_zero U).eqSymm (pw_zero V).eqSymm qone_bounded
  · ipra_step [ih, hi] with [hV]
    exact bound_congr (product_succ f _ _).eqSymm (pw_succ _ _).eqSymm (pw_succ _ _).eqSymm
      (bounded_product _ _ _ _ _ _ (pw_one_le hV _) hV ih (rows.allOpen.wk.wk.impE hi))

/-- Transfer a lower bound `2/B` across a distance `1/D` with `B ≤ D` to `1/B`. -/
theorem lower_persist (x y B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] le B D)
    (near : Γ ⊢[PRAAx] distanceBounded x y one D)
    (low : Γ ⊢[PRAAx] lower y (one + one) B) :
    Γ ⊢[PRAAx] lower x one B :=
  lower_after_error y x one one B (le_refl _) hB low
    (distance_symmetric x y one B hB (distance_radius_mono x y one D one B
      (le_trans hB h) hB (mul_le_mul_left one h) near))

/-- A lower bound `1/B` and distance `1/D` with `2*B ≤ D` imply `x ≠ 0`. -/
theorem nonzero_of_lower_distance (x y B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] le (two * B) D)
    (near : Γ ⊢[PRAAx] distanceBounded x y one D)
    (low : Γ ⊢[PRAAx] lower y one B) :
    Γ ⊢[PRAAx] neg (x ≐ qzero) := by
  have hd := (double_floor_lt_den B D hB h).andE₁
  have bound := (double_floor_lt_den B D hB h).andE₂
  have close := distance_symmetric x y one D hd near
  refine .impI ?_
  have small := (distance_zero_iff y one D hd.wk).iffMp
    (distance_congr (.eqRefl _) Prf.hyp0 (.eqRefl _) (.eqRefl _) close.wk)
  have bad := lower_upper_order y one B one D hB.wk hd.wk low.wk small
  exact le_lt_absurd _ (le_congr (one_mul _) (one_mul _) bad) bound.wk

def crossFloors (T c b N k m B : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ lower
    (stackedCrossTerm (Syn.shift T) (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (var 0))
    (one + one) (Syn.shift B))

def crossPack (T c b N k : PTm n) := pairT T (pairT (pairT c b) (pairT N k))

def crossBody : PTm 2 :=
  let z := sndT (var 1)
  stackedCrossTerm (fstT (var 1)) (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (sndT (sndT z)) (var 0)

def crossProduct (T c b N k m : PTm n) := qprod crossBody m (crossPack T c b N k)

ipra_subst stackedCrossTerm [CrossGramStackingAndSamples.stackedCrossGram,
  LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorGram.crossGram,
  GaussianScalarDeterminant.subst_scalarDet,
  GaussianScalarRectangularDeterminant.subst_rectangularProduct,
  LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedGram.subst_weightedAdjoint,
  CrossGramStackingAndSamples.subst_stackedRows, subst_entry]
ipra_subst crossPack
ipra_subst crossProduct [subst_crossPack]

theorem crossBody_at (T c b N k i : PTm n) :
    Γ ⊢[PRAAx] inst2 crossBody i (crossPack T c b N k) ≐ stackedCrossTerm T c b N k i := by
  have h := snd_pair (Γ := Γ) T (pairT (pairT c b) (pairT N k))
  ipra_congr (stackedCrossTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair T (pairT (pairT c b) (pairT N k)), h.fstE.fstE, h.fstE.sndE, h.sndE.fstE, h.sndE.sndE, .eqRefl i]
    using [crossBody, inst2, crossPack, subst_stackedCrossTerm]

/-- Uniform `2/B` floors on stacked cross-Gram terms imply a `1/B^m` lower bound on their product. -/
theorem crossProduct_lower_of_floors (T c b N k m B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] crossFloors T c b N k m B) :
    Γ ⊢[PRAAx] lower (crossProduct T c b N k m) one (pw B m) := by
  refine uniform_product_lower crossBody m (crossPack T c b N k) B hB ?_
  unfold factorsLower
  ipra_enter [hi] with [hB] using [subst_crossPack]
  ipra_scope i sh Δ shifting [T, c, b, N, k, B]
  exact lower_congr (crossBody_at T' c' b' N' k' i).eqSymm (.eqRefl _) (.eqRefl _)
    (lower_mono _ _ _ _ _ hB hB (floor_mul_two_le B') (h.allOpen.wk.impE hi))

/-- Transfer uniform `2/B` cross-Gram floors across observations at precision `t` to `sampledValues`. -/
theorem sampledValues_product_lower (T c b N k m Y B t K : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] le (K * B) (unit t))
    (near : Γ ⊢[PRAAx] CrossGramStackingAndSamples.observations T c b N k m Y t K)
    (low : Γ ⊢[PRAAx] crossFloors T c b N k m B) :
    Γ ⊢[PRAAx] lower (qprod listBody m Y) one (pw B m) := by
  refine uniform_product_lower listBody m Y B hB ?_
  unfold factorsLower
  ipra_enter [hi] with [hB, h] using [subst_unit]
  ipra_scope i sh Δ shifting [B, t, K]
  have paid : Δ ⊢[PRAAx] le (K' * B') (one * unit t') :=
    le_congr (.eqRefl _) (one_mul _).eqSymm h
  exact lower_persist _ _ _ _ hB (le_refl _)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive _) hB paid (near.allOpen.wk.impE hi))
    (low.allOpen.wk.impE hi)

/-- Distance bound between `embed (norm F G m)` and the sampled embedding product. -/
theorem norm_sample_distance (F G P Q m U V K t : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hV : Γ ⊢[PRAAx] le one V)
    (bezout : Γ ⊢[PRAAx] bezoutIdentity (polynomial F m) P Q)
    (caps : Γ ⊢[PRAAx] stageValueCaps F G P Q m U V K t) :
    let L := samples (polynomial F m) m (stageDenominator F G P Q m U V K t)
    Γ ⊢[PRAAx] distanceBounded (embed (norm F G m)) (qprod listBody m (sampledValues G m L))
      one (unit t) := by
  intro L
  let C := polynomial F m
  let D := stageDenominator F G P Q m U V K t
  let R := sourceRadius C
  let A := residualNumerator F m
  let J := pairGap F Q m
  have pay := stage_payments (Γ := Γ) F G P Q m U V K t
  have len := monic_length (Γ := Γ) (coefficientRows F m) m (embed scalarZero)
  have head := monic_head (Γ := Γ) (coefficientRows F m) m (embed scalarZero)
  have sep := exact_sample_separation C P Q m D len head h.andE₁ pay.andE₁ bezout pay.andE₂.andE₁
  have size := samples_length (Γ := Γ) C m D
  have inv := reciprocal_of_separated_roots L m J size (pair_gap_positive F Q m) sep
  have rows := actual_root_rows F m D h.andE₁ pay.andE₁
  have fixed := fixed_integer_cap (sampledValues G m L) m U V K t hV caps
  have matrices := all_product_caps F G m L R A D (U + K * V) one h size (radius_positive _)
    pay.andE₁ (le_refl _) rows fixed
  have near := norm_against_sampled_embedding_product F G m L R A D _ _ h size
    (radius_positive _) pay.andE₁ rows inv matrices.andE₁ matrices.andE₂
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ pay.andE₁ (denominator_positive _))
    (unit_positive _) pay.andE₂.andE₂ near

def norm_query_clock (F G m U V B K : PTm n) :=
  precision (embed (norm F G m)) (pw U m) (pw V m) (one + productSlack U V K m) +
    binaryLength (K * B + two * pw B m)

theorem norm_query_paid (F G m U V B K : PTm n) :
    Γ ⊢[PRAAx] le (K * B + two * pw B m) (unit (norm_query_clock F G m U V B K)) :=
  le_trans (binary_length_correct _).andE₁
    (GaussianFactorBudget.power_monotone_length _ _ _ (le_succ_self one) (le_add_left _ _))

def norm_query_roots (F G P Q m U V B K : PTm n) :=
  samples (polynomial F m) m (stageDenominator F G P Q m U V K (norm_query_clock F G m U V B K))

/-- Nonvanishing of `norm F G m` from a nearby lower-bounded Gaussian rational `x`. -/
theorem nonzero_norm_of_lower_distance (F G m x B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] le (two * B) D)
    (near : Γ ⊢[PRAAx] distanceBounded (embed (norm F G m)) x one D)
    (low : Γ ⊢[PRAAx] lower x one B) :
    Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (norm F G m) :=
  determinant_numerator_positive (multiplicationMatrix F G m) m
    (nonzero_of_lower_distance _ _ _ _ hB h
      (distance_congr (norm_embedding F G m) (.eqRefl _) (.eqRefl _) (.eqRefl _) near) low)

#print axioms normSq_power
#print axioms bounded_of_power
#print axioms powerCell_bound
#print axioms strict_affordable
#print axioms strictCost_below
#print axioms strictCost_budget
#print axioms qprod_bounded_of_factors
#print axioms lower_persist
#print axioms nonzero_of_lower_distance
#print axioms crossBody_at
#print axioms crossProduct_lower_of_floors
#print axioms sampledValues_product_lower
#print axioms norm_sample_distance
#print axioms norm_query_paid
#print axioms nonzero_norm_of_lower_distance

end LeanProofs.IPRA.Analysis.PowerRootReductionAndLowerFloors

-- ============================================================================
-- Section 4: Sample-floor nonvanishing methods on `CorrectedGramData`
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CrossGramStackingAndSamples
  (compare_entries gramSideTests gridTable grid_comparisons stage_allowance)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleBounds (samples_length)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicNorm (input)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalFiniteLowerProduct
  (factorsLower uniform_product_lower)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers (appendZero)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarListedDiagonal (listBody)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.PowerRootReductionAndLowerFloors
  (crossFloors nonzero_norm_of_lower_distance norm_query_clock norm_query_paid
   norm_query_roots norm_sample_distance sampledValues_product_lower)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingDiagonal (sampledValues)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
  (actual_root_rows polynomial stageDenominator stageValueCaps stage_payments)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct (element)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialDeterminantTermsGaussianEmbedding
  (embedded_shape)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero value)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (ready reduced shaped)
open _root_.LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer (placeCeilingBottom placeCeilingTop)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open _root_.LeanProofs.IPRA.Foundations.PowerRemainderAndFloorBudgets
  (floor_product_den_pos query_margin_split)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : CorrectedGramData n)

private theorem prime_two_here : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.prime (two : PTm n) := by
  have d := _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_dvd (Γ := Γ) (zero : PTm n)
  have e : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf (succ (succ (zero : PTm n))) ≐ two :=
    le_antisymm (Prf.andE₂ d) (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.two_le_lpf _)
  exact _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr e
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_prime _)

/-- Additive valuation of `a.q r` directly from nonvanishing of its three factor norms. -/
theorem places_of_nonzero (p r : PTm n)
    (hp : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.prime p)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (nd : Γ ⊢[PRAAx] nonzero (norm a.F a.D a.degree))
    (ng : Γ ⊢[PRAAx] nonzero (norm a.F a.G a.degree))
    (nz : Γ ⊢[PRAAx] nonzero (norm a.F a.Z a.degree)) :
    Γ ⊢[PRAAx] nonzero (a.q r) ⋏
      ZT.eq (value p (a.q r))
        (value p (norm a.F a.D a.degree) +
          ZT.ofNat (a.auxiliary r) * value p (norm a.F a.G a.degree) +
          value p (norm a.F a.Z a.degree)) :=
  _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct.valuation p a.F a.D a.G a.Z a.degree
    (a.auxiliary r) hp hm (sequence_length _ _ _) (shaped _ _)
    (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _) nd ng nz

/-- Nonvanishing of `a.q r` directly from nonvanishing of its three factor norms. -/
theorem q_nonzero_of_nonzero (r : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (nd : Γ ⊢[PRAAx] nonzero (norm a.F a.D a.degree))
    (ng : Γ ⊢[PRAAx] nonzero (norm a.F a.G a.degree))
    (nz : Γ ⊢[PRAAx] nonzero (norm a.F a.Z a.degree)) :
    Γ ⊢[PRAAx] nonzero (a.q r) :=
  (a.places_of_nonzero two r prime_two_here hm nd ng nz).andE₁

def floorClock (X U V B K : PTm n) : PTm n :=
  norm_query_clock a.F X a.degree U V B K

def floorRoots (X W U V B K : PTm n) : PTm n :=
  norm_query_roots a.F X (a.companion W) (appendZero (a.vector W)) a.degree U V B K

def floorCaps (X W U V B K : PTm n) : Fm PTm n :=
  stageValueCaps a.F X (a.companion W) (appendZero (a.vector W)) a.degree U V K (a.floorClock X U V B K)

def sampleFloors (X W U V B K : PTm n) : Fm PTm n :=
  factorsLower listBody a.degree (sampledValues X a.degree (a.floorRoots X W U V B K)) B

/-- Nonvanishing of `norm a.F X a.degree` from exact-sample caps and uniform `1/B` sample floors. -/
theorem nonzero_of_sample_floors (X W U V B K : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hX : Γ ⊢[PRAAx] rowShape X a.degree zero)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (caps : Γ ⊢[PRAAx] a.floorCaps X W U V B K)
    (low : Γ ⊢[PRAAx] a.sampleFloors X W U V B K) :
    Γ ⊢[PRAAx] nonzero (norm a.F X a.degree) := by
  let t := a.floorClock X U V B K
  have near := norm_sample_distance a.F X (a.companion W) (appendZero (a.vector W)) a.degree U V K t
    (.andI hm (.andI (shaped _ _) hX)) hV (a.bezout W hm sep) caps
  have prodLow := uniform_product_lower listBody a.degree (sampledValues X a.degree (a.floorRoots X W U V B K)) B hB low
  have margin := (query_margin_split K B a.degree _ (norm_query_paid (Γ := Γ) a.F X a.degree U V B K)).andE₂
  exact nonzero_norm_of_lower_distance a.F X a.degree _ (pw B a.degree)
    (_root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit t)
    (floor_product_den_pos B a.degree hB) margin near prodLow

/-- Nonvanishing of `a.q r` directly from exact-sample caps and uniform `1/B` sample floors on `a.H r`. -/
theorem q_nonzero_of_sample_floors (r W U V B K : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (caps : Γ ⊢[PRAAx] a.floorCaps (a.H r) W U V B K)
    (low : Γ ⊢[PRAAx] a.sampleFloors (a.H r) W U V B K) :
    Γ ⊢[PRAAx] nonzero (a.q r) :=
  a.nonzero_of_sample_floors (a.H r) W U V B K hm (a.input_at r hm).andE₂.andE₂ hV hB sep caps low

def gramFloorRoots (W U V B : PTm n) : PTm n :=
  a.floorRoots a.D W U V B a.gramCost

def gramFloorSamples (W U V B : PTm n) : PTm n :=
  gridTable a.left a.right a.entryDegree a.rowCount a.columnCount (a.gramFloorRoots W U V B) a.degree

def gramFloorTests (r W L M U V B : PTm n) : Fm PTm n :=
  gramSideTests (a.gramFloorSamples W U V B) a.rowCount one one a.columnCount a.degree r L M

def gramFloorLowers (W U V B : PTm n) : Fm PTm n :=
  crossFloors (a.gramFloorSamples W U V B) a.rowCount one one a.columnCount a.degree B

/-- Nonvanishing of the Gram norm `norm a.F a.D a.degree` from paired-Gram side tests and `2/B` floors. -/
theorem nonzero_D_of_gram_floors (r W L M U V B : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount)
    (hs : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRealArithmetic.sign M)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (pay : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.CrossGramStackingAndSamples.gramPrice a.columnCount r L M U V)
    (rows : Γ ⊢[PRAAx] a.gramFloorTests r W L M U V B)
    (low : Γ ⊢[PRAAx] a.gramFloorLowers W U V B) :
    Γ ⊢[PRAAx] nonzero (norm a.F a.D a.degree) := by
  let t := a.floorClock a.D U V B a.gramCost
  let P := a.companion W
  let Q := appendZero (a.vector W)
  have p := stage_payments (Γ := Γ) a.F a.D P Q a.degree U V a.gramCost t
  have e := grid_comparisons (Γ := Γ) a.left a.right a.entryDegree a.rowCount a.columnCount
    (a.gramFloorRoots W U V B) a.degree t
  have close := compare_entries a.F a.D a.degree a.gramTable a.columnCount
    (a.entryDegree + a.entryDegree) (a.gramFloorRoots W U V B) _ (a.gramFloorSamples W U V B)
    a.rowCount one one zero t
    hm (embedded_shape a.pairing a.columnCount (a.entryDegree + a.entryDegree))
    (reduced a.modulus a.degree a.pairing a.columnCount (a.entryDegree + a.entryDegree) hm)
    (stage_allowance a.F a.D P Q a.degree U V a.gramCost t)
    (actual_root_rows a.F a.degree (stageDenominator a.F a.D P Q a.degree U V a.gramCost t) hm p.andE₁) e
  let Y := sampledValues a.D a.degree (a.gramFloorRoots W U V B)
  have caps := _root_.LeanProofs.IPRA.Analysis.CrossGramStackingAndSamples.gramFactors_of_observations
    (a.gramFloorSamples W U V B) a.rowCount one one a.columnCount a.degree r L M U V Y t a.gramCost
    hh (le_refl _) hr hs hV pay rows close
  have near := norm_sample_distance a.F a.D P Q a.degree U V a.gramCost t
    (ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree + a.entryDegree) hm)
    hV (a.bezout W hm sep) caps
  have room := norm_query_paid (Γ := Γ) a.F a.D a.degree U V B a.gramCost
  have prodLow := sampledValues_product_lower (a.gramFloorSamples W U V B) a.rowCount one one a.columnCount
    a.degree Y B t a.gramCost hB (query_margin_split _ _ _ _ room).andE₁ close low
  exact nonzero_norm_of_lower_distance a.F a.D a.degree _ (pw B a.degree)
    (_root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit t)
    (floor_product_den_pos B a.degree hB) (query_margin_split _ _ _ _ room).andE₂ near prodLow

/-- Logarithmic bound on `a.q r` from paired Gram samples and sample-floor nonvanishing (zero `unitTest` witnesses). -/
theorem log_of_gram_samples_and_floors (r P D : PTm n) (b : HeightBudget n)
    (W K_G K_Z U_nz V_nz B_nz K_nz : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hV_nz : Γ ⊢[PRAAx] le one V_nz) (hB_nz : Γ ⊢[PRAAx] le one B_nz)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (rows : Γ ⊢[PRAAx] a.gramRateTests r W (toGramRates b D (a.auxiliary r)))
    (hG : Γ ⊢[PRAAx] a.samples a.G W (toGramRates b D (a.auxiliary r)).gammaNum
      (toGramRates b D (a.auxiliary r)).gammaDen K_G)
    (hZ : Γ ⊢[PRAAx] a.samples a.Z W (toGramRates b D (a.auxiliary r)).volumeNum
      (toGramRates b D (a.auxiliary r)).volumeDen K_Z)
    (caps_nz : Γ ⊢[PRAAx] a.floorCaps (a.H r) W U_nz V_nz B_nz K_nz)
    (low_nz : Γ ⊢[PRAAx] a.sampleFloors (a.H r) W U_nz V_nz B_nz K_nz) :
    Γ ⊢[PRAAx] logBound (a.q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.log_of_gram_samples r P D b W K_G K_Z hm hh hr hD
    (a.q_nonzero_of_sample_floors r W U_nz V_nz B_nz K_nz hm hV_nz hB_nz sep caps_nz low_nz)
    sep rows hG hZ

#print axioms places_of_nonzero
#print axioms q_nonzero_of_nonzero
#print axioms nonzero_of_sample_floors
#print axioms q_nonzero_of_sample_floors
#print axioms nonzero_D_of_gram_floors
#print axioms log_of_gram_samples_and_floors

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
