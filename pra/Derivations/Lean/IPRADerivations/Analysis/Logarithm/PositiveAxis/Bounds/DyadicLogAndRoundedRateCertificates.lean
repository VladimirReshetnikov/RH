import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.CharacteristicAndResidualCertificates
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DyadicDifference
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DyadicLogBound
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianDyadicLogObservationOrder
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmFactorFourBound
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianUpperTimeLogarithmPower
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.LogSqrtBound
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalRoundedPrimeRate
import IPRADerivations.Foundations.DyadicLogAndRoundedRateBudgets

/-! # Dyadic-logarithm, upper-time power, and rounded-prime-rate certificates

Zero-`GRH` module completing 100% `grh=0` coverage of
`Analysis/Logarithm/PositiveAxis/Bounds/`, extending
`CharacteristicAndResidualCertificates` with:
1. Meta-level dyadic-floor and `log x ≤ √x` bounds
   (`dyadic_floor_and_log_sqrt_bounds`) via `DyadicDifference` and `LogSqrtBound`.
2. Finite `log 2` enclosure/sign, dyadic sample sandwiches, inverse sandwiches,
   and power/sample order (`logTwo_bounds_and_sign`, `dyadic_sample_sandwich`,
   `inverse_dyadic_sample_sandwich`, `dyadic_power_and_sample_order`) via
   `DyadicLogBound` (`CountedDiskDyadicLog`).
3. Two-sided named real-order comparison against dyadic references
   (`dyadic_observation_order_sandwich`) via `GaussianDyadicLogObservationOrder`.
4. Factor-four finite and sample logarithm bounds
   (`factor_four_finite_and_sample_bounds`) via
   `GaussianPositiveRationalLogarithmFactorFourBound`.
5. Upper-time logarithm power bounds, regularity, and closed forms
   (`upper_time_log_power_bounds`, `upper_time_log_power_closed_pair`) via
   `GaussianUpperTimeLogarithmPower`.
6. Rounded prime-product quotient weights, `under` bounds, and `CorrectedGramData`
   integration (`rounded_pair_weight_and_under`, `rounded_pair_under_of_le`,
   `direct_roundedPair_norms`, `direct_roundedPair_log`,
   `direct_roundedPair_norms_of_cap`, `direct_roundedPair_log_of_cap`,
   `roundedPairScaledSplit_norms`, `roundedPairBinaryAddressed_norms`).

Structured into two namespaces matching Waves 25–59:
1. `LeanProofs.IPRA.Analysis.DyadicLogAndRoundedRateCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.DyadicLogAndRoundedRateCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit)
open _root_.LeanProofs.IPRA.Analysis.GaussianDyadicLogObservationOrder
  (clock order_from_reference order_to_reference upperReference)
open _root_.LeanProofs.IPRA.Analysis.GaussianEuclideanDistanceName (fraction pointCN)
open _root_.LeanProofs.IPRA.Analysis.GaussianGammaCanonicalExponent (constantF)
open _root_.LeanProofs.IPRA.Analysis.GaussianNamedPositiveExponentialOrder (realOrder)
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRealArithmetic (sign)
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRationalLogarithm
  (data logF sample source)
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRationalLogarithmFactorFourBound
  (finite_bound sample_bound)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded distanceBounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (natScale)
open _root_.LeanProofs.IPRA.Analysis.GaussianUpperTimeLogarithmPower
  (actual_original_upper_time_logarithm_named_power_bound_closed
   actual_original_upper_time_logarithm_power_name_regular_closed
   gain nameF original_named_power_bound original_power_bound
   original_power_regularity rawPower)
open _root_.LeanProofs.IPRA.Analysis.Products (fact)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (add negative)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalHarmonicInterval (interval)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (primeWeight quotient_weight under under_rounded_pair)
open _root_.LeanProofs.IPRA.Analysis.RationalNormalForm (wellFormed)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal (pairedAmount)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskDyadicLog
  (dyadic_lower dyadic_upper inverse_dyadic_lower inverse_dyadic_upper
   logTwo logTwo_lower logTwo_sign logTwo_upper power_comparison power_order
   sample_order scaled)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedDyadicTransfer
  (abs_dyadic_le dyadicDifference raw_of_floors)
open _root_.LeanProofs.IPRA.Foundations.DyadicLogAndRoundedRateBudgets
  (one_le_mul_mul_den)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.SignedFloor (zfloor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Combined meta-level dyadic-floor comparison and `Real.log x ≤ Real.sqrt x`. -/
theorem dyadic_floor_and_log_sqrt_bounds (X Y B : ℕ) (hX : 0 < X) (hY : 0 < Y)
    (hB : |(dyadicDifference X Y : ℝ)| ≤ B) (x : ℝ) (hx : 0 < x) :
    |(dyadicDifference X Y : ℝ)| ≤ |(Real.log X - 2 * Real.log Y) / Real.log 2| + 2 ∧
    (2 * X ≤ Y ^ 2 * 2 ^ (B + 2) ∧ Y ^ 2 ≤ X * 2 ^ (B + 2)) ∧
    Real.log x ≤ Real.sqrt x :=
  ⟨abs_dyadic_le X Y hX hY, raw_of_floors X Y B hX hY hB, log_le_sqrt_of_pos hx⟩

/-- 2. Rational enclosure `[1/2, 1]` and positivity sign for `logTwo p`. -/
theorem logTwo_bounds_and_sign (p : PTm n) :
    Γ ⊢[PRAAx]
      rationalLE (fraction one two) (logTwo p) ⋏
      rationalLE (logTwo p) (fraction one one) ⋏
      sign (logTwo p) :=
  .andI (logTwo_lower p) (.andI (logTwo_upper p) (logTwo_sign p))

/-- 3. Two-sided dyadic sandwich around `m * log 2` when `a = b * 2^m`. -/
theorem dyadic_sample_sandwich (p a b m : PTm n)
    (hs : Γ ⊢[PRAAx] source a b)
    (hup : Γ ⊢[PRAAx] le a (b * pw two m))
    (hlo : Γ ⊢[PRAAx] le (b * pw two m) a) :
    Γ ⊢[PRAAx]
      rationalLE (fstT (sample p a b))
        (add (scaled m (logTwo p)) (fraction (num 4 + two * m) (unit p))) ⋏
      rationalLE (scaled m (logTwo p))
        (add (fstT (sample p a b)) (fraction (num 4 + two * m) (unit p))) :=
  .andI (dyadic_upper p a b m hs hup) (dyadic_lower p a b m hs hlo)

/-- 4. Two-sided inverse dyadic sandwich around `-m * log 2` when `a * 2^m = b`. -/
theorem inverse_dyadic_sample_sandwich (p a b m : PTm n)
    (hs : Γ ⊢[PRAAx] source a b)
    (hup : Γ ⊢[PRAAx] le (a * pw two m) b)
    (hlo : Γ ⊢[PRAAx] le b (a * pw two m)) :
    Γ ⊢[PRAAx]
      rationalLE (fstT (sample p a b))
        (add (negative (scaled m (logTwo p))) (fraction (num 4 + two * m) (unit p))) ⋏
      rationalLE (negative (scaled m (logTwo p)))
        (add (fstT (sample p a b)) (fraction (num 4 + two * m) (unit p))) :=
  .andI (inverse_dyadic_upper p a b m hs hup) (inverse_dyadic_lower p a b m hs hlo)

/-- 5. Joint power comparison, power order, and ratio monotonicity of logarithm samples. -/
theorem dyadic_power_and_sample_order (p a b c d m : PTm n)
    (ha : Γ ⊢[PRAAx] source a b) (hc : Γ ⊢[PRAAx] source c d)
    (hle : Γ ⊢[PRAAx] le (a * d) (b * c)) :
    Γ ⊢[PRAAx]
      distanceBounded (sample p (pw a m) (pw b m))
        (natScale m (_root_.LeanProofs.IPRA.Analysis.GaussianHarmonicLogarithmName.sample p a b))
        (two + two * m) (unit p) ⋏
      rationalLE (fstT (sample p (pw a m) (pw b m)))
        (add (scaled m (interval a b (GammaEulerConstantName.mesh
          (_root_.LeanProofs.IPRA.Analysis.GaussianHarmonicLogarithmName.clock p))))
          (fraction (two + two * m) (unit p))) ⋏
      rationalLE (fstT (sample p a b)) (add (fstT (sample p c d)) (fraction two (unit p))) :=
  .andI (power_comparison p a b m ha)
    (.andI (power_order p a b m ha) (sample_order p a b c d ha hc hle))

/-- 6. Named real-order sandwich between `log (2^m)` and `log (2^(m + 1))`. -/
theorem dyadic_observation_order_sandwich (a m p : PTm n)
    (ha : Γ ⊢[PRAAx] wellFormed a) (hp : Γ ⊢[PRAAx] le (clock m) p)
    (hhi : Γ ⊢[PRAAx] rationalLE a (scaled m (logTwo p)))
    (hlo : Γ ⊢[PRAAx] rationalLE (scaled (succ m) (logTwo p)) a) :
    Γ ⊢[PRAAx]
      realOrder constantF logF (embed a) (data (upperReference m) one) ⋏
      realOrder logF constantF (data (unit m) one) (embed a) :=
  .andI (order_to_reference a m p ha hp hhi) (order_from_reference a m p ha hp hlo)

/-- 7. Factor-four finite interval (`5/3`) and sample (`2/1`) logarithm bounds. -/
theorem factor_four_finite_and_sample_bounds (p a b : PTm n)
    (hs : Γ ⊢[PRAAx] source a b)
    (hab : Γ ⊢[PRAAx] le a (num 4 * b)) (hba : Γ ⊢[PRAAx] le b (num 4 * a))
    (hp : Γ ⊢[PRAAx] le (num 5) p) :
    Γ ⊢[PRAAx]
      bounded (embed (interval a b (GammaEulerConstantName.mesh p))) (num 5) (num 3) ⋏
      bounded (sample p a b) two one :=
  .andI (finite_bound p a b hs hab hba) (sample_bound p a b hs hab hba hp)

/-- 8. Combined upper-time logarithm power bound, named bound, and Cauchy regularity. -/
theorem upper_time_log_power_bounds (p q j a b : PTm n)
    (hs : Γ ⊢[PRAAx] source a b) (hba : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx]
      bounded (rawPower p j a b) (pw a j * unit p + gain j a * pw b j) (pw b j * unit p) ⋏
      bounded (ap2 nameF p (_root_.LeanProofs.IPRA.Analysis.GaussianUpperTimeLogarithmPower.data j a b))
        (pw a j * unit p + pw b j) (pw b j * unit p) ⋏
      distanceBounded (rawPower p j a b) (rawPower q j a b)
        (gain j a * (unit p + unit q)) (unit p * unit q) :=
  .andI (original_power_bound p j a b hs hba)
    (.andI (original_named_power_bound p j a b hs hba)
      (original_power_regularity p q j a b hs hba))

/-- 9. Closed-theory pair for upper-time logarithm power regularity and named bound. -/
theorem upper_time_log_power_closed_pair :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      ((source (var 1) (var 2) ⋏ le (var 2) (var 1)) ⟶
        pointCN nameF (_root_.LeanProofs.IPRA.Analysis.GaussianUpperTimeLogarithmPower.data (var 0) (var 1) (var 2)))) ∧
    (([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      ((source (var 2) (var 3) ⋏ le (var 3) (var 2)) ⟶
        bounded (ap2 nameF (var 0)
            (_root_.LeanProofs.IPRA.Analysis.GaussianUpperTimeLogarithmPower.data (var 1) (var 2) (var 3)))
          (pw (var 2) (var 1) * unit (var 0) + pw (var 3) (var 1))
          (pw (var 3) (var 1) * unit (var 0)))) :=
  ⟨actual_original_upper_time_logarithm_power_name_regular_closed,
   actual_original_upper_time_logarithm_named_power_bound_closed⟩

/-- 10. Quotient-weight inequality paired with the `under` bound for a `zfloor`-rounded pair. -/
theorem rounded_pair_weight_and_under {Δ : List (Fm PTm 1)}
    (d M L N k : PTm 1) (u w : PTm 2) (g a : ZT 2)
    (hd : Δ ⊢[PRAAx] le one d) (hm : Δ ⊢[PRAAx] le one M)
    (hl : Δ ⊢[PRAAx] le (M * N) L)
    (hg : Δ.map Fm.shift ⊢[PRAAx] zle g (zfloor a (Syn.shift d))) :
    let q := pairedAmount g g (var 0) N k
    Δ ⊢[PRAAx]
      le (d * ap2 (sumF (quo u (Syn.shift d) * w)) N (var 0)) (ap2 (sumF (u * w)) N (var 0)) ⋏
      under (zabs (numeratorOf q)) (denominatorOf q) (d * (M * fact L))
        (ZT.ofNat (two * k * ap2 (sumF (a.pos * primeWeight M L)) N (var 0))) :=
  .andI (quotient_weight u w N hd) (under_rounded_pair g a k hd hm hl hg)

/-- 11. Positivity of the rounded-pair denominator paired with its `under` bound. -/
theorem rounded_pair_under_positive {Δ : List (Fm PTm 1)}
    (d M L N k : PTm 1) (g a : ZT 2)
    (hd : Δ ⊢[PRAAx] le one d) (hm : Δ ⊢[PRAAx] le one M)
    (hl : Δ ⊢[PRAAx] le (M * N) L)
    (hg : Δ.map Fm.shift ⊢[PRAAx] zle g (zfloor a (Syn.shift d))) :
    let q := pairedAmount g g (var 0) N k
    Δ ⊢[PRAAx]
      le one (d * (M * fact L)) ⋏
      under (zabs (numeratorOf q)) (denominatorOf q) (d * (M * fact L))
        (ZT.ofNat (two * k * ap2 (sumF (a.pos * primeWeight M L)) N (var 0))) :=
  .andI (one_le_mul_mul_den d M (fact L) hd hm (GammaEulerMesh.factorial_positive L))
    (under_rounded_pair g a k hd hm hl hg)

#print axioms dyadic_floor_and_log_sqrt_bounds
#print axioms logTwo_bounds_and_sign
#print axioms dyadic_sample_sandwich
#print axioms inverse_dyadic_sample_sandwich
#print axioms dyadic_power_and_sample_order
#print axioms dyadic_observation_order_sandwich
#print axioms factor_four_finite_and_sample_bounds
#print axioms upper_time_log_power_bounds
#print axioms upper_time_log_power_closed_pair
#print axioms rounded_pair_weight_and_under
#print axioms rounded_pair_under_positive

end LeanProofs.IPRA.Analysis.DyadicLogAndRoundedRateCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.Products (fact)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (logBound primeWeight under under_rounded_pair)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal (pairedAmount)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Foundations.DyadicLogAndRoundedRateBudgets
  (one_le_mul_mul_den zle_add_nonpos_of_nat_le)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.SignedFloor (zfloor)

variable {Δ : List (Fm PTm 1)}

private theorem unshift_all {φ : Fm PTm 2} (h : Δ ⊢[PRAAx] Fm.all φ) :
    Δ.map Fm.shift ⊢[PRAAx] φ := by
  have h' : Δ.map Fm.shift ⊢[PRAAx]
      (φ.subst (Syn.up (fun j : Fin 1 => var j.succ))).subst (Syn.inst (var 0)) :=
    Prf.allE (var 0) h.shift
  rw [Fm.subst_subst] at h'
  have heq : (fun i : Fin 2 =>
      subst (Syn.inst (var 0 : PTm 2)) (up (fun j : Fin 1 => (var j.succ : PTm 2)) i)) =
      (var : Fin 2 → PTm 2) := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  rw [heq, Fm.subst_id] at h'
  exact h'

/-- 12. Direct `norms` from `zfloor`-rounded prime-product pairs for both `q_G` and `q_Z`. -/
theorem direct_roundedPair_norms (a : CorrectedGramData 1)
    (d_G M_G L_G N_G k_G : PTm 1) (g_G a_G : ZT 2) (b_G : ZT 1)
    (d_Z M_Z L_Z N_Z k_Z : PTm 1) (g_Z a_Z : ZT 2) (b_Z : ZT 1)
    (r D : PTm 1) (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hdG : Δ ⊢[PRAAx] le one d_G) (hMG : Δ ⊢[PRAAx] le one M_G) (hlG : Δ ⊢[PRAAx] le (M_G * N_G) L_G)
    (hgG : Δ ⊢[PRAAx] Fm.all (zle g_G (zfloor a_G (Syn.shift d_G))))
    (hinvG : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).gammaDen
      (toGramRates b D (a.auxiliary r)).gammaNum (d_G * (M_G * fact L_G)) b_G)
    (hsumG : Δ ⊢[PRAAx] zle (ZT.ofNat (two * k_G * ap2 (sumF (a_G.pos * primeWeight M_G L_G)) N_G (var 0)) + b_G)
      (ZT.ofNat zero))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hMZ : Δ ⊢[PRAAx] le one M_Z) (hlZ : Δ ⊢[PRAAx] le (M_Z * N_Z) L_Z)
    (hgZ : Δ ⊢[PRAAx] Fm.all (zle g_Z (zfloor a_Z (Syn.shift d_Z))))
    (hinvZ : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).volumeDen
      (toGramRates b D (a.auxiliary r)).volumeNum (d_Z * (M_Z * fact L_Z)) b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (ZT.ofNat (two * k_Z * ap2 (sumF (a_Z.pos * primeWeight M_Z L_Z)) N_Z (var 0)) + b_Z)
      (ZT.ofNat zero)) :
    let q_G := pairedAmount g_G g_G (var 0) N_G k_G
    let q_Z := pairedAmount g_Z g_Z (var 0) N_Z k_Z
    Δ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) :=
  a.direct_logSign_norms
    (pairedAmount g_G g_G (var 0) N_G k_G)
    (pairedAmount g_Z g_Z (var 0) N_Z k_Z)
    r D (d_G * (M_G * fact L_G)) (d_Z * (M_Z * fact L_Z))
    (ZT.ofNat (two * k_G * ap2 (sumF (a_G.pos * primeWeight M_G L_G)) N_G (var 0))) b_G
    (ZT.ofNat (two * k_Z * ap2 (sumF (a_Z.pos * primeWeight M_Z L_Z)) N_Z (var 0))) b_Z
    b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (one_le_mul_mul_den d_G M_G (fact L_G) hdG hMG (GammaEulerMesh.factorial_positive L_G))
    (under_rounded_pair g_G a_G k_G hdG hMG hlG (unshift_all hgG)) hinvG hsumG
    (one_le_mul_mul_den d_Z M_Z (fact L_Z) hdZ hMZ (GammaEulerMesh.factorial_positive L_Z))
    (under_rounded_pair g_Z a_Z k_Z hdZ hMZ hlZ (unshift_all hgZ)) hinvZ hsumZ

/-- 13. Direct `logBound` from `zfloor`-rounded prime-product pairs for both `q_G` and `q_Z`. -/
theorem direct_roundedPair_log (a : CorrectedGramData 1)
    (d_G M_G L_G N_G k_G : PTm 1) (g_G a_G : ZT 2) (b_G : ZT 1)
    (d_Z M_Z L_Z N_Z k_Z : PTm 1) (g_Z a_Z : ZT 2) (b_Z : ZT 1)
    (r P D : PTm 1) (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (pairedAmount g_G g_G (var 0) N_G k_G))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (pairedAmount g_Z g_Z (var 0) N_Z k_Z))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hdG : Δ ⊢[PRAAx] le one d_G) (hMG : Δ ⊢[PRAAx] le one M_G) (hlG : Δ ⊢[PRAAx] le (M_G * N_G) L_G)
    (hgG : Δ ⊢[PRAAx] Fm.all (zle g_G (zfloor a_G (Syn.shift d_G))))
    (hinvG : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).gammaDen
      (toGramRates b D (a.auxiliary r)).gammaNum (d_G * (M_G * fact L_G)) b_G)
    (hsumG : Δ ⊢[PRAAx] zle (ZT.ofNat (two * k_G * ap2 (sumF (a_G.pos * primeWeight M_G L_G)) N_G (var 0)) + b_G)
      (ZT.ofNat zero))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hMZ : Δ ⊢[PRAAx] le one M_Z) (hlZ : Δ ⊢[PRAAx] le (M_Z * N_Z) L_Z)
    (hgZ : Δ ⊢[PRAAx] Fm.all (zle g_Z (zfloor a_Z (Syn.shift d_Z))))
    (hinvZ : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).volumeDen
      (toGramRates b D (a.auxiliary r)).volumeNum (d_Z * (M_Z * fact L_Z)) b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (ZT.ofNat (two * k_Z * ap2 (sumF (a_Z.pos * primeWeight M_Z L_Z)) N_Z (var 0)) + b_Z)
      (ZT.ofNat zero)) :
    let q_G := pairedAmount g_G g_G (var 0) N_G k_G
    let q_Z := pairedAmount g_Z g_Z (var 0) N_Z k_Z
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.direct_logSign_log
    (pairedAmount g_G g_G (var 0) N_G k_G)
    (pairedAmount g_Z g_Z (var 0) N_Z k_Z)
    r P D (d_G * (M_G * fact L_G)) (d_Z * (M_Z * fact L_Z))
    (ZT.ofNat (two * k_G * ap2 (sumF (a_G.pos * primeWeight M_G L_G)) N_G (var 0))) b_G
    (ZT.ofNat (two * k_Z * ap2 (sumF (a_Z.pos * primeWeight M_Z L_Z)) N_Z (var 0))) b_Z
    b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk
    (one_le_mul_mul_den d_G M_G (fact L_G) hdG hMG (GammaEulerMesh.factorial_positive L_G))
    (under_rounded_pair g_G a_G k_G hdG hMG hlG (unshift_all hgG)) hinvG hsumG
    (one_le_mul_mul_den d_Z M_Z (fact L_Z) hdZ hMZ (GammaEulerMesh.factorial_positive L_Z))
    (under_rounded_pair g_Z a_Z k_Z hdZ hMZ hlZ (unshift_all hgZ)) hinvZ hsumZ

/-- 14. Direct `norms` from `zfloor`-rounded pairs with natural upper caps `cap_G`, `cap_Z`. -/
theorem direct_roundedPair_norms_of_cap (a : CorrectedGramData 1)
    (d_G M_G L_G N_G k_G cap_G : PTm 1) (g_G a_G : ZT 2) (b_G : ZT 1)
    (d_Z M_Z L_Z N_Z k_Z cap_Z : PTm 1) (g_Z a_Z : ZT 2) (b_Z : ZT 1)
    (r D : PTm 1) (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hdG : Δ ⊢[PRAAx] le one d_G) (hMG : Δ ⊢[PRAAx] le one M_G) (hlG : Δ ⊢[PRAAx] le (M_G * N_G) L_G)
    (hgG : Δ ⊢[PRAAx] Fm.all (zle g_G (zfloor a_G (Syn.shift d_G))))
    (hcapG : Δ ⊢[PRAAx] le (two * k_G * ap2 (sumF (a_G.pos * primeWeight M_G L_G)) N_G (var 0)) cap_G)
    (hinvG : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).gammaDen
      (toGramRates b D (a.auxiliary r)).gammaNum (d_G * (M_G * fact L_G)) b_G)
    (hsumG : Δ ⊢[PRAAx] zle (ZT.ofNat cap_G + b_G) (ZT.ofNat zero))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hMZ : Δ ⊢[PRAAx] le one M_Z) (hlZ : Δ ⊢[PRAAx] le (M_Z * N_Z) L_Z)
    (hgZ : Δ ⊢[PRAAx] Fm.all (zle g_Z (zfloor a_Z (Syn.shift d_Z))))
    (hcapZ : Δ ⊢[PRAAx] le (two * k_Z * ap2 (sumF (a_Z.pos * primeWeight M_Z L_Z)) N_Z (var 0)) cap_Z)
    (hinvZ : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).volumeDen
      (toGramRates b D (a.auxiliary r)).volumeNum (d_Z * (M_Z * fact L_Z)) b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (ZT.ofNat cap_Z + b_Z) (ZT.ofNat zero)) :
    let q_G := pairedAmount g_G g_G (var 0) N_G k_G
    let q_Z := pairedAmount g_Z g_Z (var 0) N_Z k_Z
    Δ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) :=
  a.direct_roundedPair_norms
    d_G M_G L_G N_G k_G g_G a_G b_G d_Z M_Z L_Z N_Z k_Z g_Z a_Z b_Z
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hdG hMG hlG hgG hinvG (zle_add_nonpos_of_nat_le cap_G _ b_G hcapG hsumG)
    hdZ hMZ hlZ hgZ hinvZ (zle_add_nonpos_of_nat_le cap_Z _ b_Z hcapZ hsumZ)

/-- 15. Direct `logBound` from `zfloor`-rounded pairs with natural upper caps `cap_G`, `cap_Z`. -/
theorem direct_roundedPair_log_of_cap (a : CorrectedGramData 1)
    (d_G M_G L_G N_G k_G cap_G : PTm 1) (g_G a_G : ZT 2) (b_G : ZT 1)
    (d_Z M_Z L_Z N_Z k_Z cap_Z : PTm 1) (g_Z a_Z : ZT 2) (b_Z : ZT 1)
    (r P D : PTm 1) (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (pairedAmount g_G g_G (var 0) N_G k_G))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (pairedAmount g_Z g_Z (var 0) N_Z k_Z))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hdG : Δ ⊢[PRAAx] le one d_G) (hMG : Δ ⊢[PRAAx] le one M_G) (hlG : Δ ⊢[PRAAx] le (M_G * N_G) L_G)
    (hgG : Δ ⊢[PRAAx] Fm.all (zle g_G (zfloor a_G (Syn.shift d_G))))
    (hcapG : Δ ⊢[PRAAx] le (two * k_G * ap2 (sumF (a_G.pos * primeWeight M_G L_G)) N_G (var 0)) cap_G)
    (hinvG : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).gammaDen
      (toGramRates b D (a.auxiliary r)).gammaNum (d_G * (M_G * fact L_G)) b_G)
    (hsumG : Δ ⊢[PRAAx] zle (ZT.ofNat cap_G + b_G) (ZT.ofNat zero))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hMZ : Δ ⊢[PRAAx] le one M_Z) (hlZ : Δ ⊢[PRAAx] le (M_Z * N_Z) L_Z)
    (hgZ : Δ ⊢[PRAAx] Fm.all (zle g_Z (zfloor a_Z (Syn.shift d_Z))))
    (hcapZ : Δ ⊢[PRAAx] le (two * k_Z * ap2 (sumF (a_Z.pos * primeWeight M_Z L_Z)) N_Z (var 0)) cap_Z)
    (hinvZ : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).volumeDen
      (toGramRates b D (a.auxiliary r)).volumeNum (d_Z * (M_Z * fact L_Z)) b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (ZT.ofNat cap_Z + b_Z) (ZT.ofNat zero)) :
    let q_G := pairedAmount g_G g_G (var 0) N_G k_G
    let q_Z := pairedAmount g_Z g_Z (var 0) N_Z k_Z
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.direct_roundedPair_log
    d_G M_G L_G N_G k_G g_G a_G b_G d_Z M_Z L_Z N_Z k_Z g_Z a_Z b_Z
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk
    hdG hMG hlG hgG hinvG (zle_add_nonpos_of_nat_le cap_G _ b_G hcapG hsumG)
    hdZ hMZ hlZ hgZ hinvZ (zle_add_nonpos_of_nat_le cap_Z _ b_Z hcapZ hsumZ)

/-- 16. All three factor `norms` for scaled split-buffer tables from `zfloor`-rounded pairs. -/
theorem roundedPairScaledSplit_norms (a : CorrectedGramData 1)
    (B_P B_Q G_aux m_G_aux : PTm 1) (f_aux : ZT 2) (x N r_t d_out : PTm 1)
    (d_G M_G L_G N_G k_G : PTm 1) (g_G a_G : ZT 2) (b_G : ZT 1)
    (d_Z M_Z L_Z N_Z k_Z : PTm 1) (g_Z a_Z : ZT 2) (b_Z : ZT 1)
    (r D : PTm 1) (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (hdG : Δ ⊢[PRAAx] le one d_G) (hMG : Δ ⊢[PRAAx] le one M_G) (hlG : Δ ⊢[PRAAx] le (M_G * N_G) L_G)
    (hgG : Δ ⊢[PRAAx] Fm.all (zle g_G (zfloor a_G (Syn.shift d_G))))
    (hinvG : Δ ⊢[PRAAx] under
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum
      (d_G * (M_G * fact L_G)) b_G)
    (hsumG : Δ ⊢[PRAAx] zle (ZT.ofNat (two * k_G * ap2 (sumF (a_G.pos * primeWeight M_G L_G)) N_G (var 0)) + b_G)
      (ZT.ofNat zero))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hMZ : Δ ⊢[PRAAx] le one M_Z) (hlZ : Δ ⊢[PRAAx] le (M_Z * N_Z) L_Z)
    (hgZ : Δ ⊢[PRAAx] Fm.all (zle g_Z (zfloor a_Z (Syn.shift d_Z))))
    (hinvZ : Δ ⊢[PRAAx] under
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum
      (d_Z * (M_Z * fact L_Z)) b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (ZT.ofNat (two * k_Z * ap2 (sumF (a_Z.pos * primeWeight M_Z L_Z)) N_Z (var 0)) + b_Z)
      (ZT.ofNat zero)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    let q_G := pairedAmount g_G g_G (var 0) N_G k_G
    let q_Z := pairedAmount g_Z g_Z (var 0) N_Z k_Z
    Δ ⊢[PRAAx] (fm.withConstantScalars q_G q_Z).norms r (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).direct_roundedPair_norms
    d_G M_G L_G N_G k_G g_G a_G b_G d_Z M_Z L_Z N_Z k_Z g_Z a_Z b_Z
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hdG hMG hlG hgG hinvG hsumG hdZ hMZ hlZ hgZ hinvZ hsumZ

/-- 17. All three factor `norms` for binary-addressed tables from `zfloor`-rounded pairs. -/
theorem roundedPairBinaryAddressed_norms (a : CorrectedGramData 1)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G_aux : PTm 1)
    (f_aux : ZT 2) (x N r_t d_out : PTm 1)
    (d_G M_G L_G N_G k_G : PTm 1) (g_G a_G : ZT 2) (b_G : ZT 1)
    (d_Z M_Z L_Z N_Z k_Z : PTm 1) (g_Z a_Z : ZT 2) (b_Z : ZT 1)
    (r D : PTm 1) (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (hdG : Δ ⊢[PRAAx] le one d_G) (hMG : Δ ⊢[PRAAx] le one M_G) (hlG : Δ ⊢[PRAAx] le (M_G * N_G) L_G)
    (hgG : Δ ⊢[PRAAx] Fm.all (zle g_G (zfloor a_G (Syn.shift d_G))))
    (hinvG : Δ ⊢[PRAAx] under
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum
      (d_G * (M_G * fact L_G)) b_G)
    (hsumG : Δ ⊢[PRAAx] zle (ZT.ofNat (two * k_G * ap2 (sumF (a_G.pos * primeWeight M_G L_G)) N_G (var 0)) + b_G)
      (ZT.ofNat zero))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hMZ : Δ ⊢[PRAAx] le one M_Z) (hlZ : Δ ⊢[PRAAx] le (M_Z * N_Z) L_Z)
    (hgZ : Δ ⊢[PRAAx] Fm.all (zle g_Z (zfloor a_Z (Syn.shift d_Z))))
    (hinvZ : Δ ⊢[PRAAx] under
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum
      (d_Z * (M_Z * fact L_Z)) b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (ZT.ofNat (two * k_Z * ap2 (sumF (a_Z.pos * primeWeight M_Z L_Z)) N_Z (var 0)) + b_Z)
      (ZT.ofNat zero)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    let q_G := pairedAmount g_G g_G (var 0) N_G k_G
    let q_Z := pairedAmount g_Z g_Z (var 0) N_Z k_Z
    Δ ⊢[PRAAx] (fm.withConstantScalars q_G q_Z).norms r (toGramRates b D (fm.auxiliary r)) := by
  let a' : CorrectedGramData 1 :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.roundedPairScaledSplit_norms B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    d_G M_G L_G N_G k_G g_G a_G b_G d_Z M_Z L_Z N_Z k_Z g_Z a_Z b_Z
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hdG hMG hlG hgG hinvG hsumG hdZ hMZ hlZ hgZ hinvZ hsumZ

#print axioms direct_roundedPair_norms
#print axioms direct_roundedPair_log
#print axioms direct_roundedPair_norms_of_cap
#print axioms direct_roundedPair_log_of_cap
#print axioms roundedPairScaledSplit_norms
#print axioms roundedPairBinaryAddressed_norms

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
