import IPRADerivations.Foundations.ShortColumnShiftBudgets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.WeightedGramAndConstantScalarCertificates
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedShort
import IPRADerivations.Analysis.Polynomials.Products.RationalCoefficientValuation

/-! # Pure `minValScan` short-column certificates and automatic unit-scalar discharge

Zero-`GRH` module at arbitrary arity `n` extending `WeightedGramAndConstantScalarCertificates`:
1. Replaces `weightedGramNetChecks` (`V_D` + `RationalMonicBasisTest` +
   `RationalMonicIndexBound` + `RationalWeightedGram.columns` + `ratio`/`power`)
   with pure `minValScan` valuation-floor checks (`shortFitsGramChecks`, zero `V_D`!)
   via `RationalCoefficientValuation.fits` and `RationalWeightedShort`.
2. Provides automatic `scalarOne` nonvanishing, unit-ball bound, and
   `scalarValChecks_one_of_nonneg` discharge for constant unit scalars.

Structured into two namespaces matching Waves 25–35:
1. `LeanProofs.IPRA.Analysis.ShortColumnScanAndUnitScalarCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (5 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.ShortColumnScanAndUnitScalarCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms
  (cell subst_cell)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal
  (bound_congr qone_bounded)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (embed embed_one scalarOne)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators (total)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers (coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero ratio value value_power value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder (value_one)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding
  (power power_zero subst_power)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGram
  (columnRow columns)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGramPrice (test)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal
  (coefficients_iff_exponent fits fits_mono subst_coefficients subst_fits)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (columnShiftGramChecks columnShiftProbe columnShiftRow scalarValChecks scalarValRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.RuntimePermutationPrefix
  (flag long short subst_flag)
open _root_.LeanProofs.IPRA.Foundations.ShortColumnShiftBudgets
  (zle_mul_zero_eq_zero zle_of_eq_zero_left zle_one_mul_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prime_two_scan : Γ ⊢[PRAAx] prime (two : PTm n) := by
  have d := _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_dvd (Γ := Γ) (zero : PTm n)
  have e : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf
      (succ (succ (zero : PTm n))) ≐ two :=
    le_antisymm (Prf.andE₂ d) (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.two_le_lpf _)
  exact _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr e
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_prime _)

-- ============================================================================
-- Definitions: pure `minValScan` short-column table and net-check predicates
-- ============================================================================

def shortFitsCell (p r i C H : PTm n) (u : ZT n) : Fm PTm n :=
  (lt i r ⟶ fits p C H u) ⋏ (le r i ⟶ fits p C H (ZT.ofNat zero))

def shortFitsRow (p r A k d t : PTm n) (u : ZT n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    shortFitsCell (Syn.shift p) (Syn.shift r) (var 0)
      (cell (Syn.shift A) (Syn.shift t) (var 0)) (succ (Syn.shift d))
      (u.subst (fun j => var j.succ)))

def shortFitsTable (p r A h k d : PTm n) (u : ZT n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    shortFitsRow (Syn.shift p) (Syn.shift r) (Syn.shift A)
      (Syn.shift k) (Syn.shift d) (var 0) (u.subst (fun j => var j.succ)))

@[simp] theorem subst_shortFitsCell {m : ℕ} (σ : Fin n → PTm m)
    (p r i C H : PTm n) (u : ZT n) :
    (shortFitsCell p r i C H u).subst σ =
      shortFitsCell (Syn.subst σ p) (Syn.subst σ r) (Syn.subst σ i)
        (Syn.subst σ C) (Syn.subst σ H) (u.subst σ) := by
  simp [shortFitsCell, subst_fits, ZT.subst_ofNat]

private theorem shift_subst_zt {m : ℕ} (σ : Fin n → PTm m) (u : ZT n) :
    (u.subst (fun j => var j.succ)).subst (up σ) =
      (u.subst σ).subst (fun j => var j.succ) := by
  cases u with
  | mk p q =>
    simp only [ZT.subst, ZT.mk.injEq]
    exact ⟨(Syn.subst_shift (up σ) p).trans (Syn.shift_subst σ p).symm,
           (Syn.subst_shift (up σ) q).trans (Syn.shift_subst σ q).symm⟩

@[simp] private theorem inst_shift_zt {k : ℕ} (t : PTm k) (u : ZT k) :
    (u.subst (fun j => var j.succ)).subst (Syn.inst t) = u := by
  cases u with
  | mk p q =>
    simp only [ZT.subst, ZT.mk.injEq]
    constructor <;> (change Syn.subst (Syn.inst t) (Syn.shift _) = _; simp [Syn.subst_shift, Syn.inst])

@[simp] theorem subst_shortFitsRow {m : ℕ} (σ : Fin n → PTm m)
    (p r A k d t : PTm n) (u : ZT n) :
    (shortFitsRow p r A k d t u).subst σ =
      shortFitsRow (Syn.subst σ p) (Syn.subst σ r) (Syn.subst σ A)
        (Syn.subst σ k) (Syn.subst σ d) (Syn.subst σ t) (u.subst σ) := by
  simp [shortFitsRow, subst_shortFitsCell, subst_cell, Syn.subst_shift, Syn.shift_subst,
    shift_subst_zt]

@[simp] theorem subst_shortFitsTable {m : ℕ} (σ : Fin n → PTm m)
    (p r A h k d : PTm n) (u : ZT n) :
    (shortFitsTable p r A h k d u).subst σ =
      shortFitsTable (Syn.subst σ p) (Syn.subst σ r) (Syn.subst σ A)
        (Syn.subst σ h) (Syn.subst σ k) (Syn.subst σ d) (u.subst σ) := by
  simp [shortFitsTable, subst_shortFitsRow, Syn.subst_shift, Syn.shift_subst,
    shift_subst_zt]

def shortFitsTest (p r F m P Q h k d S : PTm n) (u e : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  shortFitsTable p r P h k d u ⋏
  shortFitsTable p r Q h k d u ⋏
  zle (ZT.ofNat (S * (r + r)) * u) e

def shortFitsProbe (p r F m P Q h k d S : PTm n) (u e : ZT n) : Fm PTm n :=
  gramException p F m P Q h k d e ⟶ shortFitsTest p r F m P Q h k d S u e

def shortFitsNetRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q h k d S N x : PTm n) (u : ZT n) : Fm PTm n :=
  (lt p N ⟶ shortFitsProbe p r F m P Q h k d S u (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ shortFitsProbe p r F m P Q h k d S u (ZT.ofNat zero))

/-- Pure `minValScan` short-column Gram finite-place certificate (no `V_D` index table). -/
def shortFitsGramChecks (a E_I : ZB) (c : PTm 1) (u_D : ZT 2)
    (r F m P Q h k d S N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d))) ⟶
    prime (var 0) ⟶
    shortFitsNetRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d)
      (Syn.shift S) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Convert a `minValScan` floor `u` into weighted integrality against `(ratio p u)^1`. -/
theorem fits_to_weighted_one (p C H : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] fits p C H u) :
    Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients
      p (power (ratio p u.pos u.neg) one) C H := by
  have hb := value_ratio p u.pos u.neg hp
  have hpow := value_power p (ratio p u.pos u.neg) one hp hb.andE₁
  have veq : Γ ⊢[PRAAx] ZT.eq (value p (power (ratio p u.pos u.neg) one)) u := by
    apply ZT.derive
    rw [ZT.toZ_eq hpow.andE₂, ZT.toZ_mul, ZT.toZ_eq hb.andE₂, ← ZT.toZ_mul]
    exact ZT.toZ_eq (zle_one_mul_eq u)
  exact (coefficients_iff_exponent C H hp (.andI hpow.andE₁ veq)).iffMpr h

/-- 2. Convert a `minValScan` floor `0` into weighted integrality against `(ratio p u)^0`. -/
theorem fits_zero_to_weighted_zero (p C H : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] fits p C H (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients
      p (power (ratio p u.pos u.neg) zero) C H := by
  ipra_rw [power_zero (ratio p u.pos u.neg)] using [subst_coefficients]
  exact (coefficients_iff_exponent C H hp (value_one p hp)).iffMpr h

/-- 3. Convert a rank-split `shortFitsCell` into `coefficients p (power (ratio p u) (flag r i))`. -/
theorem shortFitsCell_to_weighted (p r i C H : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] shortFitsCell p r i C H u) :
    Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients
      p (power (ratio p u.pos u.neg) (flag r i)) C H := by
  ipra_cases (lt_or_le i r) as [yes, no] with [hp, h]
  · ipra_rw [short r i yes] using [subst_coefficients, subst_power]
    exact fits_to_weighted_one p C H u hp (h.andE₁.impE yes)
  · ipra_rw [long r i no] using [subst_coefficients, subst_power]
    exact fits_zero_to_weighted_zero p C H u hp (h.andE₂.impE no)

/-- 4. Convert `shortFitsTable` into `RationalWeightedGram.columns`. -/
theorem shortFitsTable_to_columns (p r A h k d : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] shortFitsTable p r A h k d u) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r A h k d := by
  unfold columns columnRow
  ipra_enter [ht, hi] with [hp, a]
    using [_root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
      subst_shortFitsTable, subst_power, subst_flag, subst_coefficients, subst_cell]
  ipra_scope [t, i] sh Δ
  ipra_specialize a at t as row with [ht] using [shortFitsTable, subst_shortFitsRow, inst_shift_zt]
  ipra_specialize row at i as cel with [hi] using [shortFitsRow, subst_shortFitsCell, subst_cell, inst_shift_zt]
  exact shortFitsCell_to_weighted _ _ _ _ _ _ hp cel

/-- 5. Monotonicity of `shortFitsTable` in the short-column floor `u`. -/
theorem shortFitsTable_mono (p r A h k d : PTm n) (u u' : ZT n)
    (hu : Γ ⊢[PRAAx] zle u u') (a : Γ ⊢[PRAAx] shortFitsTable p r A h k d u) :
    Γ ⊢[PRAAx] shortFitsTable p r A h k d u' := by
  unfold shortFitsTable shortFitsRow shortFitsCell
  ipra_enter [ht, hi] with [hu, a]
    using [subst_shortFitsTable, subst_shortFitsRow, subst_shortFitsCell, subst_fits, subst_cell,
      ZT.subst_ofNat]
  ipra_scope [t, i] sh Δ
  ipra_specialize a at t as row with [ht] using [shortFitsTable, subst_shortFitsRow, inst_shift_zt]
  ipra_specialize row at i as cel with [hi] using [shortFitsRow, subst_shortFitsCell, subst_cell, inst_shift_zt]
  refine .andI (.impI ?_) (.impI ?_)
  · exact fits_mono hu.wk (cel.andE₁.wk.impE Prf.hyp0)
  · exact cel.andE₂.wk.impE Prf.hyp0

/-- 6. Convert `shortFitsTest` directly into `RationalWeightedGramPrice.test`. -/
theorem shortFitsTest_to_weightedGramPrice (p r F m P Q h k d S : PTm n) (u e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (src : Γ ⊢[PRAAx] shortFitsTest p r F m P Q h k d S u e) :
    Γ ⊢[PRAAx] test p r F m P Q h k d S u e :=
  .andI (.andI src.andE₁
    (.andI (shortFitsTable_to_columns p r P h k d u hp src.andE₂.andE₁)
      (shortFitsTable_to_columns p r Q h k d u hp src.andE₂.andE₂.andE₁)))
    src.andE₂.andE₂.andE₂

/-- 7. Convert `shortFitsProbe` into `columnShiftProbe`. -/
theorem shortFitsProbe_to_columnShift (p r F m P Q h k d S : PTm n) (u e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (src : Γ ⊢[PRAAx] shortFitsProbe p r F m P Q h k d S u e) :
    Γ ⊢[PRAAx] columnShiftProbe p r F m P Q h k d S u e :=
  .impI (shortFitsTest_to_weightedGramPrice p r F m P Q h k d S u e hp.wk (src.wk.impE Prf.hyp0))

/-- 8. Convert `shortFitsGramChecks` into `columnShiftGramChecks`. -/
theorem shortFitsGramChecks_to_columnShift (a E_I : ZB) (c : PTm 1) (u_D : ZT 2)
    (r F m P Q h k d S N x : PTm n)
    (src : Γ ⊢[PRAAx] shortFitsGramChecks a E_I c u_D r F m P Q h k d S N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c u_D r F m P Q h k d S N x := by
  unfold columnShiftGramChecks
  refine .allI (.impI (.impI ?_))
  have row := (src.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  exact .andI
    (.impI (shortFitsProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0.wk
      (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (shortFitsProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0.wk
      (row.andE₂.wk.impE Prf.hyp0)))

/-- 9. `scalarOne` is unconditionally nonzero. -/
theorem scalarOne_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  (value_one (two : PTm n) prime_two_scan).andE₁

/-- 10. `embed scalarOne` lies in the closed unit ball `bounded _ one one`. -/
theorem scalarOne_bounded_one : Γ ⊢[PRAAx] bounded (embed (scalarOne : PTm n)) one one :=
  bound_congr (embed_one (Γ := Γ)).eqSymm (.eqRefl one) (.eqRefl one) qone_bounded

/-- 11. Automatic `scalarValChecks` for `scalarOne` from nonnegativity of `E_X` below `N`. -/
theorem scalarValChecks_one_of_nonneg (E_X : ZB) (S N x : PTm n)
    (hE : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      zle (ZT.ofNat zero) (E_X.val (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] scalarValChecks E_X scalarOne S N x := by
  unfold scalarValChecks scalarValRow
  ipra_enter [hlt, hp]
  have v1 := value_one (var 0 : PTm (n + 1)) hp
  refine .andI (.impI ?_) (.impI ?_)
  · exact zle_of_eq_zero_left _ _ _ v1.andE₂.wk
      ((hE.allOpen.wk.wk.wk.impE Prf.hyp0).impE hp.wk)
  · exact zle_mul_zero_eq_zero _ _ v1.andE₂.wk

#print axioms fits_to_weighted_one
#print axioms fits_zero_to_weighted_zero
#print axioms shortFitsCell_to_weighted
#print axioms shortFitsTable_to_columns
#print axioms shortFitsTable_mono
#print axioms shortFitsTest_to_weightedGramPrice
#print axioms shortFitsProbe_to_columnShift
#print axioms shortFitsGramChecks_to_columnShift
#print axioms scalarOne_nonzero
#print axioms scalarOne_bounded_one
#print axioms scalarValChecks_one_of_nonneg

end LeanProofs.IPRA.Analysis.ShortColumnScanAndUnitScalarCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` bridges (5 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.ShortColumnScanAndUnitScalarCertificates
  (scalarOne_bounded_one scalarOne_nonzero scalarValChecks_one_of_nonneg
   shortFitsGramChecks_to_columnShift)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (constList_norm_bound scalarValChecks)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pure `minValScan` short-column Gram certificate on `a.D` (no `V_D` index table). -/
def shortFitsGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (u_D : ZT 2) (r S N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.ShortColumnScanAndUnitScalarCertificates.shortFitsGramChecks
    a_zb E_I c u_D r a.modulus a.degree a.left a.right a.rowCount a.columnCount
    a.entryDegree S N x

/-- 1. Joint `nonzero` and `signedBounds` from pure `shortFitsGramChecks` and direct `scalarValChecks`. -/
theorem shortFits_and_constScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (q_G q_Z r S N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hD_chk : Δ ⊢[PRAAx] a.shortFitsGramChecks a_zb (fees I_zb one a.degree) S u_D r S N (var 0))
    (hG_chk : Δ ⊢[PRAAx] scalarValChecks (fees G_zb one a.degree) q_G S N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] scalarValChecks (fees Z_zb one a.degree) q_Z S N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withConstantScalars q_G q_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb q_G q_Z r S N C u_D
    hN hm hr hD_rk hqG_nz hqZ_nz
    (shortFitsGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S N (var 0) hD_chk)
    hG_chk hZ_chk

/-- 2. Unit-scalar specialization taking only nonnegativity of the `G` and `Z` fee tables below `N`. -/
theorem shortFits_and_unitScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (r S N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortFitsGramChecks a_zb (fees I_zb one a.degree) S u_D r S N (var 0))
    (hG_nn : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      zle (ZT.ofNat zero) ((fees G_zb one a.degree).val (var 0) (Syn.shift (var 0)))))
    (hZ_nn : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      zle (ZT.ofNat zero) ((fees Z_zb one a.degree).val (var 0) (Syn.shift (var 0))))) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withConstantScalars scalarOne scalarOne
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S a.degree :=
  a.shortFits_and_constScalars_settled_at a_zb I_zb G_zb Z_zb scalarOne scalarOne r S N C u_D
    hN hm hr hD_rk scalarOne_nonzero scalarOne_nonzero hD_chk
    (scalarValChecks_one_of_nonneg (fees G_zb one a.degree) S N (var 0) hG_nn)
    (scalarValChecks_one_of_nonneg (fees Z_zb one a.degree) S N (var 0) hZ_nn)

/-- 3. Nonvanishing of `(a.withConstantScalars scalarOne scalarOne).q r` from `a.fullRankOf a.D`. -/
theorem unitScalars_q_nonzero (a : CorrectedGramData n) (r : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD_rk : Γ ⊢[PRAAx] a.fullRankOf a.D) :
    Γ ⊢[PRAAx] nonzero ((a.withConstantScalars scalarOne scalarOne).q r) :=
  a.constScalars_q_nonzero scalarOne scalarOne r hm hD_rk scalarOne_nonzero scalarOne_nonzero

/-- 4. All three factor `norms` for unit constant scalars from `strictRateTests` alone. -/
theorem unitScalars_norms_of_strict (a : CorrectedGramData n) (r D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hg_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.gammaArch)
    (hv_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.volumeArch)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r))) :
    Γ ⊢[PRAAx] (a.withConstantScalars scalarOne scalarOne).norms r
      (toGramRates b D (a.auxiliary r)) := by
  let fc := a.withConstantScalars scalarOne scalarOne
  have h1 := constList_norm_bound a.modulus scalarOne a.degree one one hm (le_refl one)
    scalarOne_bounded_one
  exact fc.norms_of_unit_bounds r D b hD hg_nonneg hv_nonneg
    (a.gramNormBound_of_strictRateTests_auto r W A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)) hm hh hr (toGramRates_positive b D (a.auxiliary r) hD)
      sep tests)
    h1 h1

/-- 5. Logarithmic bound on `(a.withConstantScalars scalarOne scalarOne).q r` from `strictRateTests` and `a.fullRankOf a.D`. -/
theorem unitScalars_log_of_strict (a : CorrectedGramData n) (r P D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hg_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.gammaArch)
    (hv_nonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.volumeArch)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Γ ⊢[PRAAx] a.fullRankOf a.D) :
    Γ ⊢[PRAAx] logBound ((a.withConstantScalars scalarOne scalarOne).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  (a.withConstantScalars scalarOne scalarOne).log_of_norms r P D b hm hD
    (a.unitScalars_q_nonzero r hm hD_rk)
    (a.unitScalars_norms_of_strict r D b W A_col B_col C_col D_col s_rem
      hm hh hr hD hg_nonneg hv_nonneg sep tests)

#print axioms shortFits_and_constScalars_settled_at
#print axioms shortFits_and_unitScalars_settled_at
#print axioms unitScalars_q_nonzero
#print axioms unitScalars_norms_of_strict
#print axioms unitScalars_log_of_strict

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
