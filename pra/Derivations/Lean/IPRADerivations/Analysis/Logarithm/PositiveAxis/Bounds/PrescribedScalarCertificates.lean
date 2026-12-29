import IPRADerivations.Foundations.PrescribedProductBudgets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.ShortColumnScanAndUnitScalarCertificates
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # Prescribed prime-power-product scalar certificates

Zero-`GRH` module at arbitrary arity `n` extending
`ShortColumnScanAndUnitScalarCertificates` by replacing arbitrary constant
scalars `(q_G, q_Z)` with prescribed prime-power-product scalars
`prescribed f_X x N`:
1. Eliminates `hqG_nz` / `hqZ_nz` unconditionally via `prescribed_nonzero`.
2. Reduces `bounded (embed (prescribed f_X x N)) A B` to the plain
   natural-number ratio inequality
   `B * product f_X.pos x N ≤ A * product f_X.neg x N` (`prescribedRatioCap`).
3. Reduces `scalarValChecks` to pure below-`N` valuation checks
   (`prescribedBelowChecks`), with automatic zero-check discharge for the
   exact negated fee profile `negFeeProfile E_X` at `S = one`.

Structured into two namespaces matching Waves 25–36:
1. `LeanProofs.IPRA.Analysis.PrescribedScalarCertificates` (10 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (5 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.PrescribedScalarCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (bounded_fraction_iff embed)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegerNormalization
  (normalize normalize_preserves_value)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero prescribed prescribed_at prescribed_nonzero prescribed_outside)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (constList constList_norm_bound constList_norm_eq constList_norm_nonzero
   scalarValChecks scalarValRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerProduct
  (positive product)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open _root_.LeanProofs.IPRA.Foundations.PrescribedProductBudgets
  (le_mul_comm_left le_unit_ratio_of_le zle_neg_mul_of_eq zle_neg_one_neg_self)
open _root_.LeanProofs.IPRA.Foundations.ShortColumnShiftBudgets
  (zle_mul_zero_eq_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Definitions
-- ============================================================================

/-- Valuation-floor check for a prescribed profile `f_X` strictly below cutoff `N`. -/
def prescribedBelowChecks (E_X : ZB) (f_X : ZT 2) (S N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (-(ZT.ofNat (Syn.shift S) * f_X.subst ![var 0, Syn.shift x]))
      (E_X.val (var 0) (Syn.shift x)))

/-- Negated signed fee profile `⟨E_X.neg, E_X.pos⟩` for exact scalar cancellation at `S = one`. -/
def negFeeProfile (E_X : ZB) : ZT 2 := ⟨E_X.neg, E_X.pos⟩

/-- Plain natural-number ratio bound certifying `bounded (embed (prescribed f_X x N)) A B`. -/
def prescribedRatioCap (f_X : ZT 2) (A B N x : PTm n) : Fm PTm n :=
  le (B * product f_X.pos x N) (A * product f_X.neg x N)

-- ============================================================================
-- Section 1: 10 core theorems
-- ============================================================================

/-- 1. Archimedean radius bound for `normalize (ZT.ofNat P) D` from `B * P ≤ A * D`. -/
theorem normalize_ofNat_bounded (P D A B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hcap : Γ ⊢[PRAAx] le (B * P) (A * D)) :
    Γ ⊢[PRAAx] bounded (embed (normalize (ZT.ofNat P) D)) A B := by
  have hiff := bounded_fraction_iff (q := normalize (ZT.ofNat P) D) (a := ZT.ofNat P)
    (D := D) (B := B) A hD hB (normalize_preserves_value (ZT.ofNat P) D hD)
  refine hiff.iffMpr ?_
  have hcongr : Γ ⊢[PRAAx] zabs (ZT.ofNat P) * B ≐ B * P :=
    (congrMul (zabs_ofNat P) (.eqRefl B)).eqTrans (mul_comm P B)
  exact le_congr hcongr.eqSymm (.eqRefl _) hcap

/-- 2. Archimedean radius bound for `prescribed f_X x N` from `prescribedRatioCap`. -/
theorem prescribed_bounded (f_X : ZT 2) (A B N x : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (hcap : Γ ⊢[PRAAx] prescribedRatioCap f_X A B N x) :
    Γ ⊢[PRAAx] bounded (embed (prescribed f_X x N)) A B :=
  normalize_ofNat_bounded (product f_X.pos x N) (product f_X.neg x N) A B
    (Order.zero_lt_of_eq_succ (Γ := Γ) (positive f_X.neg x N)) hB hcap

/-- 3. Unit-ball specialization for `prescribed f_X x N`. -/
theorem prescribed_bounded_one (f_X : ZT 2) (N x : PTm n)
    (hle : Γ ⊢[PRAAx] le (product f_X.pos x N) (product f_X.neg x N)) :
    Γ ⊢[PRAAx] bounded (embed (prescribed f_X x N)) one one :=
  prescribed_bounded f_X one one N x (le_refl one)
    (le_unit_ratio_of_le (product f_X.pos x N) (product f_X.neg x N) hle)

/-- 4. Norm equality for `constList (prescribed f_X x N) m`. -/
theorem prescribed_norm_eq (F : PTm n) (f_X : ZT 2) (x N m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rationalEq
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows
          (constList (prescribed f_X x N) m) m) m)
      (power (prescribed f_X x N) m) :=
  constList_norm_eq F (prescribed f_X x N) m hm

/-- 5. Unconditional nonvanishing of the constant-list norm for `prescribed f_X x N`. -/
theorem prescribed_norm_nonzero (F : PTm n) (f_X : ZT 2) (x N m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows
          (constList (prescribed f_X x N) m) m) m) :=
  constList_norm_nonzero F (prescribed f_X x N) m hm (prescribed_nonzero f_X x N)

/-- 6. Archimedean norm bound for `constList (prescribed f_X x N) m` from `prescribedRatioCap`. -/
theorem prescribed_norm_bound (F : PTm n) (f_X : ZT 2) (x N m A B : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B)
    (hcap : Γ ⊢[PRAAx] prescribedRatioCap f_X A B N x) :
    Γ ⊢[PRAAx] bounded
      (embed (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows
          (constList (prescribed f_X x N) m) m) m))
      (pw A m) (pw B m) :=
  constList_norm_bound F (prescribed f_X x N) m A B hm hB
    (prescribed_bounded f_X A B N x hB hcap)

/-- 7. Pointwise `scalarValRow` for `prescribed f_X x N` from the below-`N` inequality alone. -/
theorem prescribed_scalarValRow (E_X : ZB) (f_X : ZT 2) (p S N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hbelow : Γ ⊢[PRAAx] lt p N ⟶
      zle (-(ZT.ofNat S * f_X.subst ![p, x])) (E_X.val p x)) :
    Γ ⊢[PRAAx] scalarValRow E_X p (prescribed f_X x N) S N x := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact zle_neg_mul_of_eq S _ (f_X.subst ![p, x]) (E_X.val p x)
      (prescribed_at f_X x N hp.wk Prf.hyp0) (hbelow.wk.impE Prf.hyp0)
  · exact zle_mul_zero_eq_zero S _ (prescribed_outside f_X x N hp.wk Prf.hyp0)

/-- 8. Lift `prescribedBelowChecks` directly into full `scalarValChecks`. -/
theorem prescribed_scalarValChecks (E_X : ZB) (f_X : ZT 2) (S N x : PTm n)
    (hchk : Γ ⊢[PRAAx] prescribedBelowChecks E_X f_X S N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (prescribed f_X x N) S N x := by
  unfold scalarValChecks
  ipra_enter [_hlt, hp]
  exact prescribed_scalarValRow E_X f_X (var 0) (Syn.shift S) (Syn.shift N) (Syn.shift x) hp
    (.impI ((hchk.allOpen.wk.wk.wk.impE Prf.hyp0).impE hp.wk))

/-- 9. Automatic below-`N` check for `negFeeProfile E_X` at `S = one`. -/
theorem prescribed_exact_below (E_X : ZB) (N x : PTm n) :
    Γ ⊢[PRAAx] prescribedBelowChecks E_X (negFeeProfile E_X) one N x := by
  unfold prescribedBelowChecks
  ipra_enter [_hlt, _hp]
  have heq : (prime (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      ZT.eq ((negFeeProfile E_X).subst ![var 0, Syn.shift x])
        (-(E_X.val (var 0) (Syn.shift x))) := by
    apply ZT.derive
    rw [ZT.toZ_neg]
    simp only [negFeeProfile, ZB.val, ZT.subst, inst2, ZT.toZ]
    ring
  exact zle_neg_mul_of_eq one _ (-(E_X.val (var 0) (Syn.shift x)))
    (E_X.val (var 0) (Syn.shift x)) heq (zle_neg_one_neg_self _)

/-- 10. Automatic full `scalarValChecks` for `prescribed (negFeeProfile E_X) x N` at `S = one`. -/
theorem prescribed_exact_scalarValChecks (E_X : ZB) (N x : PTm n) :
    Γ ⊢[PRAAx] scalarValChecks E_X (prescribed (negFeeProfile E_X) x N) one N x :=
  prescribed_scalarValChecks E_X (negFeeProfile E_X) one N x (prescribed_exact_below E_X N x)

#print axioms normalize_ofNat_bounded
#print axioms prescribed_bounded
#print axioms prescribed_bounded_one
#print axioms prescribed_norm_eq
#print axioms prescribed_norm_nonzero
#print axioms prescribed_norm_bound
#print axioms prescribed_scalarValRow
#print axioms prescribed_scalarValChecks
#print axioms prescribed_exact_below
#print axioms prescribed_exact_scalarValChecks

end LeanProofs.IPRA.Analysis.PrescribedScalarCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` bridges (5 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates
  (negFeeProfile prescribedBelowChecks prescribedRatioCap
   prescribed_bounded prescribed_exact_below prescribed_scalarValChecks)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero prescribed prescribed_nonzero)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace `gamma` and `volume` with prescribed prime-power-product constant scalars. -/
def withPrescribedScalars (a : CorrectedGramData n) (f_G f_Z : ZT 2) (x N : PTm n) :
    CorrectedGramData n :=
  a.withConstantScalars (prescribed f_G x N) (prescribed f_Z x N)

/-- 1. Nonvanishing of `(a.withPrescribedScalars f_G f_Z x N).q r` from `a.fullRankOf a.D` alone. -/
theorem prescribedScalars_q_nonzero (a : CorrectedGramData n) (f_G f_Z : ZT 2)
    (x N r : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD_rk : Γ ⊢[PRAAx] a.fullRankOf a.D) :
    Γ ⊢[PRAAx] nonzero ((a.withPrescribedScalars f_G f_Z x N).q r) :=
  a.constScalars_q_nonzero (prescribed f_G x N) (prescribed f_Z x N) r hm hD_rk
    (prescribed_nonzero f_G x N) (prescribed_nonzero f_Z x N)

/-- 2. All three factor `norms` from `strictRateTests` and plain ratio inequalities. -/
theorem prescribedScalars_norms_of_strict (a : CorrectedGramData n) (f_G f_Z : ZT 2)
    (x N r D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen N x) :
    Γ ⊢[PRAAx] (a.withPrescribedScalars f_G f_Z x N).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  exact a.constScalars_norms_of_strict (prescribed f_G x N) (prescribed f_Z x N) r D b
    W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (prescribed_bounded f_G _ _ N x pos.andE₂.andE₂.andE₁ hG_cap)
    (prescribed_bounded f_Z _ _ N x pos.andE₂.andE₂.andE₂ hZ_cap)

/-- 3. Logarithmic bound on `(a.withPrescribedScalars f_G f_Z x N).q r`. -/
theorem prescribedScalars_log_of_strict (a : CorrectedGramData n) (f_G f_Z : ZT 2)
    (x N r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Γ ⊢[PRAAx] a.fullRankOf a.D)
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen N x) :
    Γ ⊢[PRAAx] logBound ((a.withPrescribedScalars f_G f_Z x N).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  (a.withPrescribedScalars f_G f_Z x N).log_of_norms r P D b hm hD
    (a.prescribedScalars_q_nonzero f_G f_Z x N r hm hD_rk)
    (a.prescribedScalars_norms_of_strict f_G f_Z x N r D b W A_col B_col C_col D_col s_rem
      hm hh hr hD sep tests hG_cap hZ_cap)

/-- 4. Joint `nonzero` and `signedBounds` from `shortFitsGramChecks` and below-`N` checks. -/
theorem shortFits_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2) (r S N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortFitsGramChecks a_zb (fees I_zb one a.degree) S u_D r S N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S a.degree :=
  a.shortFits_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (prescribed f_G (var 0) N) (prescribed f_Z (var 0) N) r S N C u_D
    hN hm hr hD_rk (prescribed_nonzero f_G (var 0) N) (prescribed_nonzero f_Z (var 0) N) hD_chk
    (prescribed_scalarValChecks (fees G_zb one a.degree) f_G S N (var 0) hG_chk)
    (prescribed_scalarValChecks (fees Z_zb one a.degree) f_Z S N (var 0) hZ_chk)

/-- 5. Exact-fee specialization at `S = one`: no scalar checks required at all. -/
theorem shortFits_and_exactPrescribed_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (r N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortFitsGramChecks a_zb (fees I_zb one a.degree) one u_D r one N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withPrescribedScalars (negFeeProfile (fees G_zb one a.degree))
      (negFeeProfile (fees Z_zb one a.degree)) (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend one) N C (var 0)) C (fc.q r) one a.degree :=
  a.shortFits_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb
    (negFeeProfile (fees G_zb one a.degree)) (negFeeProfile (fees Z_zb one a.degree))
    r one N C u_D hN hm hr hD_rk hD_chk
    (prescribed_exact_below (fees G_zb one a.degree) N (var 0))
    (prescribed_exact_below (fees Z_zb one a.degree) N (var 0))

#print axioms prescribedScalars_q_nonzero
#print axioms prescribedScalars_norms_of_strict
#print axioms prescribedScalars_log_of_strict
#print axioms shortFits_and_prescribedScalars_settled_at
#print axioms shortFits_and_exactPrescribed_settled_at

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
