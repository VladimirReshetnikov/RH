import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.MonicFamilyAndProductRatioScalarCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicArchimedeanBound
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPlaceBudget
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPlaceComparison
import IPRADerivations.Foundations.MonicNormPlaceBudgets

/-! # Monic-norm finite-place budget, comparison, and root-product certificates

Zero-`GRH` module at arbitrary arity `n` extending
`MonicFamilyAndProductRatioScalarCertificates` with direct certificates on
the literal monic multiplication norm `norm F G m`:
1. Finite-place budgets via `RationalMonicPlaceBudget.norm_place_budget`
   (`monicPlaceBudgetRow`, `monicPlaceBudgetChecks`).
2. Direct determinant and basis-change comparisons via
   `RationalMonicPlaceComparison.{norm_valuation_of_comparison,norm_valuation_of_basis_comparison}`
   (`monicComparisonRow`, `monicComparisonChecks`, `monicBasisComparisonRow`,
   `monicBasisComparisonChecks`).
3. Archimedean norm caps directly from characteristic root-product bounds
   (`GaussianCharacteristicDeterminantProduct.determinant_bound`,
   `RationalMonicScalarNorm.norm_embedding`), discharging `bounded (embed (norm F G m))`
   without manual scalar caps.

Structured into two namespaces matching Waves 25–45:
1. `LeanProofs.IPRA.Analysis.MonicNormPlaceAndRootProductCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.MonicNormPlaceAndRootProductCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicDeterminantProduct
  (rootProductBounds)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPlaceBudget
  (degree exponent localBound norm_place_budget)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPlaceComparison
  (basisComparisonBit comparisonBit norm_valuation_of_basis_comparison
   norm_valuation_of_comparison)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPlaceIntegralCertificate
  (unitCertificate unit_certificate_sound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPlaceProfile
  (determinant_profile_value exponentSum profileCheck)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm
  (embeddedMatrix multiplicationMatrix norm norm_embedding subst_norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero value)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding
  (determinant subst_determinant)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (scalarValChecks scalarValRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.MonicNormPlaceBudgets
  (zle_neg_mul_of_eq_and_le zle_of_mul_nat_le_and_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prime_two_local : Γ ⊢[PRAAx] prime (two : PTm n) := by
  have d := _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_dvd (Γ := Γ) (zero : PTm n)
  have e : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf
      (succ (succ (zero : PTm n))) ≐ two :=
    le_antisymm (Prf.andE₂ d) (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.two_le_lpf _)
  exact _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr e
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_prime _)

-- ============================================================================
-- Definitions: place-budget, direct comparison, and basis comparison checks
-- ============================================================================

/-- Pointwise finite-place budget certificate row for `norm F G m`. -/
def monicPlaceBudgetRow (E_X : ZB) (B_bd : ZT 2)
    (p F G A A' C C' E_pf L_pl N_pl S_sc m N x : PTm n) : Fm PTm n :=
  unitCertificate p A A' m ⋏
  unitCertificate p C C' m ⋏
  (profileCheck (multiplicationMatrix F G m) A C p E_pf m ≐ one) ⋏
  (degree L_pl N_pl ≐ m) ⋏
  ZT.eq (exponent L_pl N_pl) (exponentSum E_pf m) ⋏
  localBound L_pl N_pl S_sc (B_bd.subst ![p, x]) ⋏
  (lt p N ⟶ zle (B_bd.subst ![p, x] * ZT.ofNat m) (E_X.val p x)) ⋏
  (le N p ⟶ zle (B_bd.subst ![p, x] * ZT.ofNat m) (ZT.ofNat zero))

/-- Global prime-bounded check certifying `scalarValChecks E_X (norm F G m) S_sc N x`. -/
def monicPlaceBudgetChecks (E_X : ZB) (B_bd : ZT 2)
    (A_f A'_f C_f C'_f E_f L_f N_f : PTm 2)
    (F G S_sc m N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf
      (norm (Syn.shift F) (Syn.shift G) (Syn.shift m)))) ⟶
    prime (var 0) ⟶
    monicPlaceBudgetRow E_X B_bd (var 0) (Syn.shift F) (Syn.shift G)
      (inst2 A_f (var 0) (Syn.shift x)) (inst2 A'_f (var 0) (Syn.shift x))
      (inst2 C_f (var 0) (Syn.shift x)) (inst2 C'_f (var 0) (Syn.shift x))
      (inst2 E_f (var 0) (Syn.shift x)) (inst2 L_f (var 0) (Syn.shift x))
      (inst2 N_f (var 0) (Syn.shift x))
      (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x))

/-- Pointwise direct determinant comparison row for `norm F G m` against `B_cmp`. -/
def monicComparisonRow (E_X : ZB) (p F G B_cmp S_sc m N x : PTm n) : Fm PTm n :=
  nonzero (determinant B_cmp m) ⋏
  (comparisonBit p F G B_cmp m ≐ one) ⋏
  scalarValRow E_X p (determinant B_cmp m) S_sc N x

/-- Global prime-bounded check certifying `scalarValChecks E_X (norm F G m) S_sc N x`
via direct determinant comparison against `B_f p x`. -/
def monicComparisonChecks (E_X : ZB) (B_f : PTm 2) (F G S_sc m N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf
      (norm (Syn.shift F) (Syn.shift G) (Syn.shift m)))) ⟶
    prime (var 0) ⟶
    monicComparisonRow E_X (var 0) (Syn.shift F) (Syn.shift G)
      (inst2 B_f (var 0) (Syn.shift x))
      (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x))

/-- Pointwise basis-change determinant comparison row for `norm F G m` against `(D_cmp, E_cmp)`. -/
def monicBasisComparisonRow (E_X : ZB) (p F G D_cmp E_cmp S_sc m N x : PTm n) : Fm PTm n :=
  nonzero (determinant D_cmp m) ⋏
  nonzero (determinant E_cmp m) ⋏
  (basisComparisonBit p F G D_cmp E_cmp m ≐ one) ⋏
  scalarValRow E_X p (determinant D_cmp m) S_sc N x

/-- Global prime-bounded check certifying `scalarValChecks E_X (norm F G m) S_sc N x`
via basis-change comparison against `(D_f p x, E_f p x)`. -/
def monicBasisComparisonChecks (E_X : ZB) (D_f E_f : PTm 2) (F G S_sc m N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf
      (norm (Syn.shift F) (Syn.shift G) (Syn.shift m)))) ⟶
    prime (var 0) ⟶
    monicBasisComparisonRow E_X (var 0) (Syn.shift F) (Syn.shift G)
      (inst2 D_f (var 0) (Syn.shift x)) (inst2 E_f (var 0) (Syn.shift x))
      (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Derive `bounded (embed (norm F G m)) U V` directly from characteristic root-product bounds. -/
theorem norm_bounded_of_rootProductBounds (F G m U V K : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (ha : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m U V K) :
    Γ ⊢[PRAAx] bounded (embed (norm F G m)) U V := by
  have rootBound := _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicDeterminantProduct.determinant_bound
    _ _ _ _ _ hm hv ha
  exact bound_congr (norm_embedding F G m).eqSymm (.eqRefl _) (.eqRefl _) rootBound

/-- 2. Nonvanishing of `norm F G m` from unit certificates and a profile check at a prime `p`. -/
theorem norm_nonzero_of_unit_profile (p F G A A' C C' E_pf m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] unitCertificate p A A' m)
    (hc : Γ ⊢[PRAAx] unitCertificate p C C' m)
    (hpf : Γ ⊢[PRAAx] profileCheck (multiplicationMatrix F G m) A C p E_pf m ≐ one) :
    Γ ⊢[PRAAx] nonzero (norm F G m) :=
  (determinant_profile_value _ _ _ _ _ _ hp
    (unit_certificate_sound _ _ _ _ hp ha)
    (unit_certificate_sound _ _ _ _ hp hc) hpf).andE₁

/-- 3. Nonvanishing of `norm F G m` from unit certificates and a profile check at `p = 2`. -/
theorem norm_nonzero_of_unit_profile_two (F G A A' C C' E_pf m : PTm n)
    (ha : Γ ⊢[PRAAx] unitCertificate two A A' m)
    (hc : Γ ⊢[PRAAx] unitCertificate two C C' m)
    (hpf : Γ ⊢[PRAAx] profileCheck (multiplicationMatrix F G m) A C two E_pf m ≐ one) :
    Γ ⊢[PRAAx] nonzero (norm F G m) :=
  norm_nonzero_of_unit_profile two F G A A' C C' E_pf m prime_two_local ha hc hpf

/-- 4. Combine `norm_place_budget` with a target upper bound on `B * m`. -/
theorem norm_place_budget_to_bound (p F G A A' C C' E_pf L_pl N_pl S_sc m : PTm n) (B bound : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] unitCertificate p A A' m)
    (hc : Γ ⊢[PRAAx] unitCertificate p C C' m)
    (hpf : Γ ⊢[PRAAx] profileCheck (multiplicationMatrix F G m) A C p E_pf m ≐ one)
    (hdeg : Γ ⊢[PRAAx] degree L_pl N_pl ≐ m)
    (hexp : Γ ⊢[PRAAx] ZT.eq (exponent L_pl N_pl) (exponentSum E_pf m))
    (hs : Γ ⊢[PRAAx] localBound L_pl N_pl S_sc B)
    (hB : Γ ⊢[PRAAx] zle (B * ZT.ofNat m) bound) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm F G m))) bound :=
  zle_of_mul_nat_le_and_le m _ B bound
    (norm_place_budget F G A A' C C' p E_pf L_pl N_pl S_sc m B hp ha hc hpf hdeg hexp hs) hB

/-- 5. Convert `monicPlaceBudgetRow` into `scalarValRow E_X p (norm F G m) S_sc N x`. -/
theorem monicPlaceBudgetRow_to_scalarValRow (E_X : ZB) (B_bd : ZT 2)
    (p F G A A' C C' E_pf L_pl N_pl S_sc m N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] monicPlaceBudgetRow E_X B_bd p F G A A' C C' E_pf L_pl N_pl S_sc m N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p (norm F G m) S_sc N x := by
  have ha := row.andE₁
  have hc := row.andE₂.andE₁
  have hpf := row.andE₂.andE₂.andE₁
  have hdeg := row.andE₂.andE₂.andE₂.andE₁
  have hexp := row.andE₂.andE₂.andE₂.andE₂.andE₁
  have hs := row.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hlt := row.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hge := row.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI
    (.impI (norm_place_budget_to_bound p F G A A' C C' E_pf L_pl N_pl S_sc m
      (B_bd.subst ![p, x]) (E_X.val p x)
      hp.wk ha.wk hc.wk hpf.wk hdeg.wk hexp.wk hs.wk (hlt.wk.impE Prf.hyp0)))
    (.impI (norm_place_budget_to_bound p F G A A' C C' E_pf L_pl N_pl S_sc m
      (B_bd.subst ![p, x]) (ZT.ofNat zero)
      hp.wk ha.wk hc.wk hpf.wk hdeg.wk hexp.wk hs.wk (hge.wk.impE Prf.hyp0)))

/-- 6. Convert `monicPlaceBudgetChecks` into `scalarValChecks E_X (norm F G m) S_sc N x`. -/
theorem monicPlaceBudgetChecks_to_scalarValChecks (E_X : ZB) (B_bd : ZT 2)
    (A_f A'_f C_f C'_f E_f L_f N_f : PTm 2)
    (F G S_sc m N x : PTm n)
    (src : Γ ⊢[PRAAx] monicPlaceBudgetChecks E_X B_bd A_f A'_f C_f C'_f E_f L_f N_f F G S_sc m N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (norm F G m) S_sc N x := by
  unfold scalarValChecks
  rw [show Syn.shift (norm F G m) = norm (Syn.shift F) (Syn.shift G) (Syn.shift m) by
    simp only [Syn.shift, subst_norm]]
  ipra_enter [hlt, hp]
  exact monicPlaceBudgetRow_to_scalarValRow E_X B_bd (var 0)
    (Syn.shift F) (Syn.shift G)
    (inst2 A_f (var 0) (Syn.shift x)) (inst2 A'_f (var 0) (Syn.shift x))
    (inst2 C_f (var 0) (Syn.shift x)) (inst2 C'_f (var 0) (Syn.shift x))
    (inst2 E_f (var 0) (Syn.shift x)) (inst2 L_f (var 0) (Syn.shift x))
    (inst2 N_f (var 0) (Syn.shift x))
    (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x)
    hp ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 7. Convert `monicComparisonRow` into `scalarValRow E_X p (norm F G m) S_sc N x`. -/
theorem monicComparisonRow_to_scalarValRow (E_X : ZB) (p F G B_cmp S_sc m N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] monicComparisonRow E_X p F G B_cmp S_sc m N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p (norm F G m) S_sc N x := by
  have hv := (norm_valuation_of_comparison p F G B_cmp m hp row.andE₁ row.andE₂.andE₁).andE₂
  have sr := row.andE₂.andE₂
  exact .andI
    (.impI (zle_neg_mul_of_eq_and_le S_sc _ _ (E_X.val p x) hv.wk (sr.andE₁.wk.impE Prf.hyp0)))
    (.impI (zle_neg_mul_of_eq_and_le S_sc _ _ (ZT.ofNat zero) hv.wk (sr.andE₂.wk.impE Prf.hyp0)))

/-- 8. Convert `monicComparisonChecks` into `scalarValChecks E_X (norm F G m) S_sc N x`. -/
theorem monicComparisonChecks_to_scalarValChecks (E_X : ZB) (B_f : PTm 2)
    (F G S_sc m N x : PTm n)
    (src : Γ ⊢[PRAAx] monicComparisonChecks E_X B_f F G S_sc m N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (norm F G m) S_sc N x := by
  unfold scalarValChecks
  rw [show Syn.shift (norm F G m) = norm (Syn.shift F) (Syn.shift G) (Syn.shift m) by
    simp only [Syn.shift, subst_norm]]
  ipra_enter [hlt, hp]
  exact monicComparisonRow_to_scalarValRow E_X (var 0)
    (Syn.shift F) (Syn.shift G) (inst2 B_f (var 0) (Syn.shift x))
    (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x)
    hp ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 9. Convert `monicBasisComparisonRow` into `scalarValRow E_X p (norm F G m) S_sc N x`. -/
theorem monicBasisComparisonRow_to_scalarValRow (E_X : ZB) (p F G D_cmp E_cmp S_sc m N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] monicBasisComparisonRow E_X p F G D_cmp E_cmp S_sc m N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p (norm F G m) S_sc N x := by
  have hv := (norm_valuation_of_basis_comparison p F G D_cmp E_cmp m hp
    row.andE₁ row.andE₂.andE₁ row.andE₂.andE₂.andE₁).andE₂
  have sr := row.andE₂.andE₂.andE₂
  exact .andI
    (.impI (zle_neg_mul_of_eq_and_le S_sc _ _ (E_X.val p x) hv.wk (sr.andE₁.wk.impE Prf.hyp0)))
    (.impI (zle_neg_mul_of_eq_and_le S_sc _ _ (ZT.ofNat zero) hv.wk (sr.andE₂.wk.impE Prf.hyp0)))

/-- 10. Convert `monicBasisComparisonChecks` into `scalarValChecks E_X (norm F G m) S_sc N x`. -/
theorem monicBasisComparisonChecks_to_scalarValChecks (E_X : ZB) (D_f E_f : PTm 2)
    (F G S_sc m N x : PTm n)
    (src : Γ ⊢[PRAAx] monicBasisComparisonChecks E_X D_f E_f F G S_sc m N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (norm F G m) S_sc N x := by
  unfold scalarValChecks
  rw [show Syn.shift (norm F G m) = norm (Syn.shift F) (Syn.shift G) (Syn.shift m) by
    simp only [Syn.shift, subst_norm]]
  ipra_enter [hlt, hp]
  exact monicBasisComparisonRow_to_scalarValRow E_X (var 0)
    (Syn.shift F) (Syn.shift G)
    (inst2 D_f (var 0) (Syn.shift x)) (inst2 E_f (var 0) (Syn.shift x))
    (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x)
    hp ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 11. Nonvanishing of `norm F G m` from a direct determinant comparison at `p = 2`. -/
theorem norm_nonzero_of_comparison_two (F G B_cmp m : PTm n)
    (hB : Γ ⊢[PRAAx] nonzero (determinant B_cmp m))
    (hcmp : Γ ⊢[PRAAx] comparisonBit two F G B_cmp m ≐ one) :
    Γ ⊢[PRAAx] nonzero (norm F G m) :=
  (norm_valuation_of_comparison two F G B_cmp m prime_two_local hB hcmp).andE₁

#print axioms norm_bounded_of_rootProductBounds
#print axioms norm_nonzero_of_unit_profile
#print axioms norm_nonzero_of_unit_profile_two
#print axioms norm_place_budget_to_bound
#print axioms monicPlaceBudgetRow_to_scalarValRow
#print axioms monicPlaceBudgetChecks_to_scalarValChecks
#print axioms monicComparisonRow_to_scalarValRow
#print axioms monicComparisonChecks_to_scalarValChecks
#print axioms monicBasisComparisonRow_to_scalarValRow
#print axioms monicBasisComparisonChecks_to_scalarValChecks
#print axioms norm_nonzero_of_comparison_two

end LeanProofs.IPRA.Analysis.MonicNormPlaceAndRootProductCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicDeterminantProduct
  (rootProductBounds)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.MonicNormPlaceAndRootProductCertificates
  (monicBasisComparisonChecks monicBasisComparisonChecks_to_scalarValChecks
   monicComparisonChecks monicComparisonChecks_to_scalarValChecks
   monicPlaceBudgetChecks monicPlaceBudgetChecks_to_scalarValChecks
   norm_bounded_of_rootProductBounds)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (embeddedMatrix norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace `gamma` and `volume` with direct monic multiplication norms. -/
def withMonicNormScalars (a : CorrectedGramData n)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm n) : CorrectedGramData n :=
  a.withConstantScalars (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)

/-- 12. Joint `nonzero` and `signedBounds` for scaled split-buffer tables with monic-norm
finite-place budget certificates. -/
theorem monicPlaceBudget_and_scaledSplit_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB)
    (B_G B_Z : ZT 2)
    (A_G A'_G C_G C'_G E_G L_G N_G A_Z A'_Z C_Z C'_Z E_Z L_Z N_Z : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q f_aux g_G_aux : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.scaledSplitGramChecks a_zb (fees I_zb one a.degree) S_sc
      B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G_aux r d_out S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] monicPlaceBudgetChecks (fees G_zb one a.degree) B_G
      A_G A'_G C_G C'_G E_G L_G N_G F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] monicPlaceBudgetChecks (fees Z_zb one a.degree) B_Z
      A_Z A'_Z C_Z C'_Z E_Z L_Z N_Z F_Z G_Z S_sc d_Z_n N (var 0)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (_root_.LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates.scaledSplitGramChecks_to_columnShift
      a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q f_aux g_G_aux
      r a.modulus a.degree a.left a.right B_P B_Q G_aux m_G
      a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0) hm hr hD_chk)
    (monicPlaceBudgetChecks_to_scalarValChecks (fees G_zb one a.degree) B_G
      A_G A'_G C_G C'_G E_G L_G N_G F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (monicPlaceBudgetChecks_to_scalarValChecks (fees Z_zb one a.degree) B_Z
      A_Z A'_Z C_Z C'_Z E_Z L_Z N_Z F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

/-- 13. Joint `nonzero` and `signedBounds` for scaled split-buffer tables with direct
determinant comparison certificates for monic-norm scalars. -/
theorem monicComparison_and_scaledSplit_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB)
    (B_G B_Z : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q f_aux g_G_aux : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.scaledSplitGramChecks a_zb (fees I_zb one a.degree) S_sc
      B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G_aux r d_out S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] monicComparisonChecks (fees G_zb one a.degree) B_G F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] monicComparisonChecks (fees Z_zb one a.degree) B_Z F_Z G_Z S_sc d_Z_n N (var 0)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (_root_.LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates.scaledSplitGramChecks_to_columnShift
      a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q f_aux g_G_aux
      r a.modulus a.degree a.left a.right B_P B_Q G_aux m_G
      a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0) hm hr hD_chk)
    (monicComparisonChecks_to_scalarValChecks (fees G_zb one a.degree) B_G F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (monicComparisonChecks_to_scalarValChecks (fees Z_zb one a.degree) B_Z F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

/-- 14. Joint `nonzero` and `signedBounds` for scaled split-buffer tables with basis-change
determinant comparison certificates for monic-norm scalars. -/
theorem monicBasisComparison_and_scaledSplit_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB)
    (D_G E_G D_Z E_Z : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q f_aux g_G_aux : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.scaledSplitGramChecks a_zb (fees I_zb one a.degree) S_sc
      B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G_aux r d_out S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] monicBasisComparisonChecks (fees G_zb one a.degree) D_G E_G F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] monicBasisComparisonChecks (fees Z_zb one a.degree) D_Z E_Z F_Z G_Z S_sc d_Z_n N (var 0)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (_root_.LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates.scaledSplitGramChecks_to_columnShift
      a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q f_aux g_G_aux
      r a.modulus a.degree a.left a.right B_P B_Q G_aux m_G
      a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0) hm hr hD_chk)
    (monicBasisComparisonChecks_to_scalarValChecks (fees G_zb one a.degree) D_G E_G F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (monicBasisComparisonChecks_to_scalarValChecks (fees Z_zb one a.degree) D_Z E_Z F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

/-- 15. All three factor `norms` for scaled split-buffer tables with monic-norm scalars,
discharged directly from characteristic root-product bounds. -/
theorem monicNormScaledSplit_norms_of_rootProducts (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out D : PTm n)
    (F_G G_G d_G_n K_G F_Z G_Z d_Z_n K_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hdZ : Γ ⊢[PRAAx] le one d_Z_n)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (haG : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_G G_G d_G_n) d_G_n
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen K_G)
    (haZ : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_Z G_Z d_Z_n) d_Z_n
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen K_Z) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (fm.auxiliary r)) := by
  let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
  have pos := toGramRates_positive b D (fm.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (fm.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (fm.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact fm.constScalars_norms_of_strict
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (norm_bounded_of_rootProductBounds F_G G_G d_G_n _ _ K_G hdG hVG haG)
    (norm_bounded_of_rootProductBounds F_Z G_Z d_Z_n _ _ K_Z hdZ hVZ haZ)

/-- 16. Logarithmic bound for scaled split-buffer tables with monic-norm scalars,
discharged directly from characteristic root-product bounds. -/
theorem monicNormScaledSplit_log_of_rootProducts (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out P D : PTm n)
    (F_G G_G d_G_n K_G F_Z G_Z d_Z_n K_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hdZ : Γ ⊢[PRAAx] le one d_Z_n)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (hqG_nz : Γ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Γ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hD_rk : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).D)
    (haG : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_G G_G d_G_n) d_G_n
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen K_G)
    (haZ : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_Z G_Z d_Z_n) d_Z_n
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen K_Z) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] logBound ((fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) := by
  let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
  have pos := toGramRates_positive b D (fm.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (fm.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (fm.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact fm.constScalars_log_of_strict
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hqG_nz hqZ_nz hD_rk
    (norm_bounded_of_rootProductBounds F_G G_G d_G_n _ _ K_G hdG hVG haG)
    (norm_bounded_of_rootProductBounds F_Z G_Z d_Z_n _ _ K_Z hdZ hVZ haZ)

/-- 17. Nonvanishing of `((withScaledSplitTables ...).withMonicNormScalars ...).q r`. -/
theorem monicNormScaledSplit_q_nonzero (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out : PTm n)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD_rk : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).D)
    (hqG_nz : Γ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Γ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] nonzero ((fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).q r) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).constScalars_q_nonzero
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n) r hm hD_rk hqG_nz hqZ_nz

#print axioms monicPlaceBudget_and_scaledSplit_settled_at
#print axioms monicComparison_and_scaledSplit_settled_at
#print axioms monicBasisComparison_and_scaledSplit_settled_at
#print axioms monicNormScaledSplit_norms_of_rootProducts
#print axioms monicNormScaledSplit_log_of_rootProducts
#print axioms monicNormScaledSplit_q_nonzero

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
