import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.ShortLongSplitAndGraphBasisCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBalancedPlaceProfile
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitPlaceComparison
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotientNorm
import IPRADerivations.Foundations.BalancedSplitProfileBudgets

/-! # Balanced-profile, split-diagonal, and relative-norm certificates

Zero-`GRH` module at arbitrary arity `n` extending
`ShortLongSplitAndGraphBasisCertificates` with:
1. Balanced local profiles (`balancedProfileRow`, `balancedProfileChecks`),
   eliminating external profile witnesses `E_pf` and `hexp` via
   `RationalMonicBalancedPlaceProfile.profile_exponent_sum`.
2. Completely split diagonal comparisons (`splitDiagonalRow`,
   `splitDiagonalChecks`) via `RationalMonicSplitPlaceComparison.split_norm_valuation`.
3. Relative-norm lower bounds (`relativeLowerRow`, `relativeLowerChecks`) via
   `RationalMonicBasisTest.relative_lower`, plus a quotient-norm valuation bound
   (`quotient_norm_bound_at_prime`) via `RationalMonicDivisibility.quotient_norm`.

Structured into two namespaces matching Waves 25–48:
1. `LeanProofs.IPRA.Analysis.BalancedProfileAndSplitDiagonalCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.BalancedProfileAndSplitDiagonalCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.MonicNormPlaceAndRootProductCertificates
  (norm_place_budget_to_bound)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision (divide reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers (coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicBalancedPlaceProfile
  (positiveRamification profile profile_exponent_sum)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest
  (relative relative_lower)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicDivisibility
  (quotient quotient_norm)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPlaceBudget
  (degree exponent localBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPlaceIntegralCertificate
  (unitCertificate)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPlaceProfile
  (exponentSum profileCheck subst_exponentSum)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm
  (multiplicationMatrix norm subst_norm)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicSplitPlaceComparison
  (diagonalValuation nonzeroEntries splitComparisonBit split_norm_valuation)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (congr_value nonzero ratio value value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder (value_divide)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (rows)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (scalarValChecks scalarValRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.BalancedSplitProfileBudgets
  (zle_neg_mul_of_lower_trans zle_neg_mul_sub_of_eq)
open _root_.LeanProofs.IPRA.Foundations.MonicNormPlaceBudgets
  (zle_neg_mul_of_eq_and_le)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prime_two_local : Γ ⊢[PRAAx] prime (two : PTm n) := by
  have d := _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_dvd (Γ := Γ) (zero : PTm n)
  have e : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf
      (succ (succ (zero : PTm n))) ≐ two :=
    le_antisymm (Prf.andE₂ d) (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.two_le_lpf _)
  exact _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr e
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_prime _)

-- ============================================================================
-- Definitions: balanced-profile, split-diagonal, and relative-lower checks
-- ============================================================================

/-- Pointwise balanced local profile row for `norm F G m` (no external `E_pf`). -/
def balancedProfileRow (E_X : ZB) (B_bd : ZT 2)
    (p F G A A' C C' L_pl N_pl S_sc m N x : PTm n) : Fm PTm n :=
  unitCertificate p A A' m ⋏
  unitCertificate p C C' m ⋏
  (profileCheck (multiplicationMatrix F G m) A C p (profile L_pl N_pl) m ≐ one) ⋏
  (degree L_pl N_pl ≐ m) ⋏
  positiveRamification L_pl N_pl ⋏
  localBound L_pl N_pl S_sc (B_bd.subst ![p, x]) ⋏
  (lt p N ⟶ zle (B_bd.subst ![p, x] * ZT.ofNat m) (E_X.val p x)) ⋏
  (le N p ⟶ zle (B_bd.subst ![p, x] * ZT.ofNat m) (ZT.ofNat zero))

/-- Global prime-bounded check certifying `scalarValChecks E_X (norm F G m) S_sc N x`
via generated balanced local profiles. -/
def balancedProfileChecks (E_X : ZB) (B_bd : ZT 2)
    (A_f A'_f C_f C'_f L_f N_f : PTm 2)
    (F G S_sc m N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf
      (norm (Syn.shift F) (Syn.shift G) (Syn.shift m)))) ⟶
    prime (var 0) ⟶
    balancedProfileRow E_X B_bd (var 0) (Syn.shift F) (Syn.shift G)
      (inst2 A_f (var 0) (Syn.shift x)) (inst2 A'_f (var 0) (Syn.shift x))
      (inst2 C_f (var 0) (Syn.shift x)) (inst2 C'_f (var 0) (Syn.shift x))
      (inst2 L_f (var 0) (Syn.shift x)) (inst2 N_f (var 0) (Syn.shift x))
      (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x))

/-- Pointwise completely split diagonal comparison row for `norm F G m`. -/
def splitDiagonalRow (E_X : ZB) (p F G S_diag E_cmp S_sc m N x : PTm n) : Fm PTm n :=
  nonzeroEntries S_diag m ⋏
  nonzero (determinant E_cmp m) ⋏
  (splitComparisonBit p F G S_diag E_cmp m ≐ one) ⋏
  (lt p N ⟶ zle (-(ZT.ofNat S_sc * diagonalValuation p S_diag m)) (E_X.val p x)) ⋏
  (le N p ⟶ zle (-(ZT.ofNat S_sc * diagonalValuation p S_diag m)) (ZT.ofNat zero))

/-- Global prime-bounded check certifying `scalarValChecks E_X (norm F G m) S_sc N x`
via completely split diagonal tables. -/
def splitDiagonalChecks (E_X : ZB) (S_f E_f : PTm 2) (F G S_sc m N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf
      (norm (Syn.shift F) (Syn.shift G) (Syn.shift m)))) ⟶
    prime (var 0) ⟶
    splitDiagonalRow E_X (var 0) (Syn.shift F) (Syn.shift G)
      (inst2 S_f (var 0) (Syn.shift x)) (inst2 E_f (var 0) (Syn.shift x))
      (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x))

/-- Pointwise relative-norm lower-bound row for a scalar `V` in an extension of degree `d * m`. -/
def relativeLowerRow (E_X : ZB) (w_bd : ZT 2) (p F_ext G_ext d m S_sc N x : PTm n) : Fm PTm n :=
  coefficients p F_ext (d * m) ⋏
  _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients p
    (reciprocal (ratio p (w_bd.subst ![p, x]).pos (w_bd.subst ![p, x]).neg)) G_ext (d * m) ⋏
  (lt p N ⟶ zle (-(ZT.ofNat (S_sc * m) * w_bd.subst ![p, x])) (E_X.val p x)) ⋏
  (le N p ⟶ zle (-(ZT.ofNat (S_sc * m) * w_bd.subst ![p, x])) (ZT.ofNat zero))

/-- Global prime-bounded check certifying `scalarValChecks E_X V S_sc N x`
via `RationalMonicBasisTest.relative_lower`. -/
def relativeLowerChecks (E_X : ZB) (w_bd : ZT 2) (F_ext G_ext V d m S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf (Syn.shift V))) ⟶
    prime (var 0) ⟶
    relativeLowerRow E_X w_bd (var 0) (Syn.shift F_ext) (Syn.shift G_ext)
      (Syn.shift d) (Syn.shift m) (Syn.shift S_sc) (Syn.shift N) (Syn.shift x))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Derive a scaled valuation upper bound on `norm F G m` from a generated balanced profile. -/
theorem balanced_profile_to_bound (p F G A A' C C' L_pl N_pl S_sc m : PTm n) (B bound : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] unitCertificate p A A' m)
    (hc : Γ ⊢[PRAAx] unitCertificate p C C' m)
    (hpf : Γ ⊢[PRAAx] profileCheck (multiplicationMatrix F G m) A C p (profile L_pl N_pl) m ≐ one)
    (hdeg : Γ ⊢[PRAAx] degree L_pl N_pl ≐ m)
    (hpos : Γ ⊢[PRAAx] positiveRamification L_pl N_pl)
    (hs : Γ ⊢[PRAAx] localBound L_pl N_pl S_sc B)
    (hB : Γ ⊢[PRAAx] zle (B * ZT.ofNat m) bound) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm F G m))) bound := by
  have hexp0 := profile_exponent_sum L_pl N_pl hpos
  have hexp : Γ ⊢[PRAAx] ZT.eq (exponent L_pl N_pl) (exponentSum (profile L_pl N_pl) m) := by
    ipra_rw [hdeg] at hexp0 using [ZT.eq, subst_exponentSum]
    exact hexp0
  exact norm_place_budget_to_bound p F G A A' C C' (profile L_pl N_pl) L_pl N_pl S_sc m B bound
    hp ha hc hpf hdeg hexp hs hB

/-- 2. Convert `balancedProfileRow` into `scalarValRow E_X p (norm F G m) S_sc N x`. -/
theorem balancedProfileRow_to_scalarValRow (E_X : ZB) (B_bd : ZT 2)
    (p F G A A' C C' L_pl N_pl S_sc m N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] balancedProfileRow E_X B_bd p F G A A' C C' L_pl N_pl S_sc m N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p (norm F G m) S_sc N x := by
  have ha := row.andE₁
  have hc := row.andE₂.andE₁
  have hpf := row.andE₂.andE₂.andE₁
  have hdeg := row.andE₂.andE₂.andE₂.andE₁
  have hpos := row.andE₂.andE₂.andE₂.andE₂.andE₁
  have hs := row.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hlt := row.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hge := row.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI
    (.impI (balanced_profile_to_bound p F G A A' C C' L_pl N_pl S_sc m
      (B_bd.subst ![p, x]) (E_X.val p x)
      hp.wk ha.wk hc.wk hpf.wk hdeg.wk hpos.wk hs.wk (hlt.wk.impE Prf.hyp0)))
    (.impI (balanced_profile_to_bound p F G A A' C C' L_pl N_pl S_sc m
      (B_bd.subst ![p, x]) (ZT.ofNat zero)
      hp.wk ha.wk hc.wk hpf.wk hdeg.wk hpos.wk hs.wk (hge.wk.impE Prf.hyp0)))

/-- 3. Convert `balancedProfileChecks` into `scalarValChecks E_X (norm F G m) S_sc N x`. -/
theorem balancedProfileChecks_to_scalarValChecks (E_X : ZB) (B_bd : ZT 2)
    (A_f A'_f C_f C'_f L_f N_f : PTm 2)
    (F G S_sc m N x : PTm n)
    (src : Γ ⊢[PRAAx] balancedProfileChecks E_X B_bd A_f A'_f C_f C'_f L_f N_f F G S_sc m N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (norm F G m) S_sc N x := by
  unfold scalarValChecks
  rw [show Syn.shift (norm F G m) = norm (Syn.shift F) (Syn.shift G) (Syn.shift m) by
    simp only [Syn.shift, subst_norm]]
  ipra_enter [hlt, hp]
  exact balancedProfileRow_to_scalarValRow E_X B_bd (var 0)
    (Syn.shift F) (Syn.shift G)
    (inst2 A_f (var 0) (Syn.shift x)) (inst2 A'_f (var 0) (Syn.shift x))
    (inst2 C_f (var 0) (Syn.shift x)) (inst2 C'_f (var 0) (Syn.shift x))
    (inst2 L_f (var 0) (Syn.shift x)) (inst2 N_f (var 0) (Syn.shift x))
    (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x)
    hp ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 4. Derive a scaled valuation upper bound on `norm F G m` from a completely split diagonal comparison. -/
theorem split_diagonal_to_bound (p F G S_diag E_cmp S_sc m : PTm n) (bound : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S_diag m)
    (he : Γ ⊢[PRAAx] nonzero (determinant E_cmp m))
    (hcmp : Γ ⊢[PRAAx] splitComparisonBit p F G S_diag E_cmp m ≐ one)
    (hle : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * diagonalValuation p S_diag m)) bound) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm F G m))) bound :=
  zle_neg_mul_of_eq_and_le S_sc _ _ bound
    (split_norm_valuation p F G S_diag E_cmp m hp hs he hcmp).andE₂ hle

/-- 5. Convert `splitDiagonalRow` into `scalarValRow E_X p (norm F G m) S_sc N x`. -/
theorem splitDiagonalRow_to_scalarValRow (E_X : ZB) (p F G S_diag E_cmp S_sc m N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] splitDiagonalRow E_X p F G S_diag E_cmp S_sc m N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p (norm F G m) S_sc N x := by
  have hs := row.andE₁
  have he := row.andE₂.andE₁
  have hcmp := row.andE₂.andE₂.andE₁
  have hlt := row.andE₂.andE₂.andE₂.andE₁
  have hge := row.andE₂.andE₂.andE₂.andE₂
  exact .andI
    (.impI (split_diagonal_to_bound p F G S_diag E_cmp S_sc m (E_X.val p x)
      hp.wk hs.wk he.wk hcmp.wk (hlt.wk.impE Prf.hyp0)))
    (.impI (split_diagonal_to_bound p F G S_diag E_cmp S_sc m (ZT.ofNat zero)
      hp.wk hs.wk he.wk hcmp.wk (hge.wk.impE Prf.hyp0)))

/-- 6. Convert `splitDiagonalChecks` into `scalarValChecks E_X (norm F G m) S_sc N x`. -/
theorem splitDiagonalChecks_to_scalarValChecks (E_X : ZB) (S_f E_f : PTm 2)
    (F G S_sc m N x : PTm n)
    (src : Γ ⊢[PRAAx] splitDiagonalChecks E_X S_f E_f F G S_sc m N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (norm F G m) S_sc N x := by
  unfold scalarValChecks
  rw [show Syn.shift (norm F G m) = norm (Syn.shift F) (Syn.shift G) (Syn.shift m) by
    simp only [Syn.shift, subst_norm]]
  ipra_enter [hlt, hp]
  exact splitDiagonalRow_to_scalarValRow E_X (var 0)
    (Syn.shift F) (Syn.shift G)
    (inst2 S_f (var 0) (Syn.shift x)) (inst2 E_f (var 0) (Syn.shift x))
    (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x)
    hp ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 7. Nonvanishing of `norm F G m` from a completely split diagonal comparison at `p = 2`. -/
theorem norm_nonzero_of_split_two (F G S_diag E_cmp m : PTm n)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S_diag m)
    (he : Γ ⊢[PRAAx] nonzero (determinant E_cmp m))
    (hcmp : Γ ⊢[PRAAx] splitComparisonBit two F G S_diag E_cmp m ≐ one) :
    Γ ⊢[PRAAx] nonzero (norm F G m) :=
  (split_norm_valuation two F G S_diag E_cmp m prime_two_local hs he hcmp).andE₁

/-- 8. Derive a scaled valuation upper bound on `V` from `RationalMonicBasisTest.relative_lower`. -/
theorem relative_lower_to_bound (p F_ext G_ext V d m S_sc : PTm n) (w bound : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one d)
    (hrel : Γ ⊢[PRAAx] relative (norm (rows F_ext (d * m)) (rows G_ext (d * m)) (d * m)) V d)
    (hf : Γ ⊢[PRAAx] coefficients p F_ext (d * m))
    (hg : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients p
      (reciprocal (ratio p w.pos w.neg)) G_ext (d * m))
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * w)) bound) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p V)) bound := by
  have rv := value_ratio p w.pos w.neg hp
  have low := relative_lower hp hm hd rv.andE₁ hrel hf hg
  have low' : Γ ⊢[PRAAx] zle (ZT.ofNat m * w) (value p V) := by
    have heq : ZT.toZ Γ (ZT.ofNat m * value p (ratio p w.pos w.neg)) = ZT.toZ Γ (ZT.ofNat m * w) := by
      rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq rv.andE₂]
    exact IntOrder.zle_congr heq rfl low
  exact zle_neg_mul_of_lower_trans S_sc m w (value p V) bound low' hB

/-- 9. Convert `relativeLowerRow` into `scalarValRow E_X p V S_sc N x`. -/
theorem relativeLowerRow_to_scalarValRow (E_X : ZB) (w_bd : ZT 2)
    (p F_ext G_ext V d m S_sc N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one d)
    (hrel : Γ ⊢[PRAAx] relative (norm (rows F_ext (d * m)) (rows G_ext (d * m)) (d * m)) V d)
    (row : Γ ⊢[PRAAx] relativeLowerRow E_X w_bd p F_ext G_ext d m S_sc N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p V S_sc N x := by
  have hf := row.andE₁
  have hg := row.andE₂.andE₁
  have hlt := row.andE₂.andE₂.andE₁
  have hge := row.andE₂.andE₂.andE₂
  exact .andI
    (.impI (relative_lower_to_bound p F_ext G_ext V d m S_sc
      (w_bd.subst ![p, x]) (E_X.val p x)
      hp.wk hm.wk hd.wk hrel.wk hf.wk hg.wk (hlt.wk.impE Prf.hyp0)))
    (.impI (relative_lower_to_bound p F_ext G_ext V d m S_sc
      (w_bd.subst ![p, x]) (ZT.ofNat zero)
      hp.wk hm.wk hd.wk hrel.wk hf.wk hg.wk (hge.wk.impE Prf.hyp0)))

/-- 10. Convert `relativeLowerChecks` into `scalarValChecks E_X V S_sc N x`. -/
theorem relativeLowerChecks_to_scalarValChecks (E_X : ZB) (w_bd : ZT 2)
    (F_ext G_ext V d m S_sc N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one d)
    (hrel : Γ ⊢[PRAAx] relative (norm (rows F_ext (d * m)) (rows G_ext (d * m)) (d * m)) V d)
    (src : Γ ⊢[PRAAx] relativeLowerChecks E_X w_bd F_ext G_ext V d m S_sc N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X V S_sc N x := by
  unfold scalarValChecks
  ipra_enter [hlt, hp] with [hm, hd, hrel]
  exact relativeLowerRow_to_scalarValRow E_X w_bd (var 0)
    (Syn.shift F_ext) (Syn.shift G_ext) (Syn.shift V)
    (Syn.shift d) (Syn.shift m) (Syn.shift S_sc) (Syn.shift N) (Syn.shift x)
    hp hm hd hrel ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 11. Bound the negated scaled valuation of a monic quotient norm via `quotient_norm`. -/
theorem quotient_norm_bound_at_prime (p F A B m S_sc : PTm n) (bound : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero)
    (hnA : Γ ⊢[PRAAx] nonzero (norm F A m))
    (hnB : Γ ⊢[PRAAx] nonzero (norm F B m))
    (hle : Γ ⊢[PRAAx] zle (ZT.ofNat S_sc * (value p (norm F B m) - value p (norm F A m))) bound) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm F (quotient F A B m) m))) bound := by
  have qn := quotient_norm hm len hf ha hb hnB
  have vd := value_divide p (norm F A m) (norm F B m) hp hnA hnB
  have cv := congr_value p _ _ hp vd.andE₁ qn
  have eq : Γ ⊢[PRAAx] ZT.eq (value p (norm F (quotient F A B m) m))
      (value p (norm F A m) - value p (norm F B m)) :=
    ZT.derive ((ZT.toZ_eq cv.andE₂).trans (ZT.toZ_eq vd.andE₂))
  exact zle_neg_mul_sub_of_eq S_sc _ _ _ bound eq hle

#print axioms balanced_profile_to_bound
#print axioms balancedProfileRow_to_scalarValRow
#print axioms balancedProfileChecks_to_scalarValChecks
#print axioms split_diagonal_to_bound
#print axioms splitDiagonalRow_to_scalarValRow
#print axioms splitDiagonalChecks_to_scalarValChecks
#print axioms norm_nonzero_of_split_two
#print axioms relative_lower_to_bound
#print axioms relativeLowerRow_to_scalarValRow
#print axioms relativeLowerChecks_to_scalarValChecks
#print axioms quotient_norm_bound_at_prime

end LeanProofs.IPRA.Analysis.BalancedProfileAndSplitDiagonalCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.BalancedProfileAndSplitDiagonalCertificates
  (balancedProfileChecks balancedProfileChecks_to_scalarValChecks
   relativeLowerChecks relativeLowerChecks_to_scalarValChecks
   splitDiagonalChecks splitDiagonalChecks_to_scalarValChecks)
open _root_.LeanProofs.IPRA.Analysis.BinaryAddressedTableCertificates
  (binaryAddressedGramChecks_to_scaledSplit)
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows binaryList)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest (relative)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (rows)
open _root_.LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates
  (scaledSplitGramChecks_to_columnShift)
open _root_.LeanProofs.IPRA.Analysis.ShortLongSplitAndGraphBasisCertificates
  (shortLongGramChecks_to_columnShift)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 12. Direct `nonzero` and `signedBounds` on `a.withMonicNormScalars` with balanced profiles. -/
theorem shortLong_and_balancedProfile_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (B_G_bd B_Z_bd : ZT 2)
    (A_G A'_G C_G C'_G L_G N_G_pl A_Z A'_Z C_Z C'_Z L_Z N_Z_pl : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (r S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S_sc u_D r S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] balancedProfileChecks (fees G_zb one a.degree) B_G_bd
      A_G A'_G C_G C'_G L_G N_G_pl F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] balancedProfileChecks (fees Z_zb one a.degree) B_Z_bd
      A_Z A'_Z C_Z C'_Z L_Z N_Z_pl F_Z G_Z S_sc d_Z_n N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n) r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S_sc N (var 0) hD_chk)
    (balancedProfileChecks_to_scalarValChecks (fees G_zb one a.degree) B_G_bd
      A_G A'_G C_G C'_G L_G N_G_pl F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (balancedProfileChecks_to_scalarValChecks (fees Z_zb one a.degree) B_Z_bd
      A_Z A'_Z C_Z C'_Z L_Z N_Z_pl F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

/-- 13. Direct `nonzero` and `signedBounds` on `a.withMonicNormScalars` with split diagonal tables. -/
theorem shortLong_and_splitDiagonal_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (S_G_f E_G_f S_Z_f E_Z_f : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (r S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S_sc u_D r S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] splitDiagonalChecks (fees G_zb one a.degree) S_G_f E_G_f F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] splitDiagonalChecks (fees Z_zb one a.degree) S_Z_f E_Z_f F_Z G_Z S_sc d_Z_n N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n) r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S_sc N (var 0) hD_chk)
    (splitDiagonalChecks_to_scalarValChecks (fees G_zb one a.degree) S_G_f E_G_f F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (splitDiagonalChecks_to_scalarValChecks (fees Z_zb one a.degree) S_Z_f E_Z_f F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

/-- 14. Direct `nonzero` and `signedBounds` on `a.withConstantScalars V_G V_Z` via relative norms. -/
theorem shortLong_and_relativeLower_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (w_G w_Z : ZT 2)
    (F_G G_G V_G d_G m_G F_Z G_Z V_Z d_Z m_Z : PTm 1)
    (r S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S_sc u_D r S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero V_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero V_Z)
    (hmG : Δ ⊢[PRAAx] le one m_G) (hdG : Δ ⊢[PRAAx] le one d_G)
    (hrelG : Δ ⊢[PRAAx] relative (norm (rows F_G (d_G * m_G)) (rows G_G (d_G * m_G)) (d_G * m_G)) V_G d_G)
    (hG_chk : Δ ⊢[PRAAx] relativeLowerChecks (fees G_zb one a.degree) w_G F_G G_G V_G d_G m_G S_sc N (var 0))
    (hmZ : Δ ⊢[PRAAx] le one m_Z) (hdZ : Δ ⊢[PRAAx] le one d_Z)
    (hrelZ : Δ ⊢[PRAAx] relative (norm (rows F_Z (d_Z * m_Z)) (rows G_Z (d_Z * m_Z)) (d_Z * m_Z)) V_Z d_Z)
    (hZ_chk : Δ ⊢[PRAAx] relativeLowerChecks (fees Z_zb one a.degree) w_Z F_Z G_Z V_Z d_Z m_Z S_sc N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withConstantScalars V_G V_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    V_G V_Z r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S_sc N (var 0) hD_chk)
    (relativeLowerChecks_to_scalarValChecks (fees G_zb one a.degree) w_G F_G G_G V_G d_G m_G S_sc N (var 0) hmG hdG hrelG hG_chk)
    (relativeLowerChecks_to_scalarValChecks (fees Z_zb one a.degree) w_Z F_Z G_Z V_Z d_Z m_Z S_sc N (var 0) hmZ hdZ hrelZ hZ_chk)

/-- 15. Joint `nonzero` and `signedBounds` for binary-addressed tables with balanced profiles. -/
theorem binaryAddressed_and_balancedProfile_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (B_G_bd B_Z_bd : ZT 2)
    (A_G A'_G C_G C'_G L_G N_G_pl A_Z A'_Z C_Z C'_Z L_Z N_Z_pl : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q f_aux g_G : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hiP : Δ ⊢[PRAAx] lt i_P d_P_fam) (hbinP : Δ ⊢[PRAAx] binaryList L_P (succ a.entryDegree))
    (hiQ : Δ ⊢[PRAAx] lt i_Q d_Q_fam) (hbinQ : Δ ⊢[PRAAx] binaryList L_Q (succ a.entryDegree))
    (hD_rk : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.binaryAddressedGramChecks a_zb (fees I_zb one a.degree) S_sc f_P f_Q
      E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G r d_out S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] balancedProfileChecks (fees G_zb one a.degree) B_G_bd
      A_G A'_G C_G C'_G L_G N_G_pl F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] balancedProfileChecks (fees Z_zb one a.degree) B_Z_bd
      A_Z A'_Z C_Z C'_Z L_Z N_Z_pl F_Z G_Z S_sc d_Z_n N (var 0)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let a' : CorrectedGramData 1 :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  let fm := a'.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n) r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (scaledSplitGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q f_aux g_G
      r a.modulus a.degree a'.left a'.right B_P B_Q G_aux m_G
      a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0) hm hr
      (binaryAddressedGramChecks_to_scaledSplit a_zb (fees I_zb one a.degree) S_sc
        u_D v_P v_Q f_aux g_G f_P f_Q r a.modulus a.degree
        E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d
        B_P B_Q G_aux m_G a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0)
        hr hiP hbinP hiQ hbinQ hD_chk))
    (balancedProfileChecks_to_scalarValChecks (fees G_zb one a.degree) B_G_bd
      A_G A'_G C_G C'_G L_G N_G_pl F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (balancedProfileChecks_to_scalarValChecks (fees Z_zb one a.degree) B_Z_bd
      A_Z A'_Z C_Z C'_Z L_Z N_Z_pl F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

/-- 16. Joint `nonzero` and `signedBounds` for binary-addressed tables with split diagonal tables. -/
theorem binaryAddressed_and_splitDiagonal_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (S_G_f E_G_f S_Z_f E_Z_f : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q f_aux g_G : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hiP : Δ ⊢[PRAAx] lt i_P d_P_fam) (hbinP : Δ ⊢[PRAAx] binaryList L_P (succ a.entryDegree))
    (hiQ : Δ ⊢[PRAAx] lt i_Q d_Q_fam) (hbinQ : Δ ⊢[PRAAx] binaryList L_Q (succ a.entryDegree))
    (hD_rk : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.binaryAddressedGramChecks a_zb (fees I_zb one a.degree) S_sc f_P f_Q
      E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G r d_out S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] splitDiagonalChecks (fees G_zb one a.degree) S_G_f E_G_f F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] splitDiagonalChecks (fees Z_zb one a.degree) S_Z_f E_Z_f F_Z G_Z S_sc d_Z_n N (var 0)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let a' : CorrectedGramData 1 :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  let fm := a'.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n) r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (scaledSplitGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q f_aux g_G
      r a.modulus a.degree a'.left a'.right B_P B_Q G_aux m_G
      a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0) hm hr
      (binaryAddressedGramChecks_to_scaledSplit a_zb (fees I_zb one a.degree) S_sc
        u_D v_P v_Q f_aux g_G f_P f_Q r a.modulus a.degree
        E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d
        B_P B_Q G_aux m_G a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0)
        hr hiP hbinP hiQ hbinQ hD_chk))
    (splitDiagonalChecks_to_scalarValChecks (fees G_zb one a.degree) S_G_f E_G_f F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (splitDiagonalChecks_to_scalarValChecks (fees Z_zb one a.degree) S_Z_f E_Z_f F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

/-- 17. Joint `nonzero` and `signedBounds` for scaled split-buffer tables with split diagonal tables. -/
theorem scaledSplit_and_splitDiagonal_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (S_G_f E_G_f S_Z_f E_Z_f : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q f_aux g_G : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.scaledSplitGramChecks a_zb (fees I_zb one a.degree) S_sc
      B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G r d_out S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] splitDiagonalChecks (fees G_zb one a.degree) S_G_f E_G_f F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] splitDiagonalChecks (fees Z_zb one a.degree) S_Z_f E_Z_f F_Z G_Z S_sc d_Z_n N (var 0)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n) r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (scaledSplitGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q f_aux g_G
      r a.modulus a.degree a.left a.right B_P B_Q G_aux m_G
      a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0) hm hr hD_chk)
    (splitDiagonalChecks_to_scalarValChecks (fees G_zb one a.degree) S_G_f E_G_f F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (splitDiagonalChecks_to_scalarValChecks (fees Z_zb one a.degree) S_Z_f E_Z_f F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

#print axioms shortLong_and_balancedProfile_settled_at
#print axioms shortLong_and_splitDiagonal_settled_at
#print axioms shortLong_and_relativeLower_settled_at
#print axioms binaryAddressed_and_balancedProfile_settled_at
#print axioms binaryAddressed_and_splitDiagonal_settled_at
#print axioms scaledSplit_and_splitDiagonal_settled_at

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
