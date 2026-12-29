import IPRADerivations.Foundations.WeightedShiftAndConstantBudgets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.FactorizedFinitePlaceCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedGramPrice
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstant
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorExponent

/-! # Per-column weighted Gram certificates and direct rational-constant scalar factors

Zero-`GRH` module at arbitrary arity `n` extending `FactorizedFinitePlaceCertificates`
in two orthogonal directions:
1. Upgrades `gramProbe` to `weightedGramProbe` by adding the per-column weighted
   local certificate `RationalWeightedGramPrice.test` on the input polynomial
   tables `P, Q` (plus a pure column-shift specialization `columnShiftGramChecks`
   with no `V_D` index-bound table).
2. Replaces the general polynomial-row scalar factors `gamma, volume` with direct
   rational-constant lists `constList q m`, whose norm equals `power q m` —
   eliminating `rowPowerCap`, `fullRankOf`, and `scalarFactorChecks` on `G` and `Z`
   in favor of `nonzero q`, `bounded (embed q) A B`, and `scalarValChecks`.

Structured into two namespaces matching Waves 25–34:
1. `LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (5 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (correctedGain_active embeddingAmount embeddingBlend embeddingBlend_at
   embeddingBlend_fees_at_prime embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent total_divisor)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion
  (row_shape_at values values_lookup)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr bounded_power)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSyntheticCoefficientValues
  (singleton_evaluation)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalar_det_congr)
open _root_.LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr recode_eq)
open _root_.LeanProofs.IPRA.Analysis.PolynomialBisection (zle_congr)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (embed embed_eq_iff embed_equal scalarZero subst_embed)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators
  (outside positive total)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicConstant (basis_entry)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicConstantNorm
  (constantValues scalar_det_at_constant)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicGram
  (element neutral subst_element)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct (valuation)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm
  (embedded_matrix_matches_polynomial norm norm_embedding subst_norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialGram (gram)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (congr_value nonzero subst_nonzero value value_nonnegative_of_lt value_power)
open _root_.LeanProofs.IPRA.Analysis.RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding
  (power power_embedding)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows
  (cell_at ready shaped subst_rows)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGramPrice (bound test)
open _root_.LeanProofs.IPRA.Analysis.StrictReserveAndLocalBasisBounds
  (correctedElement subst_correctedElement)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (signedBounds signedCap)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection.Grid
  (scalarAt subst_scalarAt)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable
  (padding subst_table table)
open _root_.LeanProofs.IPRA.Foundations.FactorizedValuationBudgets
  (blended_valuation_net blended_valuation_zero)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate
  (entry sequence sequence_decode sequence_length subst_sequence)
open _root_.LeanProofs.IPRA.Foundations.ReserveClockAndExceptionBounds
  (lt_add_succ_of_le lt_add_succ_of_lt nonneg_zero_zt)
open _root_.LeanProofs.IPRA.Foundations.WeightedShiftAndConstantBudgets
  (lt_of_add_succ_le zle_neg_mul_nonpos zle_scale_neg_mul zle_scale_neg_mul_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prime_two_local : Γ ⊢[PRAAx] prime (two : PTm n) := by
  have d := _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_dvd (Γ := Γ) (zero : PTm n)
  have e : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf
      (succ (succ (zero : PTm n))) ≐ two :=
    le_antisymm (Prf.andE₂ d) (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.two_le_lpf _)
  exact _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr e
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_prime _)

-- ============================================================================
-- Part A: Per-column weighted Gram probes and column-shift checks
-- ============================================================================

/-- Basis, index-bound, or per-column weighted shift probe on the Gram factor `D`. -/
def weightedGramProbe (p r F m P Q h k d S v : PTm n) (u e : ZT n) : Fm PTm n :=
  gramException p F m P Q h k d e ⟶
    (_root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.test
      p F (element F m P Q h k d) m S e ⋎
     _root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.test
      p F (element F m P Q h k d) m S v e ⋎
     test p r F m P Q h k d S u e)

def weightedGramRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q h k d S v N x : PTm n) (u : ZT n) : Fm PTm n :=
  (lt p N ⟶ weightedGramProbe p r F m P Q h k d S v u (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ weightedGramProbe p r F m P Q h k d S v u (ZT.ofNat zero))

def weightedGramNetChecks (a E_I : ZB) (c : PTm 1) (V_D : PTm 2) (u_D : ZT 2)
    (r F m P Q h k d S N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d))) ⟶
    prime (var 0) ⟶
    weightedGramRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d)
      (Syn.shift S) (inst2 V_D (var 0) (Syn.shift x)) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x]))

/-- Pure per-column shift probe (no `V_D` index-bound table needed). -/
def columnShiftProbe (p r F m P Q h k d S : PTm n) (u e : ZT n) : Fm PTm n :=
  gramException p F m P Q h k d e ⟶ test p r F m P Q h k d S u e

def columnShiftRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q h k d S N x : PTm n) (u : ZT n) : Fm PTm n :=
  (lt p N ⟶ columnShiftProbe p r F m P Q h k d S u (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ columnShiftProbe p r F m P Q h k d S u (ZT.ofNat zero))

def columnShiftGramChecks (a E_I : ZB) (c : PTm 1) (u_D : ZT 2)
    (r F m P Q h k d S N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d))) ⟶
    prime (var 0) ⟶
    columnShiftRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d)
      (Syn.shift S) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Part B: Direct rational-constant scalar lists and prime-valuation checks
-- ============================================================================

def constBody : PTm 2 :=
  _root_.LeanProofs.IPRA.Analysis.RationalScalarDiagonal.entry
    (fstT (var 1)) (var 0 + one) (sndT (var 1))

/-- Length-`m` coefficient list encoding the constant rational `q` in the last slot. -/
def constList (q m : PTm n) : PTm n :=
  sequence constBody m (pairT q m)

ipra_subst constList [subst_sequence]

def scalarValRow (E_X : ZB) (p q S N x : PTm n) : Fm PTm n :=
  (lt p N ⟶ zle (-(ZT.ofNat S * value p q)) (E_X.val p x)) ⋏
  (le N p ⟶ zle (-(ZT.ofNat S * value p q)) (ZT.ofNat zero))

def scalarValChecks (E_X : ZB) (q S N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf (Syn.shift q))) ⟶
    prime (var 0) ⟶
    scalarValRow E_X (var 0) (Syn.shift q) (Syn.shift S) (Syn.shift N) (Syn.shift x))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Outside `total` and for nonnegative `e`, `weightedGramProbe` holds automatically. -/
theorem weightedGramProbe_automatic (p r F m P Q h k d S v : PTm n) (u e : ZT n)
    (good : Γ ⊢[PRAAx] neg (dvd p (total F m P Q h k d)))
    (nonneg : Γ ⊢[PRAAx] le e.neg e.pos) :
    Γ ⊢[PRAAx] weightedGramProbe p r F m P Q h k d S v u e := by
  refine .impI ?_
  ipra_cases Prf.hyp0 as [hd, hn] with [good.wk, nonneg.wk]
  · exact .botE _ (good.wk.impE hd)
  · exact le_lt_absurd _ nonneg.wk hn

/-- 2. Soundness of `weightedGramProbe` via basis test, index bound, or weighted column shift. -/
theorem weightedGramProbe_bound (p r F m P Q h k d S v : PTm n) (u e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (element F m P Q h k d) m))
    (tests : Γ ⊢[PRAAx] weightedGramProbe p r F m P Q h k d S v u e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * value p
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (element F m P Q h k d) m))) (ZT.ofNat m * e) := by
  have hshape := (ready (Γ := Γ) F m (gram P Q d h k)
    k (d + d) hm).andE₂.andE₂
  ipra_by_cases bad : gramException p F m P Q h k d e with *
  · ipra_cases (tests.impE bad) as [basic, rest] with [hp, hm, hr, hn, hshape]
    · exact _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.bound
        p F (element F m P Q h k d) m S e hp hm hshape hn basic
    · ipra_cases rest as [raised, shifted] with [hp, hm, hr, hn, hshape]
      · exact _root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.bound
          p F (element F m P Q h k d) m S v e hp hm hshape hn raised
      · exact bound p r F m P Q h k d S u e hp hm hr hn shifted
  · have good : (neg (gramException p F m P Q h k d e) :: Γ) ⊢[PRAAx]
        neg (dvd p (total F m P Q h k d)) :=
      .impI (bad.wk.impE (.orI₁ Prf.hyp0))
    have nonneg : (neg (gramException p F m P Q h k d e) :: Γ) ⊢[PRAAx]
        le e.neg e.pos :=
      (lt_or_le e.pos e.neg).orE (.botE _ (bad.wk.impE (.orI₂ Prf.hyp0))) Prf.hyp0
    have inp := outside p F m P Q h k d hp good
    have neut := neutral p F m P Q h k d hp hm inp.andE₁ inp.andE₂.andE₁ inp.andE₂.andE₂
    exact _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.bound
      p F (element F m P Q h k d) m S e hp hm hshape hn
      (.andI inp.andE₁ (.orI₁ (.andI nonneg neut)))

/-- 3. Pointwise weighted Gram valuation bound inside and outside cutoff `N`. -/
theorem weightedGramNet_at_prime (a E_I : ZB) (c : PTm 1)
    (p r F m P Q h k d S v N x : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (element F m P Q h k d) m))
    (tests : Γ ⊢[PRAAx]
      lt p (N + succ (total F m P Q h k d)) ⟶ prime p ⟶
        weightedGramRow a E_I c p r F m P Q h k d S v N x u) :
    Γ ⊢[PRAAx]
      (lt p N ⟶ zle (-(ZT.ofNat S * value p
        (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
          (element F m P Q h k d) m))) (ZT.ofNat m * gramNetExponent a E_I c p x)) ⋏
      (le N p ⟶ zle (-(ZT.ofNat S * value p
        (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
          (element F m P Q h k d) m))) (ZT.ofNat m * ZT.ofNat zero)) := by
  refine .andI (.impI ?_) (.impI ?_)
  · have hlt := lt_add_succ_of_lt (Γ := lt p N :: Γ) p N (total F m P Q h k d) Prf.hyp0
    have probe := ((tests.wk.impE hlt).impE hp.wk).andE₁.impE Prf.hyp0
    exact weightedGramProbe_bound p r F m P Q h k d S v u
      (gramNetExponent a E_I c p x) hp.wk hm.wk hr.wk hn.wk probe
  · have probe : (le N p :: Γ) ⊢[PRAAx]
        weightedGramProbe p r F m P Q h k d S v u (ZT.ofNat zero) := by
      ipra_by_cases hd : dvd p (total F m P Q h k d) with *
      · have hle := total_divisor p F m P Q h k d hp hd
        have hlt := lt_add_succ_of_le p N (total F m P Q h k d) hle
        exact ((tests.impE hlt).impE hp).andE₂.impE Prf.hyp0.wk
      · exact weightedGramProbe_automatic p r F m P Q h k d S v u (ZT.ofNat zero) hd nonneg_zero_zt
    exact weightedGramProbe_bound p r F m P Q h k d S v u (ZT.ofNat zero) hp.wk hm.wk hr.wk hn.wk probe

/-- 4. Lift a pure column-shift certificate into `weightedGramNetChecks` for any `V_D`. -/
theorem weightedGramNetChecks_of_columnShift (a E_I : ZB) (c : PTm 1)
    (V_D : PTm 2) (u_D : ZT 2) (r F m P Q h k d S N x : PTm n)
    (chk : Γ ⊢[PRAAx] columnShiftGramChecks a E_I c u_D r F m P Q h k d S N x) :
    Γ ⊢[PRAAx] weightedGramNetChecks a E_I c V_D u_D r F m P Q h k d S N x := by
  unfold weightedGramNetChecks
  refine .allI (.impI (.impI ?_))
  have row := (chk.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  exact .andI
    (.impI (.impI (.orI₂ (.orI₂ ((row.andE₁.wk.impE Prf.hyp0).wk.impE Prf.hyp0)))))
    (.impI (.impI (.orI₂ (.orI₂ ((row.andE₂.wk.impE Prf.hyp0).wk.impE Prf.hyp0)))))

/-- 5. Cell lookup into `rows (constList q m) m`. -/
theorem constList_cell (q m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList q m) m) i zero ≐
      _root_.LeanProofs.IPRA.Analysis.RationalScalarDiagonal.entry q (i + one) m := by
  refine (cell_at (constList q m) m i hi).eqTrans ?_
  refine (sequence_decode constBody (x := pairT q m) hi).eqTrans ?_
  ipra_congr (_root_.LeanProofs.IPRA.Analysis.RationalScalarDiagonal.entry
      (var 0) (var 1 + one) (var 2) : PTm 3)
    with [fst_pair q m, .eqRefl i, snd_pair q m]
    using [inst2, constBody, _root_.LeanProofs.IPRA.Analysis.RationalScalarDiagonal.subst_entry]

/-- 6. Evaluation profile of `rows (constList q m) m` matches `constantValues`. -/
theorem constList_evaluation (q m : PTm n) :
    Γ ⊢[PRAAx] constantValues
      (matrix (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList q m) m) m one)
      m (embed scalarZero) (embed q) := by
  unfold constantValues
  ipra_enter [hi]
    using [_root_.LeanProofs.IPRA.Analysis.RationalRowSpanGaussianEmbedding.subst_matrix,
      subst_rows, subst_constList, subst_embed]
  let q' := Syn.shift q
  let m' := Syn.shift m
  let G := _root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList q' m') m'
  let M := matrix G m' one
  have len := row_shape_at _ _ _ _
    (_root_.LeanProofs.IPRA.Analysis.RationalBivariateGaussianEmbedding.embedded_row_shape
      G m' zero) hi
  have first := (matrix_lookup G m' one _ zero hi (le_refl one)).eqTrans
    (_root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding.embed_congr
      (constList_cell _ _ _ hi))
  exact (values_lookup M m' (embed scalarZero) _ hi).eqTrans
    ((singleton_evaluation _ _ len).eqSymm.eqTrans
      ((recode_congr first).eqTrans
        ((recode_eq _ (_root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding.embed_canonical _)).eqTrans
          (basis_entry _ _ _))))

/-- 7. Norm of a direct constant list `constList q m` equals `power q m`. -/
theorem constList_norm_eq (F q m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rationalEq
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList q m) m) m)
      (power q m) := by
  let Fr := _root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m
  let Gr := _root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList q m) m
  have agreement := embedded_matrix_matches_polynomial Fr Gr m
    (.andI hm (.andI (shaped F m) (shaped (constList q m) m)))
  have left := (norm_embedding Fr Gr m).eqTrans (scalar_det_congr _ _ _ agreement)
  have form := scalar_det_at_constant (matrix Fr m one) (matrix Gr m one) m
    (embed scalarZero) (embed q) hm
    (_root_.LeanProofs.IPRA.Analysis.RationalBivariateGaussianEmbedding.embedded_row_shape Fr m zero)
    (_root_.LeanProofs.IPRA.Analysis.RationalBivariateGaussianEmbedding.embedded_row_shape Gr m zero)
    (constList_evaluation q m)
  exact (embed_eq_iff _ _).iffMp (left.eqTrans (form.eqTrans (power_embedding q m).eqSymm))

/-- 8. Nonvanishing of `norm (rows F m) (rows (constList q m) m) m` from `nonzero q`. -/
theorem constList_norm_nonzero (F q m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hq : Γ ⊢[PRAAx] nonzero q) :
    Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList q m) m) m) :=
  (congr_value (two : PTm n) _ _ prime_two_local
    (value_power (two : PTm n) q m prime_two_local hq).andE₁
    (constList_norm_eq F q m hm)).andE₁

/-- 9. Archimedean norm bound for `constList q m` directly from `bounded (embed q) A B`. -/
theorem constList_norm_bound (F q m A B : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B)
    (hb : Γ ⊢[PRAAx] bounded (embed q) A B) :
    Γ ⊢[PRAAx] bounded
      (embed (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList q m) m) m))
      (pw A m) (pw B m) := by
  have e := (embed_equal _ _ (constList_norm_eq F q m hm)).eqTrans (power_embedding q m)
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (bounded_power _ _ _ _ hB hb)

/-- 10. Pointwise valuation bound on `norm (rows F m) (rows (constList q m) m) m` from `scalarValRow`. -/
theorem constList_value_at_prime (E_X : ZB) (p F q m S N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hq : Γ ⊢[PRAAx] nonzero q)
    (tests : Γ ⊢[PRAAx]
      lt p (N + succ (denominatorOf q)) ⟶ prime p ⟶ scalarValRow E_X p q S N x) :
    Γ ⊢[PRAAx]
      (lt p N ⟶ zle (-(ZT.ofNat S * value p
        (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
          (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList q m) m) m)))
        (ZT.ofNat m * E_X.val p x)) ⋏
      (le N p ⟶ zle (-(ZT.ofNat S * value p
        (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
          (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList q m) m) m)))
        (ZT.ofNat m * ZT.ofNat zero)) := by
  have eq := constList_norm_eq F q m hm
  have pow := value_power p q m hp hq
  have val := congr_value p _ _ hp pow.andE₁ eq
  refine .andI (.impI ?_) (.impI ?_)
  · have hlt := lt_add_succ_of_lt (Γ := lt p N :: Γ) p N (denominatorOf q) Prf.hyp0
    have h0 := ((tests.wk.impE hlt).impE hp.wk).andE₁.impE Prf.hyp0
    have sc := zle_scale_neg_mul m S (value p q) (E_X.val p x) h0
    refine zle_congr ?_ rfl sc
    simp only [ZT.toZ_neg, ZT.toZ_mul]
    rw [ZT.toZ_eq val.andE₂.wk, ZT.toZ_eq pow.andE₂.wk, ZT.toZ_mul]
  · have h0 : (le N p :: Γ) ⊢[PRAAx] zle (-(ZT.ofNat S * value p q)) (ZT.ofNat zero) := by
      have hle_np : (le N p :: Γ) ⊢[PRAAx] le N p := Prf.hyp0
      ipra_cases (lt_or_le p (N + succ (denominatorOf q))) as [small, big] with [hp.wk, tests.wk, hle_np]
      · exact ((tests.wk.impE small).impE hp.wk).andE₂.impE hle_np
      · exact zle_neg_mul_nonpos S (value p q)
          (value_nonnegative_of_lt hp.wk (lt_of_add_succ_le (denominatorOf q) N p big))
    have sc := zle_scale_neg_mul_zero m S (value p q) h0
    refine zle_congr ?_ rfl sc
    simp only [ZT.toZ_neg, ZT.toZ_mul]
    rw [ZT.toZ_eq val.andE₂.wk, ZT.toZ_eq pow.andE₂.wk, ZT.toZ_mul]

/-- 11. Combine weighted Gram checks on `D` and direct scalar valuation checks on `q_G, q_Z`
into `signedBounds` for `D · (constList q_G m)^u · (constList q_Z m)`. -/
theorem weightedGram_and_constScalars_signedBounds (a I_zb G_zb Z_zb : ZB)
    (u_1 m_1 c_1 : PTm 1) (w V_D : PTm 2) (u_D : ZT 2)
    (r F m P Q h k d q_G q_Z S N C x : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hD_nz : Γ ⊢[PRAAx] nonzero
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (element F m P Q h k d) m))
    (hqG_nz : Γ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Γ ⊢[PRAAx] nonzero q_Z)
    (hD_chk : Γ ⊢[PRAAx] weightedGramNetChecks a (fees I_zb w m_1) c_1 V_D u_D
      r F m P Q h k d S N x)
    (hG_chk : Γ ⊢[PRAAx] scalarValChecks (fees G_zb w m_1) q_G S N x)
    (hZ_chk : Γ ⊢[PRAAx] scalarValChecks (fees Z_zb w m_1) q_Z S N x) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift u_1)) w m_1
    Γ ⊢[PRAAx] signedBounds (table (net a E_blend c_1) N C x) C
      (norm (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows F m)
        (correctedElement F m P Q h k d (constList q_G m) (constList q_Z m) (scalarAt u_1 x)) m)
      S m := by
  intro E_blend
  unfold signedBounds
  ipra_enter [hi, hp] with [hN, hm, hr, hD_nz, hqG_nz, hqZ_nz]
    using [subst_nonzero, subst_norm, subst_rows, subst_correctedElement, subst_element,
      subst_constList, subst_table, subst_scalarAt]
  let p := (var 0 : PTm (n + 1))
  let x' := Syn.shift x
  let N' := Syn.shift N
  let C' := Syn.shift C
  let m' := Syn.shift m
  let S' := Syn.shift S
  let u' := scalarAt u_1 x'
  have hG_nz := constList_norm_nonzero (Syn.shift F) (Syn.shift q_G) m' hm hqG_nz
  have hZ_nz := constList_norm_nonzero (Syn.shift F) (Syn.shift q_Z) m' hm hqZ_nz
  have bD := weightedGramNet_at_prime a (fees I_zb w m_1) c_1 p (Syn.shift r)
    (Syn.shift F) m' (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d)
    S' (inst2 V_D p x') N' x' (u_D.subst ![p, x'])
    hp hm hr hD_nz hD_chk.allOpen.wk.wk
  have bG := constList_value_at_prime (fees G_zb w m_1) p (Syn.shift F) (Syn.shift q_G) m' S' N' x'
    hp hm hqG_nz hG_chk.allOpen.wk.wk
  have bZ := constList_value_at_prime (fees Z_zb w m_1) p (Syn.shift F) (Syn.shift q_Z) m' S' N' x'
    hp hm hqZ_nz hZ_chk.allOpen.wk.wk
  have val := valuation p
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (Syn.shift F) m')
    (element (Syn.shift F) m' (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d))
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList (Syn.shift q_G) m') m')
    (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.rows (constList (Syn.shift q_Z) m') m')
    m' u' hp hm (sequence_length _ _ _) (shaped _ _)
    (ready _ _ (gram _ _ _ _ _) _ _ hm).andE₂.andE₂
    (shaped _ _) (shaped _ _) hD_nz hG_nz hZ_nz
  ipra_cases (lt_or_le p N') as [early, late] with [hi, hN, bD, bG, bZ, val]
  · have comb := blended_valuation_net S' m' u' _ _ _
      ((fees I_zb w m_1).val p x') ((fees G_zb w m_1).val p x')
      ((fees Z_zb w m_1).val p x') (ZT.ofNat (scalarAt c_1 x') * a.val p x')
      (bD.andE₁.impE early) (bG.andE₁.impE early) (bZ.andE₁.impE early)
    have hact := correctedGain_active a E_blend c_1 p N' C' x' early hN
    have hfee := embeddingBlend_fees_at_prime
      (Γ := lt p N' :: prime (var 0) :: lt (var 0) (subst (fun i => var i.succ) C) :: Γ.map Fm.shift)
      I_zb G_zb Z_zb u_1 m_1 w p x'
    have hbl := embeddingBlend_at
      (Γ := lt p N' :: prime (var 0) :: lt (var 0) (subst (fun i => var i.succ) C) :: Γ.map Fm.shift)
      (fees I_zb w m_1) (fees G_zb w m_1) (fees Z_zb w m_1) u_1 p x'
    refine zle_congr ?_ ?_ comb
    · simp only [ZT.toZ_neg, ZT.toZ_mul]
      exact congrArg (fun t => -(ZT.toZ _ (ZT.ofNat S') * t)) (ZT.toZ_eq val.andE₂).symm
    · have eq1 := ZT.toZ_eq hact
      have eq2 := ZT.toZ_eq hfee
      have eq3 := ZT.toZ_eq hbl
      simp only [embeddingAmount, ZT.toZ_sub, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat] at eq1 eq2 eq3 ⊢
      change _ = Groth.ι (IPRA.Q.mk _ m') * ZT.toZ _ (signedCap (table (net a E_blend c_1) N' C' x') p)
      rw [eq1]
      dsimp only [E_blend, u']
      rw [eq2, eq3]
  · have comb := blended_valuation_zero S' m' u' _ _ _
      (bD.andE₂.impE late) (bG.andE₂.impE late) (bZ.andE₂.impE late)
    have pad := padding (net a E_blend c_1) N' C' p x' hi late
    have zeroCap : (le N' p :: prime (var 0) :: lt (var 0) (subst (fun i => var i.succ) C) :: Γ.map Fm.shift) ⊢[PRAAx]
        ZT.eq (signedCap (table (net a E_blend c_1) N' C' x') p) (ZT.ofNat zero) := by
      apply ZT.derive
      unfold ZT.toZ
      rw [natEq pad.andE₁, natEq pad.andE₂]
      rfl
    refine zle_congr ?_ ?_ comb
    · simp only [ZT.toZ_neg, ZT.toZ_mul]
      exact congrArg (fun t => -(ZT.toZ _ (ZT.ofNat S') * t)) (ZT.toZ_eq val.andE₂).symm
    · rw [ZT.toZ_mul, ZT.toZ_mul]
      exact congrArg (_ * ·) (ZT.toZ_eq zeroCap).symm

#print axioms weightedGramProbe_automatic
#print axioms weightedGramProbe_bound
#print axioms weightedGramNet_at_prime
#print axioms weightedGramNetChecks_of_columnShift
#print axioms constList_cell
#print axioms constList_evaluation
#print axioms constList_norm_eq
#print axioms constList_norm_nonzero
#print axioms constList_norm_bound
#print axioms constList_value_at_prime
#print axioms weightedGram_and_constScalars_signedBounds

end LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` bridges (5 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct (valuation)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (ready shaped)
open _root_.LeanProofs.IPRA.Analysis.RowCoefficientNormsAndFullRank (rowFullRank_nonzero)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (constList constList_norm_bound constList_norm_nonzero scalarValChecks
   weightedGramNetChecks_of_columnShift weightedGram_and_constScalars_signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrice (at_variable)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prime_two_data : Γ ⊢[PRAAx] prime (two : PTm n) := by
  have d := _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_dvd (Γ := Γ) (zero : PTm n)
  have e : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf
      (succ (succ (zero : PTm n))) ≐ two :=
    le_antisymm (Prf.andE₂ d) (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.two_le_lpf _)
  exact _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr e
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_prime _)

/-- Replace `gamma` and `volume` with direct rational-constant lists `constList q_G a.degree` and `constList q_Z a.degree`. -/
def withConstantScalars (a : CorrectedGramData n) (q_G q_Z : PTm n) : CorrectedGramData n :=
  { a with gamma := constList q_G a.degree, volume := constList q_Z a.degree }

/-- Weighted per-column Gram finite-place certificate on `a.D`. -/
def weightedGramNetChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (V_D : PTm 2) (u_D : ZT 2) (r S N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates.weightedGramNetChecks
    a_zb E_I c V_D u_D r a.modulus a.degree a.left a.right a.rowCount a.columnCount
    a.entryDegree S N x

/-- Pure per-column shift certificate on `a.D` (no `V_D` index-bound table). -/
def columnShiftGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (u_D : ZT 2) (r S N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates.columnShiftGramChecks
    a_zb E_I c u_D r a.modulus a.degree a.left a.right a.rowCount a.columnCount
    a.entryDegree S N x

/-- 1. Nonvanishing of `(a.withConstantScalars q_G q_Z).q r` from `a.fullRankOf a.D`, `nonzero q_G`, `nonzero q_Z`. -/
theorem constScalars_q_nonzero (a : CorrectedGramData n) (q_G q_Z r : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD_rk : Γ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG : Γ ⊢[PRAAx] nonzero q_G)
    (hqZ : Γ ⊢[PRAAx] nonzero q_Z) :
    Γ ⊢[PRAAx] nonzero ((a.withConstantScalars q_G q_Z).q r) :=
  (valuation (two : PTm n) a.F a.D
    (a.withConstantScalars q_G q_Z).G (a.withConstantScalars q_G q_Z).Z
    a.degree (a.auxiliary r) prime_two_data hm
    (sequence_length _ _ _) (shaped _ _) (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _)
    (rowFullRank_nonzero a.F a.D a.degree hD_rk)
    (constList_norm_nonzero a.modulus q_G a.degree hm hqG)
    (constList_norm_nonzero a.modulus q_Z a.degree hm hqZ)).andE₁

/-- 2. All three factor `norms` for `a.withConstantScalars q_G q_Z` with no `rowPowerCap` or nonneg assumptions. -/
theorem constScalars_norms_of_strict (a : CorrectedGramData n) (q_G q_Z r D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG : Γ ⊢[PRAAx] bounded (embed q_G)
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hqZ : Γ ⊢[PRAAx] bounded (embed q_Z)
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    Γ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  exact .andI (a.gramNormBound_of_strictRateTests_auto r W A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)) hm hh hr pos sep tests)
    (.andI (constList_norm_bound a.modulus q_G a.degree _ _ hm pos.andE₂.andE₂.andE₁ hqG)
      (constList_norm_bound a.modulus q_Z a.degree _ _ hm pos.andE₂.andE₂.andE₂ hqZ))

/-- 3. Logarithmic bound on `(a.withConstantScalars q_G q_Z).q r` from `strictRateTests` and constant caps. -/
theorem constScalars_log_of_strict (a : CorrectedGramData n) (q_G q_Z r P D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Γ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Γ ⊢[PRAAx] nonzero q_Z)
    (hD_rk : Γ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_cap : Γ ⊢[PRAAx] bounded (embed q_G)
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hqZ_cap : Γ ⊢[PRAAx] bounded (embed q_Z)
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    Γ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  (a.withConstantScalars q_G q_Z).log_of_norms r P D b hm hD
    (a.constScalars_q_nonzero q_G q_Z r hm hD_rk hqG_nz hqZ_nz)
    (a.constScalars_norms_of_strict q_G q_Z r D b W A_col B_col C_col D_col s_rem
      hm hh hr hD sep tests hqG_cap hqZ_cap)

/-- 4. Joint `nonzero` and `signedBounds` from `weightedGramNetChecks` and direct `scalarValChecks`. -/
theorem weightedGram_and_constScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (q_G q_Z r S N C : PTm 1) (V_D : PTm 2) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hD_chk : Δ ⊢[PRAAx] a.weightedGramNetChecks a_zb (fees I_zb one a.degree) S V_D u_D r S N (var 0))
    (hG_chk : Δ ⊢[PRAAx] scalarValChecks (fees G_zb one a.degree) q_G S N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] scalarValChecks (fees Z_zb one a.degree) q_Z S N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withConstantScalars q_G q_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S a.degree := by
  refine .andI (a.constScalars_q_nonzero q_G q_Z r hm hD_rk hqG_nz hqZ_nz) ?_
  have h := weightedGram_and_constScalars_signedBounds a_zb I_zb G_zb Z_zb
    (a.auxiliary r) a.degree S one V_D u_D r
    a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree
    q_G q_Z S N C (var 0)
    hN hm hr (rowFullRank_nonzero a.F a.D a.degree hD_rk) hqG_nz hqZ_nz
    hD_chk hG_chk hZ_chk
  rw [at_variable] at h
  exact h

/-- 5. Joint `nonzero` and `signedBounds` from pure `columnShiftGramChecks` (no `V_D`). -/
theorem columnShiftGram_and_constScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (q_G q_Z r S N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hD_chk : Δ ⊢[PRAAx] a.columnShiftGramChecks a_zb (fees I_zb one a.degree) S u_D r S N (var 0))
    (hG_chk : Δ ⊢[PRAAx] scalarValChecks (fees G_zb one a.degree) q_G S N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] scalarValChecks (fees Z_zb one a.degree) q_Z S N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withConstantScalars q_G q_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S a.degree :=
  a.weightedGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb q_G q_Z r S N C zero u_D
    hN hm hr hD_rk hqG_nz hqZ_nz
    (weightedGramNetChecks_of_columnShift a_zb (fees I_zb one a.degree) S zero u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S N (var 0) hD_chk)
    hG_chk hZ_chk

#print axioms constScalars_q_nonzero
#print axioms constScalars_norms_of_strict
#print axioms constScalars_log_of_strict
#print axioms weightedGram_and_constScalars_settled_at
#print axioms columnShiftGram_and_constScalars_settled_at

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
