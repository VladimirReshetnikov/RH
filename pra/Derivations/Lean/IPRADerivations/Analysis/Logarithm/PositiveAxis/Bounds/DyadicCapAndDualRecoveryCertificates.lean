import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.ScaledFamilyAndQuotientCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicNormLower
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialChainRecovery
import IPRADerivations.Foundations.DyadicCapAndDualRecoveryBudgets

/-! # Dyadic factor-cap, polynomial dual recovery, and local norm lower-bound certificates

Zero-`GRH` module at arbitrary arity `n` extending
`ScaledFamilyAndQuotientCertificates` with:
1. Dyadically normalized family embedding caps and valuation transfer
   (`norm_fold_bounded_of_dyadic_and_power`, `norm_fold_bounded_of_dyadic_and_scalar`,
   `dyadic_cancel_val_bound`) via `RationalMonicFamilyProduct.{dyadic_bound,dyadic_cancel}`.
2. Local lower-bound certificates (`normLowerRow`, `normLowerChecks`,
   `normLower_to_bound`, `normLowerRow_to_scalarValRow`,
   `normLowerChecks_to_scalarValChecks`) via `RationalMonicBasisTest.lower`.
3. Polynomial dual and chain-recovery certificates (`dual_of_recovery`,
   `dual_of_padded_recovery`, `dual_of_chain_columns`, `dual_of_chain_slots`,
   `solution_dot_of_chain_columns`) via `RationalPolynomialSystem`.

Structured into two namespaces matching Waves 25–52:
1. `LeanProofs.IPRA.Analysis.DyadicCapAndDualRecoveryCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.DyadicCapAndDualRecoveryCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (constant)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal
  (bound_congr bounded_power bounded_product_one_left)
open _root_.LeanProofs.IPRA.Analysis.RationalChainVolume (Diagram)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalDyadicRounding (scalar)
open _root_.LeanProofs.IPRA.Analysis.RationalFullRankSolver (fullColumns)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (bounded_embed_iff embed embed_equal embed_multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers (coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (matEq matMul)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest (lower)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap (polynomial)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
  (dyadic_bound dyadic_cancel factorCaps fold packed positiveRatios shapes)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicResidues (image)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm subst_norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPaddedBasis (completed)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialDot (dot)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialDual (dual)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialSystem
  (recovers regular_of_chain_columns regular_of_chain_slots
   regular_of_padded_recovery regular_of_recovery
   dual_of_rank solution_dot solve system)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (congr_value nonzero ratio subst_nonzero value value_multiply value_power value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (product)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power power_embedding)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (rows subst_rows)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (scalarValChecks scalarValRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.DyadicCapAndDualRecoveryBudgets
  (zle_neg_mul_of_deg_lower_and_le)
open _root_.LeanProofs.IPRA.Foundations.ExactEmbeddingCapBudgets
  (mul_le_of_ratio_le_and_cross_le)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.ScaledFamilyAndQuotientBudgets
  (zle_neg_mul_of_add_nat_mul_bounds)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Definitions: local norm lower-bound checks
-- ============================================================================

/-- Pointwise local norm lower-bound row for `norm (rows F m) (rows G m) m`. -/
def normLowerRow (E_X : ZB) (w_bd : ZT 2) (p F G S_sc m N x : PTm n) : Fm PTm n :=
  coefficients p F m ⋏
  _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients p
    (reciprocal (ratio p (w_bd.subst ![p, x]).pos (w_bd.subst ![p, x]).neg)) G m ⋏
  (lt p N ⟶ zle (-(ZT.ofNat (S_sc * m) * w_bd.subst ![p, x])) (E_X.val p x)) ⋏
  (le N p ⟶ zle (-(ZT.ofNat (S_sc * m) * w_bd.subst ![p, x])) (ZT.ofNat zero))

/-- Global prime-bounded check certifying `scalarValChecks E_X (norm (rows F m) (rows G m) m) S_sc N x`
via `RationalMonicBasisTest.lower`. -/
def normLowerChecks (E_X : ZB) (w_bd : ZT 2) (F G S_sc m N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf
      (norm (rows (Syn.shift F) (Syn.shift m)) (rows (Syn.shift G) (Syn.shift m)) (Syn.shift m)))) ⟶
    prime (var 0) ⟶
    normLowerRow E_X w_bd (var 0) (Syn.shift F) (Syn.shift G)
      (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Bound `norm F (fold f F m N x) m` by `U / V` from dyadic factor caps
and a bound on `power (product (scalar a b) N x) m`. -/
theorem norm_fold_bounded_of_dyadic_and_power (F m N x U V : PTm n) (f a b : PTm 2)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hs : Γ ⊢[PRAAx] shapes f m N x)
    (pos : Γ ⊢[PRAAx] positiveRatios a b N x)
    (caps : Γ ⊢[PRAAx] factorCaps f a b F m N x)
    (hV : Γ ⊢[PRAAx] le one V)
    (hpow : Γ ⊢[PRAAx] bounded (embed (power (product (scalar a b) N x) m)) U V) :
    Γ ⊢[PRAAx] bounded (embed (norm F (fold f F m N x) m)) U V := by
  have hd := bound_congr (.eqRefl _) (pw_base_one m) (pw_base_one m)
    (dyadic_bound hm len hf hs pos caps)
  have hmul := bounded_product_one_left hV hd hpow
  have hmul' := bound_congr (embed_multiply _ _).eqSymm (by ipra_ring) (.eqRefl _) hmul
  have heq := embed_equal _ _ (dyadic_cancel hm len hf hs pos)
  exact bound_congr heq (.eqRefl _) (.eqRefl _) hmul'

/-- 2. Bound `norm F (fold f F m N x) m` by `U_tgt / V_tgt` from dyadic factor caps
and a bound on `product (scalar a b) N x`. -/
theorem norm_fold_bounded_of_dyadic_and_scalar (F m N x U_c V_c U_tgt V_tgt : PTm n) (f a b : PTm 2)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hs : Γ ⊢[PRAAx] shapes f m N x)
    (pos : Γ ⊢[PRAAx] positiveRatios a b N x)
    (caps : Γ ⊢[PRAAx] factorCaps f a b F m N x)
    (hVc : Γ ⊢[PRAAx] le one V_c)
    (hcap_c : Γ ⊢[PRAAx] bounded (embed (product (scalar a b) N x)) U_c V_c)
    (hVt : Γ ⊢[PRAAx] le one V_tgt)
    (hcross : Γ ⊢[PRAAx] le (pw U_c m * V_tgt) (U_tgt * pw V_c m)) :
    Γ ⊢[PRAAx] bounded (embed (norm F (fold f F m N x) m)) U_tgt V_tgt := by
  have hVm : Γ ⊢[PRAAx] le one (pw V_c m) := pw_one_le hVc m
  have hpow0 := bounded_power (embed (product (scalar a b) N x)) U_c V_c m hVc hcap_c
  have hpow := bound_congr (power_embedding (product (scalar a b) N x) m).eqSymm (.eqRefl _) (.eqRefl _) hpow0
  have hb := norm_fold_bounded_of_dyadic_and_power F m N x (pw U_c m) (pw V_c m) f a b
    hm len hf hs pos caps hVm hpow
  have h1 := (bounded_embed_iff _ (pw U_c m) hVm).iffMp hb
  exact (bounded_embed_iff _ U_tgt hVt).iffMpr
    (mul_le_of_ratio_le_and_cross_le (zabs (numeratorOf (norm F (fold f F m N x) m)))
      (pw U_c m) (pw V_c m) U_tgt V_tgt (denominatorOf (norm F (fold f F m N x) m)) hVm h1 hcross)

/-- 3. Transfer nonvanishing and a scaled valuation bound across `dyadic_cancel`. -/
theorem dyadic_cancel_val_bound (p F m N x S_sc : PTm n) (f a b : PTm 2) (B1 B2 B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hs : Γ ⊢[PRAAx] shapes f m N x) (pos : Γ ⊢[PRAAx] positiveRatios a b N x)
    (hn_pk : Γ ⊢[PRAAx] nonzero (norm F (rows (packed f (scalar a b) F m N x) m) m))
    (hn_c : Γ ⊢[PRAAx] nonzero (product (scalar a b) N x))
    (h1 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm F (rows (packed f (scalar a b) F m N x) m) m))) B1)
    (h2 : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * value p (product (scalar a b) N x))) B2)
    (hB : Γ ⊢[PRAAx] zle (B1 + B2) B) :
    Γ ⊢[PRAAx] nonzero (norm F (fold f F m N x) m) ⋏
      zle (-(ZT.ofNat S_sc * value p (norm F (fold f F m N x) m))) B := by
  let c := scalar a b
  have vp := value_power p (product c N x) m hp hn_c
  have vm := value_multiply p (norm F (rows (packed f c F m N x) m) m)
    (power (product c N x) m) hp hn_pk vp.andE₁
  have cv := congr_value p (norm F (fold f F m N x) m) _ hp vm.andE₁
    (RationalDivision.rationalEq_symm (dyadic_cancel hm len hf hs pos))
  have eq : Γ ⊢[PRAAx] ZT.eq (value p (norm F (fold f F m N x) m))
      (value p (norm F (rows (packed f c F m N x) m) m) + ZT.ofNat m * value p (product c N x)) :=
    ZT.derive (by
      rw [ZT.toZ_eq cv.andE₂, ZT.toZ_eq vm.andE₂, ZT.toZ_add, ZT.toZ_add,
        ZT.toZ_eq vp.andE₂, ZT.toZ_mul])
  exact .andI cv.andE₁ (zle_neg_mul_of_add_nat_mul_bounds S_sc m _ _ _ B1 B2 B eq h1 h2 hB)

/-- 4. Derive a scaled valuation upper bound on `norm (rows F m) (rows G m) m`
from `RationalMonicBasisTest.lower`. -/
theorem normLower_to_bound (p F G m S_sc : PTm n) (w B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) (rows G m) m))
    (hf : Γ ⊢[PRAAx] coefficients p F m)
    (hg : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients p
      (reciprocal (ratio p w.pos w.neg)) G m)
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * w)) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm (rows F m) (rows G m) m))) B := by
  have rv := value_ratio p w.pos w.neg hp
  have low := lower hp hm rv.andE₁ hn hf hg
  have low' : Γ ⊢[PRAAx] zle (ZT.ofNat m * w) (value p (norm (rows F m) (rows G m) m)) :=
    IntOrder.zle_congr (by rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq rv.andE₂]) rfl low
  exact zle_neg_mul_of_deg_lower_and_le S_sc m w _ B low' hB

/-- 5. Convert `normLowerRow` into `scalarValRow E_X p (norm (rows F m) (rows G m) m) S_sc N x`. -/
theorem normLowerRow_to_scalarValRow (E_X : ZB) (w_bd : ZT 2)
    (p F G S_sc m N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) (rows G m) m))
    (row : Γ ⊢[PRAAx] normLowerRow E_X w_bd p F G S_sc m N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p (norm (rows F m) (rows G m) m) S_sc N x := by
  have hf := row.andE₁
  have hg := row.andE₂.andE₁
  have hlt := row.andE₂.andE₂.andE₁
  have hge := row.andE₂.andE₂.andE₂
  exact .andI
    (.impI (normLower_to_bound p F G m S_sc (w_bd.subst ![p, x]) (E_X.val p x)
      hp.wk hm.wk hn.wk hf.wk hg.wk (hlt.wk.impE Prf.hyp0)))
    (.impI (normLower_to_bound p F G m S_sc (w_bd.subst ![p, x]) (ZT.ofNat zero)
      hp.wk hm.wk hn.wk hf.wk hg.wk (hge.wk.impE Prf.hyp0)))

/-- 6. Convert `normLowerChecks` into `scalarValChecks E_X (norm (rows F m) (rows G m) m) S_sc N x`. -/
theorem normLowerChecks_to_scalarValChecks (E_X : ZB) (w_bd : ZT 2)
    (F G S_sc m N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) (rows G m) m))
    (src : Γ ⊢[PRAAx] normLowerChecks E_X w_bd F G S_sc m N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (norm (rows F m) (rows G m) m) S_sc N x := by
  unfold scalarValChecks
  rw [show Syn.shift (norm (rows F m) (rows G m) m) =
      norm (rows (Syn.shift F) (Syn.shift m)) (rows (Syn.shift G) (Syn.shift m)) (Syn.shift m) by
    simp only [Syn.shift, subst_norm, subst_rows]]
  ipra_enter [hlt, hp] with [hm, hn] using [subst_nonzero, subst_norm, subst_rows]
  exact normLowerRow_to_scalarValRow E_X w_bd (var 0)
    (Syn.shift F) (Syn.shift G) (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x)
    hp hm hn ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 7. Construct a polynomial dual directly from full-column recovery. -/
theorem dual_of_recovery (F m Q d b k W V X : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] fullColumns V X k)
    (read : Γ ⊢[PRAAx] recovers F m Q d b k W V X) :
    Γ ⊢[PRAAx] dual (polynomial (rows F m) m) m (solve F m Q d b k) Q d b k :=
  dual_of_rank hm (regular_of_recovery h read)

/-- 8. Construct a polynomial dual directly from padded full-column recovery. -/
theorem dual_of_padded_recovery (F m Q d b k r W V X : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] fullColumns V X r)
    (read : Γ ⊢[PRAAx] recovers F m Q d b k W (completed V X r k) (X + k)) :
    Γ ⊢[PRAAx] dual (polynomial (rows F m) m) m (solve F m Q d b k) Q d b k :=
  dual_of_rank hm (regular_of_padded_recovery hr h read)

/-- 9. Construct a polynomial dual directly from restricted-chain column recovery. -/
theorem dual_of_chain_columns (X : Diagram) (k E q m x U W F e Q d b v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (h : Γ ⊢[PRAAx] X.tests k E q m x)
    (nz : Γ ⊢[PRAAx] RationalProductValues.regular X.D m x)
    (cols : Γ ⊢[PRAAx] fullColumns U k v)
    (read : Γ ⊢[PRAAx] recovers F e Q d b v W
      (matMul (X.lifted k E m x) U (X.T.dimAt zero m x) k v) (X.T.dimAt zero m x)) :
    Γ ⊢[PRAAx] dual (polynomial (rows F e) e) e (solve F e Q d b v) Q d b v :=
  dual_of_rank he (regular_of_chain_columns X h nz cols read)

/-- 10. Construct a polynomial dual directly from restricted-chain slot recovery. -/
theorem dual_of_chain_slots (X : Diagram) (k E q m x U W F e Q d b v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (h : Γ ⊢[PRAAx] X.tests k E q m x)
    (nz : Γ ⊢[PRAAx] RationalProductValues.regular X.D m x)
    (cols : Γ ⊢[PRAAx] fullColumns U k (v * e))
    (read : Γ ⊢[PRAAx] matEq
      (matMul (X.lifted k E m x) U (X.T.dimAt zero m x) k (v * e))
      (matMul W (system F e Q d b v) (X.T.dimAt zero m x) (b * succ d) (v * e))
      (X.T.dimAt zero m x) (v * e)) :
    Γ ⊢[PRAAx] dual (polynomial (rows F e) e) e (solve F e Q d b v) Q d b v :=
  dual_of_rank he (regular_of_chain_slots X h nz cols read)

/-- 11. Pointwise identity dot product from restricted-chain column recovery. -/
theorem solution_dot_of_chain_columns (X : Diagram) (k E q m x U W F e Q d b v a j : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (h : Γ ⊢[PRAAx] X.tests k E q m x)
    (nz : Γ ⊢[PRAAx] RationalProductValues.regular X.D m x)
    (cols : Γ ⊢[PRAAx] fullColumns U k v)
    (read : Γ ⊢[PRAAx] recovers F e Q d b v W
      (matMul (X.lifted k E m x) U (X.T.dimAt zero m x) k v) (X.T.dimAt zero m x))
    (ha : Γ ⊢[PRAAx] lt a v) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] image (rows F e) e (dot (solve F e Q d b v) Q d a j b) (d + d) ≐
      constant (GaussianRationalFiberVandermonde.delta a j) e :=
  solution_dot he (regular_of_chain_columns X h nz cols read) ha hj

#print axioms norm_fold_bounded_of_dyadic_and_power
#print axioms norm_fold_bounded_of_dyadic_and_scalar
#print axioms dyadic_cancel_val_bound
#print axioms normLower_to_bound
#print axioms normLowerRow_to_scalarValRow
#print axioms normLowerChecks_to_scalarValChecks
#print axioms dual_of_recovery
#print axioms dual_of_padded_recovery
#print axioms dual_of_chain_columns
#print axioms dual_of_chain_slots
#print axioms solution_dot_of_chain_columns

end LeanProofs.IPRA.Analysis.DyadicCapAndDualRecoveryCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.DyadicCapAndDualRecoveryCertificates
  (normLowerChecks normLowerChecks_to_scalarValChecks
   norm_fold_bounded_of_dyadic_and_power norm_fold_bounded_of_dyadic_and_scalar)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalDyadicRounding (scalar)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
  (factorCaps fold positiveRatios shapes)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (product)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (rows)
open _root_.LeanProofs.IPRA.Analysis.ShortLongSplitAndGraphBasisCertificates
  (shortLongGramChecks_to_columnShift)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 12. Direct `norms` on `a.withMonicNormScalars` for dyadically normalized folded families. -/
theorem direct_monicNorm_norms_of_dyadicFamily (a : CorrectedGramData n)
    (r D F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z : PTm n)
    (f_G_fam a_G_fam b_G_fam f_Z_fam a_Z_fam b_Z_fam : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hlenG : Γ ⊢[PRAAx] length F_G ≐ d_G_n)
    (hfG : Γ ⊢[PRAAx] rowShape F_G d_G_n zero) (hsG : Γ ⊢[PRAAx] shapes f_G_fam d_G_n N_G_fam x_G_fam)
    (hposG : Γ ⊢[PRAAx] positiveRatios a_G_fam b_G_fam N_G_fam x_G_fam)
    (hcapsG : Γ ⊢[PRAAx] factorCaps f_G_fam a_G_fam b_G_fam F_G d_G_n N_G_fam x_G_fam)
    (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hcap_cG : Γ ⊢[PRAAx] bounded (embed (product (scalar a_G_fam b_G_fam) N_G_fam x_G_fam)) U_G V_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G d_G_n))
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hposZ : Γ ⊢[PRAAx] positiveRatios a_Z_fam b_Z_fam N_Z_fam x_Z_fam)
    (hcapsZ : Γ ⊢[PRAAx] factorCaps f_Z_fam a_Z_fam b_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam)
    (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Γ ⊢[PRAAx] bounded (embed (product (scalar a_Z_fam b_Z_fam) N_Z_fam x_Z_fam)) U_Z V_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * pw V_Z d_Z_n)) :
    Γ ⊢[PRAAx] (a.withMonicNormScalars
      F_G (fold f_G_fam F_G d_G_n N_G_fam x_G_fam) d_G_n
      F_Z (fold f_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam) d_Z_n).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (norm F_G (fold f_G_fam F_G d_G_n N_G_fam x_G_fam) d_G_n)
    (norm F_Z (fold f_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam) d_Z_n)
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (norm_fold_bounded_of_dyadic_and_scalar F_G d_G_n N_G_fam x_G_fam U_G V_G _ _
      f_G_fam a_G_fam b_G_fam hdG hlenG hfG hsG hposG hcapsG hVG_in hcap_cG hVG hcrossG)
    (norm_fold_bounded_of_dyadic_and_scalar F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z _ _
      f_Z_fam a_Z_fam b_Z_fam hdZ hlenZ hfZ hsZ hposZ hcapsZ hVZ_in hcap_cZ hVZ hcrossZ)

/-- 13. Direct `logBound` on `a.withMonicNormScalars` for dyadically normalized folded families. -/
theorem direct_monicNorm_log_of_dyadicFamily (a : CorrectedGramData n)
    (r P D F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z : PTm n)
    (f_G_fam a_G_fam b_G_fam f_Z_fam a_Z_fam b_Z_fam : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Γ ⊢[PRAAx] nonzero (norm F_G (fold f_G_fam F_G d_G_n N_G_fam x_G_fam) d_G_n))
    (hqZ_nz : Γ ⊢[PRAAx] nonzero (norm F_Z (fold f_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam) d_Z_n))
    (hD_rk : Γ ⊢[PRAAx] a.fullRankOf a.D)
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hlenG : Γ ⊢[PRAAx] length F_G ≐ d_G_n)
    (hfG : Γ ⊢[PRAAx] rowShape F_G d_G_n zero) (hsG : Γ ⊢[PRAAx] shapes f_G_fam d_G_n N_G_fam x_G_fam)
    (hposG : Γ ⊢[PRAAx] positiveRatios a_G_fam b_G_fam N_G_fam x_G_fam)
    (hcapsG : Γ ⊢[PRAAx] factorCaps f_G_fam a_G_fam b_G_fam F_G d_G_n N_G_fam x_G_fam)
    (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hcap_cG : Γ ⊢[PRAAx] bounded (embed (product (scalar a_G_fam b_G_fam) N_G_fam x_G_fam)) U_G V_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G d_G_n))
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hposZ : Γ ⊢[PRAAx] positiveRatios a_Z_fam b_Z_fam N_Z_fam x_Z_fam)
    (hcapsZ : Γ ⊢[PRAAx] factorCaps f_Z_fam a_Z_fam b_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam)
    (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Γ ⊢[PRAAx] bounded (embed (product (scalar a_Z_fam b_Z_fam) N_Z_fam x_Z_fam)) U_Z V_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * pw V_Z d_Z_n)) :
    Γ ⊢[PRAAx] logBound ((a.withMonicNormScalars
      F_G (fold f_G_fam F_G d_G_n N_G_fam x_G_fam) d_G_n
      F_Z (fold f_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam) d_Z_n).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict
    (norm F_G (fold f_G_fam F_G d_G_n N_G_fam x_G_fam) d_G_n)
    (norm F_Z (fold f_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam) d_Z_n)
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hqG_nz hqZ_nz hD_rk
    (norm_fold_bounded_of_dyadic_and_scalar F_G d_G_n N_G_fam x_G_fam U_G V_G _ _
      f_G_fam a_G_fam b_G_fam hdG hlenG hfG hsG hposG hcapsG hVG_in hcap_cG hVG hcrossG)
    (norm_fold_bounded_of_dyadic_and_scalar F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z _ _
      f_Z_fam a_Z_fam b_Z_fam hdZ hlenZ hfZ hsZ hposZ hcapsZ hVZ_in hcap_cZ hVZ hcrossZ)

/-- 14. Direct `norms` on `a.withMonicNormScalars` for dyadic folded families with direct power bounds. -/
theorem direct_monicNorm_norms_of_dyadicPower (a : CorrectedGramData n)
    (r D F_G d_G_n N_G_fam x_G_fam F_Z d_Z_n N_Z_fam x_Z_fam : PTm n)
    (f_G_fam a_G_fam b_G_fam f_Z_fam a_Z_fam b_Z_fam : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hlenG : Γ ⊢[PRAAx] length F_G ≐ d_G_n)
    (hfG : Γ ⊢[PRAAx] rowShape F_G d_G_n zero) (hsG : Γ ⊢[PRAAx] shapes f_G_fam d_G_n N_G_fam x_G_fam)
    (hposG : Γ ⊢[PRAAx] positiveRatios a_G_fam b_G_fam N_G_fam x_G_fam)
    (hcapsG : Γ ⊢[PRAAx] factorCaps f_G_fam a_G_fam b_G_fam F_G d_G_n N_G_fam x_G_fam)
    (hpowG : Γ ⊢[PRAAx] bounded (embed (power (product (scalar a_G_fam b_G_fam) N_G_fam x_G_fam) d_G_n))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hposZ : Γ ⊢[PRAAx] positiveRatios a_Z_fam b_Z_fam N_Z_fam x_Z_fam)
    (hcapsZ : Γ ⊢[PRAAx] factorCaps f_Z_fam a_Z_fam b_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam)
    (hpowZ : Γ ⊢[PRAAx] bounded (embed (power (product (scalar a_Z_fam b_Z_fam) N_Z_fam x_Z_fam) d_Z_n))
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    Γ ⊢[PRAAx] (a.withMonicNormScalars
      F_G (fold f_G_fam F_G d_G_n N_G_fam x_G_fam) d_G_n
      F_Z (fold f_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam) d_Z_n).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (norm F_G (fold f_G_fam F_G d_G_n N_G_fam x_G_fam) d_G_n)
    (norm F_Z (fold f_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam) d_Z_n)
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (norm_fold_bounded_of_dyadic_and_power F_G d_G_n N_G_fam x_G_fam _ _
      f_G_fam a_G_fam b_G_fam hdG hlenG hfG hsG hposG hcapsG hVG hpowG)
    (norm_fold_bounded_of_dyadic_and_power F_Z d_Z_n N_Z_fam x_Z_fam _ _
      f_Z_fam a_Z_fam b_Z_fam hdZ hlenZ hfZ hsZ hposZ hcapsZ hVZ hpowZ)

/-- 15. Joint `nonzero` and `signedBounds` using `shortLongGramChecks` and `normLowerChecks`. -/
theorem shortLong_and_normLower_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (w_G w_Z : ZT 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (r S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S_sc u_D r S_sc N (var 0))
    (hdG : Δ ⊢[PRAAx] le one d_G_n) (hdZ : Δ ⊢[PRAAx] le one d_Z_n)
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm (rows F_G d_G_n) (rows G_G d_G_n) d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm (rows F_Z d_Z_n) (rows G_Z d_Z_n) d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] normLowerChecks (fees G_zb one a.degree) w_G F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] normLowerChecks (fees Z_zb one a.degree) w_Z F_Z G_Z S_sc d_Z_n N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withMonicNormScalars (rows F_G d_G_n) (rows G_G d_G_n) d_G_n
      (rows F_Z d_Z_n) (rows G_Z d_Z_n) d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm (rows F_G d_G_n) (rows G_G d_G_n) d_G_n)
    (norm (rows F_Z d_Z_n) (rows G_Z d_Z_n) d_Z_n)
    r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S_sc N (var 0) hD_chk)
    (normLowerChecks_to_scalarValChecks (fees G_zb one a.degree) w_G F_G G_G S_sc d_G_n N (var 0)
      hdG hqG_nz hG_chk)
    (normLowerChecks_to_scalarValChecks (fees Z_zb one a.degree) w_Z F_Z G_Z S_sc d_Z_n N (var 0)
      hdZ hqZ_nz hZ_chk)

/-- 16. All three factor `norms` for scaled split-buffer tables with dyadic folded families. -/
theorem monicNormScaledSplit_norms_of_dyadicFamily (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out D : PTm n)
    (F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z : PTm n)
    (f_G_fam a_G_fam b_G_fam f_Z_fam a_Z_fam b_Z_fam : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hlenG : Γ ⊢[PRAAx] length F_G ≐ d_G_n)
    (hfG : Γ ⊢[PRAAx] rowShape F_G d_G_n zero) (hsG : Γ ⊢[PRAAx] shapes f_G_fam d_G_n N_G_fam x_G_fam)
    (hposG : Γ ⊢[PRAAx] positiveRatios a_G_fam b_G_fam N_G_fam x_G_fam)
    (hcapsG : Γ ⊢[PRAAx] factorCaps f_G_fam a_G_fam b_G_fam F_G d_G_n N_G_fam x_G_fam)
    (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hcap_cG : Γ ⊢[PRAAx] bounded (embed (product (scalar a_G_fam b_G_fam) N_G_fam x_G_fam)) U_G V_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum *
        pw V_G d_G_n))
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hposZ : Γ ⊢[PRAAx] positiveRatios a_Z_fam b_Z_fam N_Z_fam x_Z_fam)
    (hcapsZ : Γ ⊢[PRAAx] factorCaps f_Z_fam a_Z_fam b_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam)
    (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Γ ⊢[PRAAx] bounded (embed (product (scalar a_Z_fam b_Z_fam) N_Z_fam x_Z_fam)) U_Z V_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum *
        pw V_Z d_Z_n)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withMonicNormScalars
      F_G (fold f_G_fam F_G d_G_n N_G_fam x_G_fam) d_G_n
      F_Z (fold f_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam) d_Z_n).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).direct_monicNorm_norms_of_dyadicFamily
    r D F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z
    f_G_fam a_G_fam b_G_fam f_Z_fam a_Z_fam b_Z_fam b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hdG hlenG hfG hsG hposG hcapsG hVG_in hcap_cG hcrossG
    hdZ hlenZ hfZ hsZ hposZ hcapsZ hVZ_in hcap_cZ hcrossZ

/-- 17. All three factor `norms` for binary-addressed tables with dyadic folded families. -/
theorem monicNormBinaryAddressed_norms_of_dyadicFamily (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G : PTm n)
    (f_aux : ZT 2) (x N r d_out D : PTm n)
    (F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z : PTm n)
    (f_G_fam a_G_fam b_G_fam f_Z_fam a_Z_fam b_Z_fam : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hlenG : Γ ⊢[PRAAx] length F_G ≐ d_G_n)
    (hfG : Γ ⊢[PRAAx] rowShape F_G d_G_n zero) (hsG : Γ ⊢[PRAAx] shapes f_G_fam d_G_n N_G_fam x_G_fam)
    (hposG : Γ ⊢[PRAAx] positiveRatios a_G_fam b_G_fam N_G_fam x_G_fam)
    (hcapsG : Γ ⊢[PRAAx] factorCaps f_G_fam a_G_fam b_G_fam F_G d_G_n N_G_fam x_G_fam)
    (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hcap_cG : Γ ⊢[PRAAx] bounded (embed (product (scalar a_G_fam b_G_fam) N_G_fam x_G_fam)) U_G V_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum * pw V_G d_G_n))
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hposZ : Γ ⊢[PRAAx] positiveRatios a_Z_fam b_Z_fam N_Z_fam x_Z_fam)
    (hcapsZ : Γ ⊢[PRAAx] factorCaps f_Z_fam a_Z_fam b_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam)
    (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Γ ⊢[PRAAx] bounded (embed (product (scalar a_Z_fam b_Z_fam) N_Z_fam x_Z_fam)) U_Z V_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum * pw V_Z d_Z_n)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withMonicNormScalars
      F_G (fold f_G_fam F_G d_G_n N_G_fam x_G_fam) d_G_n
      F_Z (fold f_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam) d_Z_n).norms r
      (toGramRates b D (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.monicNormScaledSplit_norms_of_dyadicFamily B_P B_Q G_aux m_G f_aux x N r d_out D
    F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z
    f_G_fam a_G_fam b_G_fam f_Z_fam a_Z_fam b_Z_fam b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hdG hlenG hfG hsG hposG hcapsG hVG_in hcap_cG hcrossG
    hdZ hlenZ hfZ hsZ hposZ hcapsZ hVZ_in hcap_cZ hcrossZ

#print axioms direct_monicNorm_norms_of_dyadicFamily
#print axioms direct_monicNorm_log_of_dyadicFamily
#print axioms direct_monicNorm_norms_of_dyadicPower
#print axioms shortLong_and_normLower_settled_at
#print axioms monicNormScaledSplit_norms_of_dyadicFamily
#print axioms monicNormBinaryAddressed_norms_of_dyadicFamily

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
