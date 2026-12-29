import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.ExactEmbeddingCapAndWeightedGramCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScaledFamily
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRestoredProduct
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalQuotientBudget
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedIteration
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicShiftDivisor
import IPRADerivations.Foundations.ScaledFamilyAndQuotientBudgets

/-! # Scaled-family normalization, restored products, and monic quotient certificates

Zero-`GRH` module at arbitrary arity `n` extending
`ExactEmbeddingCapAndWeightedGramCertificates` with:
1. Unit-normalized packed family embedding bounds (`norm_fold_bounded_of_packed_and_power`,
   `norm_fold_bounded_of_packed_and_scalar`) and valuation transfer
   (`packed_cancel_val_bound`) via `RationalMonicScaledFamily`.
2. Restored dyadic product bounds (`restore_norm_val_bound`,
   `restore_norm_bounded`) via `RationalMonicRestoredProduct`.
3. Monic quotient local-weight certificates (`quotient_smith_of_norm_bound`,
   `quotient_unit_of_weaken`, `quotient_modular_of_weaken`,
   `weighted_iteration_of_weaken`) via `RationalQuotientBudget`,
   `RationalWeightedQuotient`, and `RationalWeightedIteration`.
4. Power-norm valuation bounds and primitive-shift cyclic divisors
   (`norm_power_val_bound`, `primitive_shift_divisor_of_level`) via
   `RationalMonicShiftDivisor`.

Structured into two namespaces matching Waves 25–51:
1. `LeanProofs.IPRA.Analysis.ScaledFamilyAndQuotientCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.ScaledFamilyAndQuotientCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal
  (bound_congr bounded_power bounded_product bounded_product_one_left)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclicAction (difference divisor)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalDyadicRounding (scalar)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (bounded_embed_iff embed embed_equal embed_multiply scalarOne)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicConstant (constant)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicCyclicAction
  (divisor_of_primitive_shift isOne norm_power primitiveAt rootShift shiftedQuotient)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicDomain (domain)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
  (fold identityList packed packed_bound packed_cancel positiveRatios restore_norm shapes)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicGram (element)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicIteration (iterate)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicLattice (lattice)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicQuotient
  (quotient cost_bound weighted_modular weighted_smith weighted_unit)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicResidueUnit (modularInverseCertificate)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (multiplicationMatrix norm)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicSplitProduct (productRemainder)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (congr_value nonzero ratio value value_multiply value_power)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (product)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power power_embedding)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (rows shaped)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedCompanion (power_cost weaken)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal (coefficients weightLe)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open _root_.LeanProofs.IPRA.Foundations.ComputedRadiusAndBasisIndexBudgets
  (zle_neg_mul_of_eq_mul_nat)
open _root_.LeanProofs.IPRA.Foundations.ExactEmbeddingCapBudgets
  (mul_le_of_ratio_le_and_cross_le)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.ScaledFamilyAndQuotientBudgets
  (zle_add_mul_of_le_right zle_neg_mul_of_add_nat_mul_bounds zle_neg_mul_of_mul_eq_add)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Bound `norm F (fold f F m N x) m` by `U / V` from unit-normalized packed factor caps
and a bound on `power (product c N x) m`. -/
theorem norm_fold_bounded_of_packed_and_power (F m N x U V : PTm n) (f c : PTm 2)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hs : Γ ⊢[PRAAx] shapes f m N x)
    (live : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ nonzero (inst2 c (var 0) (Syn.shift x))))
    (caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      bounded (embed (norm (Syn.shift F)
        (productRemainder (Syn.shift F) (inst2 f (var 0) (Syn.shift x))
          (constant (reciprocal (inst2 c (var 0) (Syn.shift x))) (Syn.shift m)) (Syn.shift m))
        (Syn.shift m))) one one))
    (hV : Γ ⊢[PRAAx] le one V)
    (hpow : Γ ⊢[PRAAx] bounded (embed (power (product c N x) m)) U V) :
    Γ ⊢[PRAAx] bounded (embed (norm F (fold f F m N x) m)) U V := by
  have hp := packed_bound hm len hf caps
  have hmul := bounded_product_one_left hV hp hpow
  have hmul' := bound_congr (embed_multiply _ _).eqSymm (by ipra_ring) (.eqRefl _) hmul
  have heq := embed_equal _ _ (packed_cancel hm len hf hs live)
  exact bound_congr heq (.eqRefl _) (.eqRefl _) hmul'

/-- 2. Bound `norm F (fold f F m N x) m` by `U_tgt / V_tgt` from unit-normalized packed factor caps
and a bound on the scalar product `product c N x`. -/
theorem norm_fold_bounded_of_packed_and_scalar (F m N x U_c V_c U_tgt V_tgt : PTm n) (f c : PTm 2)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hs : Γ ⊢[PRAAx] shapes f m N x)
    (live : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ nonzero (inst2 c (var 0) (Syn.shift x))))
    (caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      bounded (embed (norm (Syn.shift F)
        (productRemainder (Syn.shift F) (inst2 f (var 0) (Syn.shift x))
          (constant (reciprocal (inst2 c (var 0) (Syn.shift x))) (Syn.shift m)) (Syn.shift m))
        (Syn.shift m))) one one))
    (hVc : Γ ⊢[PRAAx] le one V_c)
    (hcap_c : Γ ⊢[PRAAx] bounded (embed (product c N x)) U_c V_c)
    (hVt : Γ ⊢[PRAAx] le one V_tgt)
    (hcross : Γ ⊢[PRAAx] le (pw U_c m * V_tgt) (U_tgt * pw V_c m)) :
    Γ ⊢[PRAAx] bounded (embed (norm F (fold f F m N x) m)) U_tgt V_tgt := by
  have hVm : Γ ⊢[PRAAx] le one (pw V_c m) := pw_one_le hVc m
  have hpow0 := bounded_power (embed (product c N x)) U_c V_c m hVc hcap_c
  have hpow := bound_congr (power_embedding (product c N x) m).eqSymm (.eqRefl _) (.eqRefl _) hpow0
  have hb := norm_fold_bounded_of_packed_and_power F m N x (pw U_c m) (pw V_c m) f c
    hm len hf hs live caps hVm hpow
  have h1 := (bounded_embed_iff _ (pw U_c m) hVm).iffMp hb
  exact (bounded_embed_iff _ U_tgt hVt).iffMpr
    (mul_le_of_ratio_le_and_cross_le (zabs (numeratorOf (norm F (fold f F m N x) m)))
      (pw U_c m) (pw V_c m) U_tgt V_tgt (denominatorOf (norm F (fold f F m N x) m)) hVm h1 hcross)

/-- 3. Transfer nonvanishing and a scaled valuation bound from a packed rescaled family
and its scalar product to `norm F (fold f F m N x) m`. -/
theorem packed_cancel_val_bound (p F m N x S_sc : PTm n) (f c : PTm 2) (B1 B2 B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hs : Γ ⊢[PRAAx] shapes f m N x)
    (live : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ nonzero (inst2 c (var 0) (Syn.shift x))))
    (hn_pk : Γ ⊢[PRAAx] nonzero (norm F (rows (packed f c F m N x) m) m))
    (hn_c : Γ ⊢[PRAAx] nonzero (product c N x))
    (h1 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm F (rows (packed f c F m N x) m) m))) B1)
    (h2 : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * value p (product c N x))) B2)
    (hB : Γ ⊢[PRAAx] zle (B1 + B2) B) :
    Γ ⊢[PRAAx] nonzero (norm F (fold f F m N x) m) ⋏
      zle (-(ZT.ofNat S_sc * value p (norm F (fold f F m N x) m))) B := by
  have vp := value_power p (product c N x) m hp hn_c
  have vm := value_multiply p (norm F (rows (packed f c F m N x) m) m)
    (power (product c N x) m) hp hn_pk vp.andE₁
  have cv := congr_value p (norm F (fold f F m N x) m) _ hp vm.andE₁
    (RationalDivision.rationalEq_symm (packed_cancel hm len hf hs live))
  have eq : Γ ⊢[PRAAx] ZT.eq (value p (norm F (fold f F m N x) m))
      (value p (norm F (rows (packed f c F m N x) m) m) + ZT.ofNat m * value p (product c N x)) :=
    ZT.derive (by
      rw [ZT.toZ_eq cv.andE₂, ZT.toZ_eq vm.andE₂, ZT.toZ_add, ZT.toZ_add,
        ZT.toZ_eq vp.andE₂, ZT.toZ_mul])
  exact .andI cv.andE₁ (zle_neg_mul_of_add_nat_mul_bounds S_sc m _ _ _ B1 B2 B eq h1 h2 hB)

/-- 4. Transfer nonvanishing and a scaled valuation bound across `restore_norm`. -/
theorem restore_norm_val_bound (p F D m N x u S_sc : PTm n) (f a b : PTm 2) (B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero) (hs : Γ ⊢[PRAAx] shapes f m N x)
    (pos : Γ ⊢[PRAAx] positiveRatios a b N x)
    (hn_el : Γ ⊢[PRAAx] nonzero (norm F (RationalMonicPowerProduct.element F D
      (rows (identityList m) m) (rows (packed f (scalar a b) F m N x) m) m u) m))
    (hn_c : Γ ⊢[PRAAx] nonzero (product (scalar a b) N x))
    (hB : Γ ⊢[PRAAx] zle
      (-(ZT.ofNat S_sc * value p (norm F (RationalMonicPowerProduct.element F D
        (rows (identityList m) m) (rows (packed f (scalar a b) F m N x) m) m u) m)) -
       ZT.ofNat (S_sc * m) * value p (product (scalar a b) N x)) B) :
    Γ ⊢[PRAAx] nonzero (multiply (norm F D m) (norm F (fold f F m N x) m)) ⋏
      zle (-(ZT.ofNat S_sc * value p (multiply (norm F D m) (norm F (fold f F m N x) m)))) B := by
  let c := scalar a b
  let E := RationalMonicPowerProduct.element F D (rows (identityList m) m) (rows (packed f c F m N x) m) m u
  have vp := value_power p (product c N x) m hp hn_c
  have vm := value_multiply p (norm F E m) (power (product c N x) m) hp hn_el vp.andE₁
  have r := restore_norm u hm len hf hd hs pos
  have cv := congr_value p (multiply (norm F D m) (norm F (fold f F m N x) m)) _ hp vm.andE₁
    (RationalDivision.rationalEq_of_eq r.eqSymm)
  have eq : Γ ⊢[PRAAx] ZT.eq (value p (multiply (norm F D m) (norm F (fold f F m N x) m)))
      (value p (norm F E m) + ZT.ofNat m * value p (product c N x)) :=
    ZT.derive (by
      rw [ZT.toZ_eq cv.andE₂, ZT.toZ_eq vm.andE₂, ZT.toZ_add, ZT.toZ_add,
        ZT.toZ_eq vp.andE₂, ZT.toZ_mul])
  have hres := zle_neg_mul_of_mul_eq_add S_sc m (value p (norm F E m))
      (value p (multiply (norm F D m) (norm F (fold f F m N x) m)))
      (value p (product c N x)) (ZT.ofNat zero) B
      (ZT.derive (by rw [ZT.toZ_add, ZT.toZ_add, ZT.toZ_eq eq, ZT.toZ_ofNat]; simp)) hB
  exact .andI cv.andE₁ (IntOrder.zle_congr (by
    rw [ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat]; simp) rfl hres)

/-- 5. Bound `multiply (norm F D m) (norm F (fold f F m N x) m)` via `restore_norm`. -/
theorem restore_norm_bounded (F D m N x u U1 V1 U2 V2 U_tgt V_tgt : PTm n) (f a b : PTm 2)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hs : Γ ⊢[PRAAx] shapes f m N x) (pos : Γ ⊢[PRAAx] positiveRatios a b N x)
    (hV1 : Γ ⊢[PRAAx] le one V1) (hV2 : Γ ⊢[PRAAx] le one V2)
    (h1 : Γ ⊢[PRAAx] bounded (embed (norm F (RationalMonicPowerProduct.element F D
      (rows (identityList m) m) (rows (packed f (scalar a b) F m N x) m) m u) m)) U1 V1)
    (h2 : Γ ⊢[PRAAx] bounded (embed (power (product (scalar a b) N x) m)) U2 V2)
    (hVt : Γ ⊢[PRAAx] le one V_tgt)
    (hcross : Γ ⊢[PRAAx] le ((U1 * U2) * V_tgt) (U_tgt * (V1 * V2))) :
    Γ ⊢[PRAAx] bounded (embed (multiply (norm F D m) (norm F (fold f F m N x) m))) U_tgt V_tgt := by
  have r := restore_norm u hm len hf hd hs pos
  have hprod := bounded_product _ _ U1 V1 U2 V2 hV1 hV2 h1 h2
  have hmul := bound_congr (embed_multiply _ _).eqSymm (.eqRefl _) (.eqRefl _) hprod
  have hrest := bound_congr (RationalGaussianEmbedding.embed_congr r) (.eqRefl _) (.eqRefl _) hmul
  have hV12 : Γ ⊢[PRAAx] le one (V1 * V2) := by ipra_le 𝔞 one * sl hV1 + 𝔞 V1 * sl hV2
  have hcl := (bounded_embed_iff _ (U1 * U2) hV12).iffMp hrest
  exact (bounded_embed_iff _ U_tgt hVt).iffMpr
    (mul_le_of_ratio_le_and_cross_le
      (zabs (numeratorOf (multiply (norm F D m) (norm F (fold f F m N x) m))))
      (U1 * U2) (V1 * V2) U_tgt V_tgt
      (denominatorOf (multiply (norm F D m) (norm F (fold f F m N x) m))) hV12 hcl hcross)

/-- 6. Smith-factor weighted quotient certificate using `value p (norm F B m)` directly
(eliminating `cost p F B m`). -/
theorem quotient_smith_of_norm_bound (p q a k F A B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero)
    (f_int : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m)
    (b_int : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p B m)
    (ha_nz : Γ ⊢[PRAAx] nonzero a) (hq_nz : Γ ⊢[PRAAx] nonzero q)
    (hnB : Γ ⊢[PRAAx] nonzero (norm F B m))
    (src : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedCompanion.rows p (power a k) A m)
    (hbd : Γ ⊢[PRAAx] zle (ZT.ofNat k * value p a + value p (norm F B m)) (value p q)) :
    Γ ⊢[PRAAx] coefficients p q (quotient F A B m) m := by
  have cb := cost_bound hp hm hf hb f_int b_int hnB
  have hpaid := zle_add_mul_of_le_right k (value p a) _ _ (value p q) cb.andE₂ hbd
  have src' := power_cost hp ha_nz cb.andE₁ hq_nz src hpaid
  exact weighted_smith hp hm hf ha hb f_int b_int hnB src'

/-- 7. Monic unit quotient weighted coefficients weakened along `weightLe`. -/
theorem quotient_unit_of_weaken (p a q F A B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero)
    (f_int : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m)
    (b_int : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p B m)
    (hnB : Γ ⊢[PRAAx] nonzero (norm F B m))
    (unit : Γ ⊢[PRAAx] ZT.eq (value p (norm F B m)) (ZT.ofNat zero))
    (price : Γ ⊢[PRAAx] weightLe p a q)
    (src : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedCompanion.rows p a A m) :
    Γ ⊢[PRAAx] coefficients p q (quotient F A B m) m :=
  weighted_unit hp hm hf ha hb f_int b_int hnB unit (weaken hp price src)

/-- 8. Monic modular-inverse quotient weighted coefficients weakened along `weightLe`. -/
theorem quotient_modular_of_weaken (p a q F A B H m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero) (hh : Γ ⊢[PRAAx] rowShape H m zero)
    (cert : Γ ⊢[PRAAx] modularInverseCertificate p F B H m)
    (price : Γ ⊢[PRAAx] weightLe p a q)
    (src : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedCompanion.rows p a A m) :
    Γ ⊢[PRAAx] coefficients p q (quotient F A B m) m :=
  weighted_modular hp hm len hf ha hb hh cert (weaken hp price src)

/-- 9. Weighted power iteration weakened to any target weight `q`. -/
theorem weighted_iteration_of_weaken (p F U m a b j q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hu : Γ ⊢[PRAAx] rowShape U m zero)
    (f_int : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m)
    (src : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedCompanion.rows p (ratio p a b) U m)
    (price : Γ ⊢[PRAAx] weightLe p (ratio p (j * a) (j * b)) q) :
    Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedCompanion.rows p q
      (iterate F U m scalarOne j) m :=
  weaken hp price
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit.weighted_iteration
      p F U m a b j hp hm len hf hu f_int src)

/-- 10. Nonvanishing and scaled valuation upper bound for `norm F (iterate F R m scalarOne k) m`. -/
theorem norm_power_val_bound (p F R m k S_sc : PTm n) (B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hr : Γ ⊢[PRAAx] rowShape R m zero) (nz : Γ ⊢[PRAAx] nonzero (norm F R m))
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * k) * value p (norm F R m))) B) :
    Γ ⊢[PRAAx] nonzero (norm F (iterate F R m scalarOne k) m) ⋏
      zle (-(ZT.ofNat S_sc * value p (norm F (iterate F R m scalarOne k) m))) B := by
  have np := norm_power k hp hm len hf hr nz
  exact .andI np.andE₁ (zle_neg_mul_of_eq_mul_nat S_sc k _ (value p (norm F R m)) B np.andE₂ hB)

/-- 11. Local cyclic divisor certificate from a small primitive-root shift. -/
theorem primitive_shift_divisor_of_level (p F G R W m i e j T h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hr : Γ ⊢[PRAAx] rowShape R m zero)
    (hw : Γ ⊢[PRAAx] rowShape W m zero) (field : Γ ⊢[PRAAx] domain F m)
    (ne : Γ ⊢[PRAAx] neg (isOne G m)) (r : Γ ⊢[PRAAx] nonzero (norm F R m))
    (root : Γ ⊢[PRAAx] primitiveAt p F W m h)
    (hT : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] le one j)
    (level : Γ ⊢[PRAAx] le (T * j) (pw p h))
    (test : Γ ⊢[PRAAx] lattice p F (shiftedQuotient F G R (rootShift F W m j) m i e) m) :
    Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integral p
      (divisor p (multiplicationMatrix F G m) m (norm F R m) T e i) :=
  divisor_of_primitive_shift hp hm len hf hg hr hw field ne r root hT hj level test

#print axioms norm_fold_bounded_of_packed_and_power
#print axioms norm_fold_bounded_of_packed_and_scalar
#print axioms packed_cancel_val_bound
#print axioms restore_norm_val_bound
#print axioms restore_norm_bounded
#print axioms quotient_smith_of_norm_bound
#print axioms quotient_unit_of_weaken
#print axioms quotient_modular_of_weaken
#print axioms weighted_iteration_of_weaken
#print axioms norm_power_val_bound
#print axioms primitive_shift_divisor_of_level

end LeanProofs.IPRA.Analysis.ScaledFamilyAndQuotientCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicConstant (constant)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct (fold shapes)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicSplitProduct (productRemainder)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (product)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power)
open _root_.LeanProofs.IPRA.Analysis.ScaledFamilyAndQuotientCertificates
  (norm_fold_bounded_of_packed_and_power norm_fold_bounded_of_packed_and_scalar)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 12. Direct `norms` on `a.withMonicNormScalars` for folded families with unit-normalized
packed rescaling and scalar product bounds. -/
theorem direct_monicNorm_norms_of_packedFamily (a : CorrectedGramData n)
    (r D F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z : PTm n)
    (f_G_fam c_G_fam f_Z_fam c_Z_fam : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hlenG : Γ ⊢[PRAAx] length F_G ≐ d_G_n)
    (hfG : Γ ⊢[PRAAx] rowShape F_G d_G_n zero) (hsG : Γ ⊢[PRAAx] shapes f_G_fam d_G_n N_G_fam x_G_fam)
    (hliveG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      nonzero (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))))
    (hcapsG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      bounded (embed (norm (Syn.shift F_G)
        (productRemainder (Syn.shift F_G) (inst2 f_G_fam (var 0) (Syn.shift x_G_fam))
          (constant (reciprocal (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))) (Syn.shift d_G_n))
          (Syn.shift d_G_n))
        (Syn.shift d_G_n))) one one))
    (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hcap_cG : Γ ⊢[PRAAx] bounded (embed (product c_G_fam N_G_fam x_G_fam)) U_G V_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G d_G_n))
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hliveZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      nonzero (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))))
    (hcapsZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      bounded (embed (norm (Syn.shift F_Z)
        (productRemainder (Syn.shift F_Z) (inst2 f_Z_fam (var 0) (Syn.shift x_Z_fam))
          (constant (reciprocal (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))) (Syn.shift d_Z_n))
          (Syn.shift d_Z_n))
        (Syn.shift d_Z_n))) one one))
    (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Γ ⊢[PRAAx] bounded (embed (product c_Z_fam N_Z_fam x_Z_fam)) U_Z V_Z)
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
    (norm_fold_bounded_of_packed_and_scalar F_G d_G_n N_G_fam x_G_fam U_G V_G _ _
      f_G_fam c_G_fam hdG hlenG hfG hsG hliveG hcapsG hVG_in hcap_cG hVG hcrossG)
    (norm_fold_bounded_of_packed_and_scalar F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z _ _
      f_Z_fam c_Z_fam hdZ hlenZ hfZ hsZ hliveZ hcapsZ hVZ_in hcap_cZ hVZ hcrossZ)

/-- 13. Direct `logBound` on `a.withMonicNormScalars` for folded families with unit-normalized
packed rescaling and scalar product bounds. -/
theorem direct_monicNorm_log_of_packedFamily (a : CorrectedGramData n)
    (r P D F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z : PTm n)
    (f_G_fam c_G_fam f_Z_fam c_Z_fam : PTm 2)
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
    (hliveG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      nonzero (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))))
    (hcapsG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      bounded (embed (norm (Syn.shift F_G)
        (productRemainder (Syn.shift F_G) (inst2 f_G_fam (var 0) (Syn.shift x_G_fam))
          (constant (reciprocal (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))) (Syn.shift d_G_n))
          (Syn.shift d_G_n))
        (Syn.shift d_G_n))) one one))
    (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hcap_cG : Γ ⊢[PRAAx] bounded (embed (product c_G_fam N_G_fam x_G_fam)) U_G V_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G d_G_n))
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hliveZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      nonzero (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))))
    (hcapsZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      bounded (embed (norm (Syn.shift F_Z)
        (productRemainder (Syn.shift F_Z) (inst2 f_Z_fam (var 0) (Syn.shift x_Z_fam))
          (constant (reciprocal (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))) (Syn.shift d_Z_n))
          (Syn.shift d_Z_n))
        (Syn.shift d_Z_n))) one one))
    (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Γ ⊢[PRAAx] bounded (embed (product c_Z_fam N_Z_fam x_Z_fam)) U_Z V_Z)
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
    (norm_fold_bounded_of_packed_and_scalar F_G d_G_n N_G_fam x_G_fam U_G V_G _ _
      f_G_fam c_G_fam hdG hlenG hfG hsG hliveG hcapsG hVG_in hcap_cG hVG hcrossG)
    (norm_fold_bounded_of_packed_and_scalar F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z _ _
      f_Z_fam c_Z_fam hdZ hlenZ hfZ hsZ hliveZ hcapsZ hVZ_in hcap_cZ hVZ hcrossZ)

/-- 14. Direct `norms` on `a.withMonicNormScalars` for folded families with direct power bounds. -/
theorem direct_monicNorm_norms_of_packedPower (a : CorrectedGramData n)
    (r D F_G d_G_n N_G_fam x_G_fam F_Z d_Z_n N_Z_fam x_Z_fam : PTm n)
    (f_G_fam c_G_fam f_Z_fam c_Z_fam : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hlenG : Γ ⊢[PRAAx] length F_G ≐ d_G_n)
    (hfG : Γ ⊢[PRAAx] rowShape F_G d_G_n zero) (hsG : Γ ⊢[PRAAx] shapes f_G_fam d_G_n N_G_fam x_G_fam)
    (hliveG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      nonzero (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))))
    (hcapsG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      bounded (embed (norm (Syn.shift F_G)
        (productRemainder (Syn.shift F_G) (inst2 f_G_fam (var 0) (Syn.shift x_G_fam))
          (constant (reciprocal (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))) (Syn.shift d_G_n))
          (Syn.shift d_G_n))
        (Syn.shift d_G_n))) one one))
    (hpowG : Γ ⊢[PRAAx] bounded (embed (power (product c_G_fam N_G_fam x_G_fam) d_G_n))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hliveZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      nonzero (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))))
    (hcapsZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      bounded (embed (norm (Syn.shift F_Z)
        (productRemainder (Syn.shift F_Z) (inst2 f_Z_fam (var 0) (Syn.shift x_Z_fam))
          (constant (reciprocal (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))) (Syn.shift d_Z_n))
          (Syn.shift d_Z_n))
        (Syn.shift d_Z_n))) one one))
    (hpowZ : Γ ⊢[PRAAx] bounded (embed (power (product c_Z_fam N_Z_fam x_Z_fam) d_Z_n))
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
    (norm_fold_bounded_of_packed_and_power F_G d_G_n N_G_fam x_G_fam _ _
      f_G_fam c_G_fam hdG hlenG hfG hsG hliveG hcapsG hVG hpowG)
    (norm_fold_bounded_of_packed_and_power F_Z d_Z_n N_Z_fam x_Z_fam _ _
      f_Z_fam c_Z_fam hdZ hlenZ hfZ hsZ hliveZ hcapsZ hVZ hpowZ)

/-- 15. Direct `logBound` on `a.withMonicNormScalars` for folded families with direct power bounds. -/
theorem direct_monicNorm_log_of_packedPower (a : CorrectedGramData n)
    (r P D F_G d_G_n N_G_fam x_G_fam F_Z d_Z_n N_Z_fam x_Z_fam : PTm n)
    (f_G_fam c_G_fam f_Z_fam c_Z_fam : PTm 2)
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
    (hliveG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      nonzero (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))))
    (hcapsG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      bounded (embed (norm (Syn.shift F_G)
        (productRemainder (Syn.shift F_G) (inst2 f_G_fam (var 0) (Syn.shift x_G_fam))
          (constant (reciprocal (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))) (Syn.shift d_G_n))
          (Syn.shift d_G_n))
        (Syn.shift d_G_n))) one one))
    (hpowG : Γ ⊢[PRAAx] bounded (embed (power (product c_G_fam N_G_fam x_G_fam) d_G_n))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hliveZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      nonzero (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))))
    (hcapsZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      bounded (embed (norm (Syn.shift F_Z)
        (productRemainder (Syn.shift F_Z) (inst2 f_Z_fam (var 0) (Syn.shift x_Z_fam))
          (constant (reciprocal (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))) (Syn.shift d_Z_n))
          (Syn.shift d_Z_n))
        (Syn.shift d_Z_n))) one one))
    (hpowZ : Γ ⊢[PRAAx] bounded (embed (power (product c_Z_fam N_Z_fam x_Z_fam) d_Z_n))
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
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
    (norm_fold_bounded_of_packed_and_power F_G d_G_n N_G_fam x_G_fam _ _
      f_G_fam c_G_fam hdG hlenG hfG hsG hliveG hcapsG hVG hpowG)
    (norm_fold_bounded_of_packed_and_power F_Z d_Z_n N_Z_fam x_Z_fam _ _
      f_Z_fam c_Z_fam hdZ hlenZ hfZ hsZ hliveZ hcapsZ hVZ hpowZ)

/-- 16. All three factor `norms` for scaled split-buffer tables with folded-family scalars. -/
theorem monicNormScaledSplit_norms_of_packedFamily (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out D : PTm n)
    (F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z : PTm n)
    (f_G_fam c_G_fam f_Z_fam c_Z_fam : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hlenG : Γ ⊢[PRAAx] length F_G ≐ d_G_n)
    (hfG : Γ ⊢[PRAAx] rowShape F_G d_G_n zero) (hsG : Γ ⊢[PRAAx] shapes f_G_fam d_G_n N_G_fam x_G_fam)
    (hliveG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      nonzero (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))))
    (hcapsG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      bounded (embed (norm (Syn.shift F_G)
        (productRemainder (Syn.shift F_G) (inst2 f_G_fam (var 0) (Syn.shift x_G_fam))
          (constant (reciprocal (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))) (Syn.shift d_G_n))
          (Syn.shift d_G_n))
        (Syn.shift d_G_n))) one one))
    (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hcap_cG : Γ ⊢[PRAAx] bounded (embed (product c_G_fam N_G_fam x_G_fam)) U_G V_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum *
        pw V_G d_G_n))
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hliveZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      nonzero (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))))
    (hcapsZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      bounded (embed (norm (Syn.shift F_Z)
        (productRemainder (Syn.shift F_Z) (inst2 f_Z_fam (var 0) (Syn.shift x_Z_fam))
          (constant (reciprocal (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))) (Syn.shift d_Z_n))
          (Syn.shift d_Z_n))
        (Syn.shift d_Z_n))) one one))
    (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Γ ⊢[PRAAx] bounded (embed (product c_Z_fam N_Z_fam x_Z_fam)) U_Z V_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum *
        pw V_Z d_Z_n)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withMonicNormScalars
      F_G (fold f_G_fam F_G d_G_n N_G_fam x_G_fam) d_G_n
      F_Z (fold f_Z_fam F_Z d_Z_n N_Z_fam x_Z_fam) d_Z_n).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).direct_monicNorm_norms_of_packedFamily
    r D F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z
    f_G_fam c_G_fam f_Z_fam c_Z_fam b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hdG hlenG hfG hsG hliveG hcapsG hVG_in hcap_cG hcrossG
    hdZ hlenZ hfZ hsZ hliveZ hcapsZ hVZ_in hcap_cZ hcrossZ

/-- 17. All three factor `norms` for binary-addressed tables with folded-family scalars. -/
theorem monicNormBinaryAddressed_norms_of_packedFamily (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G : PTm n)
    (f_aux : ZT 2) (x N r d_out D : PTm n)
    (F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z : PTm n)
    (f_G_fam c_G_fam f_Z_fam c_Z_fam : PTm 2)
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
    (hliveG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      nonzero (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))))
    (hcapsG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_G_fam) ⟶
      bounded (embed (norm (Syn.shift F_G)
        (productRemainder (Syn.shift F_G) (inst2 f_G_fam (var 0) (Syn.shift x_G_fam))
          (constant (reciprocal (inst2 c_G_fam (var 0) (Syn.shift x_G_fam))) (Syn.shift d_G_n))
          (Syn.shift d_G_n))
        (Syn.shift d_G_n))) one one))
    (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hcap_cG : Γ ⊢[PRAAx] bounded (embed (product c_G_fam N_G_fam x_G_fam)) U_G V_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum * pw V_G d_G_n))
    (hdZ : Γ ⊢[PRAAx] le one d_Z_n) (hlenZ : Γ ⊢[PRAAx] length F_Z ≐ d_Z_n)
    (hfZ : Γ ⊢[PRAAx] rowShape F_Z d_Z_n zero) (hsZ : Γ ⊢[PRAAx] shapes f_Z_fam d_Z_n N_Z_fam x_Z_fam)
    (hliveZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      nonzero (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))))
    (hcapsZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N_Z_fam) ⟶
      bounded (embed (norm (Syn.shift F_Z)
        (productRemainder (Syn.shift F_Z) (inst2 f_Z_fam (var 0) (Syn.shift x_Z_fam))
          (constant (reciprocal (inst2 c_Z_fam (var 0) (Syn.shift x_Z_fam))) (Syn.shift d_Z_n))
          (Syn.shift d_Z_n))
        (Syn.shift d_Z_n))) one one))
    (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Γ ⊢[PRAAx] bounded (embed (product c_Z_fam N_Z_fam x_Z_fam)) U_Z V_Z)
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
  exact a'.monicNormScaledSplit_norms_of_packedFamily B_P B_Q G_aux m_G f_aux x N r d_out D
    F_G d_G_n N_G_fam x_G_fam U_G V_G F_Z d_Z_n N_Z_fam x_Z_fam U_Z V_Z
    f_G_fam c_G_fam f_Z_fam c_Z_fam b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hdG hlenG hfG hsG hliveG hcapsG hVG_in hcap_cG hcrossG
    hdZ hlenZ hfZ hsZ hliveZ hcapsZ hVZ_in hcap_cZ hcrossZ

#print axioms direct_monicNorm_norms_of_packedFamily
#print axioms direct_monicNorm_log_of_packedFamily
#print axioms direct_monicNorm_norms_of_packedPower
#print axioms direct_monicNorm_log_of_packedPower
#print axioms monicNormScaledSplit_norms_of_packedFamily
#print axioms monicNormBinaryAddressed_norms_of_packedFamily

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
