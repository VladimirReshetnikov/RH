import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.ScaledChangeAndSplitAuxCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyPlaces
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyIntegral
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.WeightedProductRatio
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductWeightedBound
import IPRADerivations.Foundations.ProductRatioAndMonicScalarBudgets

/-! # Monic-extension modular-inverse and signed product-ratio scalar certificates

Zero-`GRH` module at arbitrary arity `n` extending
`ScaledChangeAndSplitAuxCertificates` with two alternative ways to supply
and certify the scalar factors `(q_G, q_Z)`:
1. Signed ratios of finite products (`RationalProductValues.signed_product_ratio`,
   `productRatio`, `productRatioScalarChecks`), allowing numerator/denominator
   cancellation and fractional-share caps (`fractionalShares_cap_at_prime`).
2. Monic-extension modular-inverse certificates
   (`RationalMonicFamilyProduct.of_inverse`, `constant_of_inverse`,
   `comparison_in_lattice`, `integral_comparison`), certifying exact local
   valuation sums without testing intermediate factors for integrality.

Structured into two namespaces matching Waves 25–44:
1. `LeanProofs.IPRA.Analysis.MonicFamilyAndProductRatioScalarCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.MonicFamilyAndProductRatioScalarCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply subst_multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision (divide subst_divide)
open _root_.LeanProofs.IPRA.Analysis.RationalFiniteProduct (product subst_product)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralCompanion (rows)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicConstant (constant)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
  (comparison comparison_in_lattice constant_of_inverse integral_comparison
   of_inverse shapes valuations)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicLattice (lattice)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicResidueUnit
  (modularInverseCertificate)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero value value_multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder
  (atLeast_zero_of_integral value_divide)
open _root_.LeanProofs.IPRA.Analysis.RationalProductValues
  (charges fractional_shares regular signed_product_ratio total value_product)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (scalarValChecks scalarValRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.ProductRatioAndMonicScalarBudgets
  (zle_neg_mul_nonpos_of_zero_le)
open _root_.LeanProofs.IPRA.Foundations.ScaledChangeAndSplitAuxBudgets
  (zle_of_eq_and_le)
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
-- Definitions: `productRatio`, `productRatioScalarChecks`, `monicInverseScalarChecks`
-- ============================================================================

/-- Ratio `(a / b) * ∏_{i < N_f} h(i, u)` as a single rational scalar. -/
def productRatio (h : PTm 2) (a b N_f u : PTm n) : PTm n :=
  multiply (divide a b) (product h N_f u)

ipra_subst productRatio [subst_multiply, subst_divide, subst_product]

/-- Pointwise charge check for a signed product-ratio scalar. -/
def productRatioScalarRow (E_X R_ch : ZB) (f g h : PTm 2)
    (p N_f S_sc x_a y_b u z N x : PTm n) : Fm PTm n :=
  charges f g h R_ch p N_f S_sc x_a y_b u z ⋏
  (lt p N ⟶ zle (R_ch.sum N_f z) (E_X.val p x)) ⋏
  (le N p ⟶ zle (R_ch.sum N_f z) (ZT.ofNat zero))

/-- Global prime-bounded check certifying `scalarValChecks` for `productRatio`. -/
def productRatioScalarChecks (E_X R_ch : ZB) (f g h : PTm 2)
    (a b N_f S_sc x_a y_b u z N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf
      (productRatio h (Syn.shift a) (Syn.shift b) (Syn.shift N_f) (Syn.shift u)))) ⟶
    prime (var 0) ⟶
    productRatioScalarRow E_X R_ch f g h (var 0) (Syn.shift N_f) (Syn.shift S_sc)
      (Syn.shift x_a) (Syn.shift y_b) (Syn.shift u) (Syn.shift z) (Syn.shift N) (Syn.shift x))

/-- Pointwise modular-inverse certificate row in a common monic extension. -/
def monicInverseScalarRow (E_X b_val : ZB) (f_pol : PTm 2)
    (p d h_deg P_sc F G H_inv N_fam x_fam y_fam e_exp N x : PTm n) : Fm PTm n :=
  rowShape H_inv (d * h_deg) zero ⋏
  modularInverseCertificate p F
    (comparison f_pol F (constant G (d * h_deg)) (d * h_deg) N_fam x_fam e_exp)
    H_inv (d * h_deg) ⋏
  valuations f_pol b_val p d P_sc F (d * h_deg) N_fam x_fam y_fam ⋏
  (lt p N ⟶ zle (ZT.ofNat e_exp * b_val.sum N_fam y_fam) (E_X.val p x)) ⋏
  (le N p ⟶ zle (ZT.ofNat e_exp * b_val.sum N_fam y_fam) (ZT.ofNat zero))

/-- Global prime-bounded check certifying `scalarValChecks E_X G (h_deg * P_sc) N x`. -/
def monicInverseScalarChecks (E_X b_val : ZB) (f_pol H_fam : PTm 2)
    (d h_deg P_sc F G N_fam x_fam y_fam e_exp N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf (Syn.shift G))) ⟶
    prime (var 0) ⟶
    monicInverseScalarRow E_X b_val f_pol (var 0) (Syn.shift d) (Syn.shift h_deg)
      (Syn.shift P_sc) (Syn.shift F) (Syn.shift G) (inst2 H_fam (var 0) (Syn.shift x))
      (Syn.shift N_fam) (Syn.shift x_fam) (Syn.shift y_fam) (Syn.shift e_exp)
      (Syn.shift N) (Syn.shift x))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Local integrality of a nonzero rational forces `-(S_sc * v_p(q)) ≤ 0`. -/
theorem integral_to_nonpos_neg_mul (p q S_sc : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hnz : Γ ⊢[PRAAx] nonzero q) (hint : Γ ⊢[PRAAx] integral p q) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p q)) (ZT.ofNat zero) :=
  zle_neg_mul_nonpos_of_zero_le S_sc (value p q)
    ((atLeast_zero_of_integral hp hint).impE hnz)

/-- 2. Lattice-preserving monic comparison yields a nonpositive scaled valuation bound. -/
theorem lattice_comparison_outside_bound (f_pol : PTm 2) (p F A B m N_fam x_fam e_exp S_sc : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hs : Γ ⊢[PRAAx] shapes f_pol m N_fam x_fam)
    (base : Γ ⊢[PRAAx] rationalEq (norm F A m) B)
    (reduced : Γ ⊢[PRAAx] lattice p F (comparison f_pol F A m N_fam x_fam e_exp) m)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (comparison f_pol F A m N_fam x_fam e_exp) m)) :
    let R := multiply B (power (product
      (_root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct.norms f_pol) N_fam
      (_root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct.arg F m x_fam)) e_exp)
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p R)) (ZT.ofNat zero) := by
  have r := comparison_in_lattice hp hm len hf ha hs base reduced hn
  exact integral_to_nonpos_neg_mul p _ S_sc hp r.andE₁ r.andE₂

/-- 3. Integral monic comparison yields a nonpositive scaled valuation bound. -/
theorem integral_comparison_outside_bound (f_pol : PTm 2) (p F A B m N_fam x_fam e_exp S_sc : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hs : Γ ⊢[PRAAx] shapes f_pol m N_fam x_fam)
    (base : Γ ⊢[PRAAx] rationalEq (norm F A m) B)
    (modulus : Γ ⊢[PRAAx] rows p F m)
    (reduced : Γ ⊢[PRAAx] rows p (comparison f_pol F A m N_fam x_fam e_exp) m)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (comparison f_pol F A m N_fam x_fam e_exp) m)) :
    let R := multiply B (power (product
      (_root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct.norms f_pol) N_fam
      (_root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct.arg F m x_fam)) e_exp)
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p R)) (ZT.ofNat zero) := by
  have r := integral_comparison hp hm len hf ha hs base modulus reduced hn
  exact integral_to_nonpos_neg_mul p _ S_sc hp r.andE₁ r.andE₂

/-- 4. Nonvanishing of `productRatio h a b N_f u` from `nonzero a`, `nonzero b`, `regular h`. -/
theorem productRatio_nonzero (h : PTm 2) (a b N_f u : PTm n)
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b) (hh : Γ ⊢[PRAAx] regular h N_f u) :
    Γ ⊢[PRAAx] nonzero (productRatio h a b N_f u) := by
  have p2 : Γ ⊢[PRAAx] prime (two : PTm n) := prime_two_local
  have hd := (value_divide two a b p2 ha hb).andE₁
  have hq := (value_product p2 hh).andE₁
  exact (value_multiply two (divide a b) (product h N_f u) p2 hd hq).andE₁

/-- 5. Pointwise valuation bound on `productRatio` from `signed_product_ratio`. -/
theorem productRatio_bound_at_prime (f g h : PTm 2) (R_ch : ZB)
    (p a b N_f S_sc x_a y_b u z : PTm n) (bound : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b)
    (ea : Γ ⊢[PRAAx] rationalEq a (product f N_f x_a))
    (eb : Γ ⊢[PRAAx] rationalEq b (product g N_f y_b))
    (hh : Γ ⊢[PRAAx] regular h N_f u)
    (costs : Γ ⊢[PRAAx] charges f g h R_ch p N_f S_sc x_a y_b u z)
    (hsum : Γ ⊢[PRAAx] zle (R_ch.sum N_f z) bound) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (productRatio h a b N_f u))) bound := by
  have sr := signed_product_ratio hp ha hb ea eb hh costs
  unfold productRatio
  ipra_zle zsl sr.andE₂ + zsl hsum

/-- 6. Convert `productRatioScalarRow` into `scalarValRow` on `productRatio h a b N_f u`. -/
theorem productRatioScalarRow_to_scalarValRow (E_X R_ch : ZB) (f g h : PTm 2)
    (p a b N_f S_sc x_a y_b u z N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b)
    (ea : Γ ⊢[PRAAx] rationalEq a (product f N_f x_a))
    (eb : Γ ⊢[PRAAx] rationalEq b (product g N_f y_b))
    (hh : Γ ⊢[PRAAx] regular h N_f u)
    (row : Γ ⊢[PRAAx] productRatioScalarRow E_X R_ch f g h p N_f S_sc x_a y_b u z N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p (productRatio h a b N_f u) S_sc N x :=
  .andI
    (.impI (productRatio_bound_at_prime f g h R_ch p a b N_f S_sc x_a y_b u z (E_X.val p x)
      hp.wk ha.wk hb.wk ea.wk eb.wk hh.wk row.andE₁.wk (row.andE₂.andE₁.wk.impE Prf.hyp0)))
    (.impI (productRatio_bound_at_prime f g h R_ch p a b N_f S_sc x_a y_b u z (ZT.ofNat zero)
      hp.wk ha.wk hb.wk ea.wk eb.wk hh.wk row.andE₁.wk (row.andE₂.andE₂.wk.impE Prf.hyp0)))

/-- 7. Convert `productRatioScalarChecks` into `scalarValChecks` on `productRatio`. -/
theorem productRatioScalarChecks_to_scalarValChecks (E_X R_ch : ZB) (f g h : PTm 2)
    (a b N_f S_sc x_a y_b u z N x : PTm n)
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b)
    (ea : Γ ⊢[PRAAx] rationalEq a (product f N_f x_a))
    (eb : Γ ⊢[PRAAx] rationalEq b (product g N_f y_b))
    (hh : Γ ⊢[PRAAx] regular h N_f u)
    (src : Γ ⊢[PRAAx] productRatioScalarChecks E_X R_ch f g h a b N_f S_sc x_a y_b u z N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (productRatio h a b N_f u) S_sc N x := by
  unfold scalarValChecks
  rw [show Syn.shift (productRatio h a b N_f u) =
      productRatio h (Syn.shift a) (Syn.shift b) (Syn.shift N_f) (Syn.shift u) by
    simp only [Syn.shift, subst_productRatio]]
  ipra_enter [hlt, hp] with [ha, hb, ea, eb, hh]
  exact productRatioScalarRow_to_scalarValRow E_X R_ch f g h (var 0)
    (Syn.shift a) (Syn.shift b) (Syn.shift N_f) (Syn.shift S_sc)
    (Syn.shift x_a) (Syn.shift y_b) (Syn.shift u) (Syn.shift z)
    (Syn.shift N) (Syn.shift x)
    hp ha hb ea eb hh ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 8. Convert a monic-extension modular-inverse certificate into an upper valuation bound. -/
theorem monic_of_inverse_bound (f_pol : PTm 2) (b_val : ZB)
    (p d h_deg e_exp P_sc F A G H_inv m N_fam x_fam y_fam : PTm n) (bound : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h_deg) (he : Γ ⊢[PRAAx] le one e_exp)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hrows : Γ ⊢[PRAAx] shapes f_pol m N_fam x_fam)
    (base : Γ ⊢[PRAAx] rationalEq (norm F A m) (power G (d * h_deg)))
    (hi : Γ ⊢[PRAAx] rowShape H_inv m zero)
    (check : Γ ⊢[PRAAx] modularInverseCertificate p F
      (comparison f_pol F A m N_fam x_fam e_exp) H_inv m)
    (obs : Γ ⊢[PRAAx] valuations f_pol b_val p d P_sc F m N_fam x_fam y_fam)
    (hsum : Γ ⊢[PRAAx] zle (ZT.ofNat e_exp * b_val.sum N_fam y_fam) bound) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (h_deg * P_sc) * value p G)) bound :=
  zle_of_eq_and_le _ _ _
    (of_inverse hp hd hh he hm len hf ha hrows base hi check obs) hsum

/-- 9. Convert `monicInverseScalarRow` into `scalarValRow E_X p G (h_deg * P_sc) N x`. -/
theorem monicInverseScalarRow_to_scalarValRow (E_X b_val : ZB) (f_pol : PTm 2)
    (p d h_deg P_sc F G H_inv N_fam x_fam y_fam e_exp N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h_deg) (he : Γ ⊢[PRAAx] le one e_exp)
    (len : Γ ⊢[PRAAx] length F ≐ d * h_deg)
    (hf : Γ ⊢[PRAAx] rowShape F (d * h_deg) zero)
    (hrows : Γ ⊢[PRAAx] shapes f_pol (d * h_deg) N_fam x_fam)
    (row : Γ ⊢[PRAAx] monicInverseScalarRow E_X b_val f_pol p d h_deg P_sc F G
      H_inv N_fam x_fam y_fam e_exp N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p G (h_deg * P_sc) N x := by
  have hi := row.andE₁
  have chk := row.andE₂.andE₁
  have obs := row.andE₂.andE₂.andE₁
  have hlt := row.andE₂.andE₂.andE₂.andE₁
  have hge := row.andE₂.andE₂.andE₂.andE₂
  have eq := constant_of_inverse hp hd hh he len hf hrows hi chk obs
  exact .andI
    (.impI (zle_of_eq_and_le _ _ _ eq.wk (hlt.wk.impE Prf.hyp0)))
    (.impI (zle_of_eq_and_le _ _ _ eq.wk (hge.wk.impE Prf.hyp0)))

/-- 10. Convert `monicInverseScalarChecks` into `scalarValChecks E_X G (h_deg * P_sc) N x`. -/
theorem monicInverseScalarChecks_to_scalarValChecks (E_X b_val : ZB) (f_pol H_fam : PTm 2)
    (d h_deg P_sc F G N_fam x_fam y_fam e_exp N x : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h_deg) (he : Γ ⊢[PRAAx] le one e_exp)
    (len : Γ ⊢[PRAAx] length F ≐ d * h_deg)
    (hf : Γ ⊢[PRAAx] rowShape F (d * h_deg) zero)
    (hrows : Γ ⊢[PRAAx] shapes f_pol (d * h_deg) N_fam x_fam)
    (src : Γ ⊢[PRAAx] monicInverseScalarChecks E_X b_val f_pol H_fam d h_deg P_sc
      F G N_fam x_fam y_fam e_exp N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X G (h_deg * P_sc) N x := by
  unfold scalarValChecks
  rw [show Syn.shift (h_deg * P_sc) = Syn.shift h_deg * Syn.shift P_sc from
    PTm.subst_mul (fun i => var i.succ) h_deg P_sc]
  ipra_enter [hlt, hp] with [hd, hh, he, len, hf, hrows]
  exact monicInverseScalarRow_to_scalarValRow E_X b_val f_pol (var 0)
    (Syn.shift d) (Syn.shift h_deg) (Syn.shift P_sc) (Syn.shift F) (Syn.shift G)
    (inst2 H_fam (var 0) (Syn.shift x))
    (Syn.shift N_fam) (Syn.shift x_fam) (Syn.shift y_fam) (Syn.shift e_exp)
    (Syn.shift N) (Syn.shift x)
    hp hd hh he len hf hrows ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 11. Cap a weighted valuation total via `RationalProductValues.fractional_shares`. -/
theorem fractionalShares_cap_at_prime (f g : PTm 2) (p N_f x y d L M c : PTm n) (bound : ZT n)
    (hm : Γ ⊢[PRAAx] le one M)
    (hc : Γ ⊢[PRAAx] le (ap2 (sumF g) N_f y) (M * c))
    (hsh : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalProductValues.shares f g p N_f x y (M * d) L)
    (hcap : Γ ⊢[PRAAx] zle (ZT.ofNat (c * L)) bound) :
    Γ ⊢[PRAAx] zle (ZT.ofNat d * total f p N_f x) bound := by
  have fs := fractional_shares hm hc hsh
  ipra_zle zsl fs + zsl hcap

#print axioms integral_to_nonpos_neg_mul
#print axioms lattice_comparison_outside_bound
#print axioms integral_comparison_outside_bound
#print axioms productRatio_nonzero
#print axioms productRatio_bound_at_prime
#print axioms productRatioScalarRow_to_scalarValRow
#print axioms productRatioScalarChecks_to_scalarValChecks
#print axioms monic_of_inverse_bound
#print axioms monicInverseScalarRow_to_scalarValRow
#print axioms monicInverseScalarChecks_to_scalarValChecks
#print axioms fractionalShares_cap_at_prime

end LeanProofs.IPRA.Analysis.MonicFamilyAndProductRatioScalarCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.MonicFamilyAndProductRatioScalarCertificates
  (monicInverseScalarChecks monicInverseScalarChecks_to_scalarValChecks
   productRatio productRatioScalarChecks productRatioScalarChecks_to_scalarValChecks
   productRatio_nonzero)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open _root_.LeanProofs.IPRA.Analysis.RationalFiniteProduct (product)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct (shapes)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalProductValues (regular)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace `gamma` and `volume` with direct signed product-ratio scalar lists. -/
def withProductRatioScalars (a : CorrectedGramData n)
    (h_G h_Z : PTm 2) (a_G b_G N_G u_G a_Z b_Z N_Z u_Z : PTm n) : CorrectedGramData n :=
  a.withConstantScalars (productRatio h_G a_G b_G N_G u_G) (productRatio h_Z a_Z b_Z N_Z u_Z)

/-- 12. Joint `nonzero` and `signedBounds` for scaled split-buffer tables with product-ratio scalars. -/
theorem productRatio_and_scaledSplit_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb R_G R_Z : ZB)
    (f_G g_G_pr h_G f_Z g_Z_pr h_Z : PTm 2)
    (a_G b_G N_G x_G y_G u_G z_G a_Z b_Z N_Z x_Z y_Z u_Z z_Z : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q : ZT 2) (f_aux g_G_aux : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.scaledSplitGramChecks a_zb (fees I_zb one a.degree) S_sc
      B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G_aux r d_out S_sc N (var 0))
    (haG : Δ ⊢[PRAAx] nonzero a_G) (hbG : Δ ⊢[PRAAx] nonzero b_G)
    (eaG : Δ ⊢[PRAAx] rationalEq a_G (product f_G N_G x_G))
    (ebG : Δ ⊢[PRAAx] rationalEq b_G (product g_G_pr N_G y_G))
    (hhG : Δ ⊢[PRAAx] regular h_G N_G u_G)
    (hG_chk : Δ ⊢[PRAAx] productRatioScalarChecks (fees G_zb one a.degree) R_G
      f_G g_G_pr h_G a_G b_G N_G S_sc x_G y_G u_G z_G N (var 0))
    (haZ : Δ ⊢[PRAAx] nonzero a_Z) (hbZ : Δ ⊢[PRAAx] nonzero b_Z)
    (eaZ : Δ ⊢[PRAAx] rationalEq a_Z (product f_Z N_Z x_Z))
    (ebZ : Δ ⊢[PRAAx] rationalEq b_Z (product g_Z_pr N_Z y_Z))
    (hhZ : Δ ⊢[PRAAx] regular h_Z N_Z u_Z)
    (hZ_chk : Δ ⊢[PRAAx] productRatioScalarChecks (fees Z_zb one a.degree) R_Z
      f_Z g_Z_pr h_Z a_Z b_Z N_Z S_sc x_Z y_Z u_Z z_Z N (var 0)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withProductRatioScalars h_G h_Z a_G b_G N_G u_G a_Z b_Z N_Z u_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (productRatio h_G a_G b_G N_G u_G) (productRatio h_Z a_Z b_Z N_Z u_Z)
    r S_sc N C u_D hN hm hr hD_rk
    (productRatio_nonzero h_G a_G b_G N_G u_G haG hbG hhG)
    (productRatio_nonzero h_Z a_Z b_Z N_Z u_Z haZ hbZ hhZ)
    (_root_.LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates.scaledSplitGramChecks_to_columnShift
      a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q f_aux g_G_aux
      r a.modulus a.degree a.left a.right B_P B_Q G_aux m_G
      a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0) hm hr hD_chk)
    (productRatioScalarChecks_to_scalarValChecks (fees G_zb one a.degree) R_G f_G g_G_pr h_G
      a_G b_G N_G S_sc x_G y_G u_G z_G N (var 0) haG hbG eaG ebG hhG hG_chk)
    (productRatioScalarChecks_to_scalarValChecks (fees Z_zb one a.degree) R_Z f_Z g_Z_pr h_Z
      a_Z b_Z N_Z S_sc x_Z y_Z u_Z z_Z N (var 0) haZ hbZ eaZ ebZ hhZ hZ_chk)

/-- 13. Joint `nonzero` and `signedBounds` for scaled split-buffer tables with monic-extension
modular-inverse scalar certificates at `S_sc = a.degree * pwr_sp`. -/
theorem monicInverse_and_scaledSplit_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb b_G b_Z : ZB)
    (f_G H_G f_Z H_Z : PTm 2)
    (d_G F_G q_G N_G x_G y_G e_G d_Z F_Z q_Z N_Z x_Z y_Z e_Z : PTm 1)
    (B_P B_Q G_aux m_G r d_out pwr_sp N C : PTm 1)
    (u_D v_P v_Q f_aux g_G_aux : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.scaledSplitGramChecks a_zb (fees I_zb one a.degree) (a.degree * pwr_sp)
      B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G_aux r d_out (a.degree * pwr_sp) N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hdG : Δ ⊢[PRAAx] le one d_G) (heG : Δ ⊢[PRAAx] le one e_G)
    (lenG : Δ ⊢[PRAAx] length F_G ≐ d_G * a.degree)
    (hfG : Δ ⊢[PRAAx] rowShape F_G (d_G * a.degree) zero)
    (hrG : Δ ⊢[PRAAx] shapes f_G (d_G * a.degree) N_G x_G)
    (hG_chk : Δ ⊢[PRAAx] monicInverseScalarChecks (fees G_zb one a.degree) b_G f_G H_G
      d_G a.degree pwr_sp F_G q_G N_G x_G y_G e_G N (var 0))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (heZ : Δ ⊢[PRAAx] le one e_Z)
    (lenZ : Δ ⊢[PRAAx] length F_Z ≐ d_Z * a.degree)
    (hfZ : Δ ⊢[PRAAx] rowShape F_Z (d_Z * a.degree) zero)
    (hrZ : Δ ⊢[PRAAx] shapes f_Z (d_Z * a.degree) N_Z x_Z)
    (hZ_chk : Δ ⊢[PRAAx] monicInverseScalarChecks (fees Z_zb one a.degree) b_Z f_Z H_Z
      d_Z a.degree pwr_sp F_Z q_Z N_Z x_Z y_Z e_Z N (var 0)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withConstantScalars q_G q_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend (a.degree * pwr_sp)) N C (var 0))
        C (fc.q r) (a.degree * pwr_sp) fm.degree := by
  let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux (var 0) N r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    q_G q_Z r (a.degree * pwr_sp) N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (_root_.LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates.scaledSplitGramChecks_to_columnShift
      a_zb (fees I_zb one a.degree) (a.degree * pwr_sp) u_D v_P v_Q f_aux g_G_aux
      r a.modulus a.degree a.left a.right B_P B_Q G_aux m_G
      a.rowCount a.columnCount a.entryDegree d_out (a.degree * pwr_sp) N (var 0) hm hr hD_chk)
    (monicInverseScalarChecks_to_scalarValChecks (fees G_zb one a.degree) b_G f_G H_G
      d_G a.degree pwr_sp F_G q_G N_G x_G y_G e_G N (var 0) hdG hm heG lenG hfG hrG hG_chk)
    (monicInverseScalarChecks_to_scalarValChecks (fees Z_zb one a.degree) b_Z f_Z H_Z
      d_Z a.degree pwr_sp F_Z q_Z N_Z x_Z y_Z e_Z N (var 0) hdZ hm heZ lenZ hfZ hrZ hZ_chk)

/-- 14. Nonvanishing of `((withScaledSplitTables ...).withProductRatioScalars ...).q r`. -/
theorem productRatio_q_nonzero (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out : PTm n)
    (h_G h_Z : PTm 2) (a_G b_G N_G u_G a_Z b_Z N_Z u_Z : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD_rk : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).D)
    (haG : Γ ⊢[PRAAx] nonzero a_G) (hbG : Γ ⊢[PRAAx] nonzero b_G) (hhG : Γ ⊢[PRAAx] regular h_G N_G u_G)
    (haZ : Γ ⊢[PRAAx] nonzero a_Z) (hbZ : Γ ⊢[PRAAx] nonzero b_Z) (hhZ : Γ ⊢[PRAAx] regular h_Z N_Z u_Z) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] nonzero ((fm.withProductRatioScalars h_G h_Z a_G b_G N_G u_G a_Z b_Z N_Z u_Z).q r) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).constScalars_q_nonzero
    (productRatio h_G a_G b_G N_G u_G) (productRatio h_Z a_Z b_Z N_Z u_Z) r hm hD_rk
    (productRatio_nonzero h_G a_G b_G N_G u_G haG hbG hhG)
    (productRatio_nonzero h_Z a_Z b_Z N_Z u_Z haZ hbZ hhZ)

/-- 15. All three factor `norms` for scaled split-buffer tables with product-ratio scalars. -/
theorem productRatioScaledSplit_norms_of_strict (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out D : PTm n)
    (h_G h_Z : PTm 2) (a_G b_G N_G u_G a_Z b_Z N_Z u_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (hqG_cap : Γ ⊢[PRAAx] bounded (embed (productRatio h_G a_G b_G N_G u_G))
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
    (hqZ_cap : Γ ⊢[PRAAx] bounded (embed (productRatio h_Z a_Z b_Z N_Z u_Z))
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withProductRatioScalars h_G h_Z a_G b_G N_G u_G a_Z b_Z N_Z u_Z).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).constScalars_norms_of_strict
    (productRatio h_G a_G b_G N_G u_G) (productRatio h_Z a_Z b_Z N_Z u_Z)
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hqG_cap hqZ_cap

/-- 16. Logarithmic bound for scaled split-buffer tables with product-ratio scalars. -/
theorem productRatioScaledSplit_log_of_strict (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out P D : PTm n)
    (h_G h_Z : PTm 2) (a_G b_G N_G u_G a_Z b_Z N_Z u_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (hD_rk : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).D)
    (haG : Γ ⊢[PRAAx] nonzero a_G) (hbG : Γ ⊢[PRAAx] nonzero b_G) (hhG : Γ ⊢[PRAAx] regular h_G N_G u_G)
    (haZ : Γ ⊢[PRAAx] nonzero a_Z) (hbZ : Γ ⊢[PRAAx] nonzero b_Z) (hhZ : Γ ⊢[PRAAx] regular h_Z N_Z u_Z)
    (hqG_cap : Γ ⊢[PRAAx] bounded (embed (productRatio h_G a_G b_G N_G u_G))
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
    (hqZ_cap : Γ ⊢[PRAAx] bounded (embed (productRatio h_Z a_Z b_Z N_Z u_Z))
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] logBound ((fm.withProductRatioScalars h_G h_Z a_G b_G N_G u_G a_Z b_Z N_Z u_Z).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).constScalars_log_of_strict
    (productRatio h_G a_G b_G N_G u_G) (productRatio h_Z a_Z b_Z N_Z u_Z)
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (productRatio_nonzero h_G a_G b_G N_G u_G haG hbG hhG)
    (productRatio_nonzero h_Z a_Z b_Z N_Z u_Z haZ hbZ hhZ)
    hD_rk
    hqG_cap hqZ_cap

/-- 17. All three factor `norms` for scaled split-buffer tables with constant scalars `(q_G, q_Z)`. -/
theorem monicInverseScaledSplit_norms_of_strict (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out D q_G q_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (hqG_cap : Γ ⊢[PRAAx] bounded (embed q_G)
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
    (hqZ_cap : Γ ⊢[PRAAx] bounded (embed q_Z)
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withConstantScalars q_G q_Z).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).constScalars_norms_of_strict
    q_G q_Z r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hqG_cap hqZ_cap

#print axioms productRatio_and_scaledSplit_settled_at
#print axioms monicInverse_and_scaledSplit_settled_at
#print axioms productRatio_q_nonzero
#print axioms productRatioScaledSplit_norms_of_strict
#print axioms productRatioScaledSplit_log_of_strict
#print axioms monicInverseScaledSplit_norms_of_strict

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
