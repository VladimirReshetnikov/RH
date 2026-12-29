import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.AutoDyadicRootAndFinitePartCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCyclicDivisor
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEulerQuotient
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyIntegral
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyPlaces
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuadraticDomain
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicUnitQuotient
import IPRADerivations.Foundations.FamilyPlacesAndQuadraticDomainBudgets

/-! # Cleared family-place, integral-comparison, quadratic-domain, Euler/unit-quotient, and cyclic-divisor certificates

Zero-`GRH` module extending `AutoDyadicRootAndFinitePartCertificates` with:
1. Cleared family-place modular-inverse valuation checks (`familyInverseValRow`,
   `familyInverseValChecks`, `familyInverse_val_bound`,
   `familyInverseValRow_to_scalarValRow`, `familyInverseValChecks_to_scalarValChecks`)
   via `RationalMonicFamilyPlaces.constant_of_inverse`.
2. Nonnegative scaled valuation bounds for integral monic comparisons
   (`comparison_in_lattice_scalarVal_nonneg`, `integral_comparison_scalarVal_nonneg`)
   via `RationalMonicFamilyIntegral`.
3. `X² + 1` quadratic-domain nonvanishing, regularity, fixed-point-free, and
   cyclic-divisor certificates (`quadratic_nonzero_norm`, `quadratic_regular_of_live`,
   `quadratic_free_of_nontrivial`, `quadratic_cyclic_divisor_of_quotient`) via
   `RationalMonicQuadraticDomain` and `RationalMonicCyclicDivisor`.
4. Euler-quotient Bézout unit identity (`euler_unit_bezout_at`) and unit-quotient
   evaluation (`unit_quotient_constant_eval`) via `RationalMonicEulerQuotient`
   (canonical namespace `TerminalEulerQuotient`) and `RationalMonicUnitQuotient`.

Structured into two namespaces matching Waves 25–54:
1. `LeanProofs.IPRA.Analysis.FamilyPlacesAndQuadraticDomainCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.FamilyPlacesAndQuadraticDomainCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianArctangentCayleyValues (imaginaryPoint)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner (evaluate qadd qmul qzero)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (evaluate_congr)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclicAction (difference divisor)
open _root_.LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral renaming integral → atPrime
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed scalarOne)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralCompanion (rows)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicConstant (constant)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicCyclicAction
  (divisor_of_quotient factorPower free_of_residue nontrivial_of_entry dividend)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicDivisibility (quotient)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicDomain (quadratic_domain)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap (polynomial)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
  (arg comparison comparison_in_lattice constant_of_inverse integral_comparison
   liveFactors nonzero_norm norms regular_of_live shapes valuations)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicInverseCheck (witness)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicLattice (lattice)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicQuotient (constant_by_one)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicRepresentation (regular)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicResidueUnit (modularInverseCertificate)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (multiplicationMatrix norm)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarRemainderSpecialization (scalarRows)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialGaussianEmbedding (coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero value)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder (atLeast_zero_of_integral)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding
  (determinant product)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (scalarValChecks scalarValRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEulerQuotient
  (productQuotient unit)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.FamilyPlacesAndQuadraticDomainBudgets
  (zle_neg_mul_of_eq_mul_sum_scale zle_neg_mul_zero_of_nonneg)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Per-prime certificate for cleared valuations in a common monic extension
with a modular inverse for the comparison polynomial against a constant `q`. -/
def familyInverseValRow (E_X b_fam : ZB) (f_fam H_inv y_tab : PTm 2)
    (p F q d h e P_sc N_fam x_fam x_H x_y N_sp x_sp : PTm n) : Fm PTm n :=
  rowShape (inst2 H_inv p x_H) (d * h) zero ⋏
  modularInverseCertificate p F
    (comparison f_fam F (constant q (d * h)) (d * h) N_fam x_fam e)
    (inst2 H_inv p x_H) (d * h) ⋏
  valuations f_fam b_fam p d P_sc F (d * h) N_fam x_fam (inst2 y_tab p x_y) ⋏
  (lt p N_sp ⟶ zle (ZT.ofNat e * b_fam.sum N_fam (inst2 y_tab p x_y)) (E_X.val p x_sp)) ⋏
  (le N_sp p ⟶ zle (ZT.ofNat e * b_fam.sum N_fam (inst2 y_tab p x_y)) (ZT.ofNat zero))

/-- Quantified family-place modular-inverse valuation checks up to `N_sp + den(q) + 1`. -/
def familyInverseValChecks (E_X b_fam : ZB) (f_fam H_inv y_tab : PTm 2)
    (F q d h e P_sc N_fam x_fam x_H x_y N_sp x_sp : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N_sp + succ (denominatorOf (Syn.shift q))) ⟶
    prime (var 0) ⟶
    familyInverseValRow E_X b_fam f_fam H_inv y_tab (var 0)
      (Syn.shift F) (Syn.shift q) (Syn.shift d) (Syn.shift h) (Syn.shift e)
      (Syn.shift P_sc) (Syn.shift N_fam) (Syn.shift x_fam)
      (Syn.shift x_H) (Syn.shift x_y) (Syn.shift N_sp) (Syn.shift x_sp))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Cleared family-place valuation bound from a modular inverse certificate. -/
theorem familyInverse_val_bound (b_fam : ZB) (f_fam : PTm 2)
    (p F q H d h e P_sc S_sc N_fam x_fam y_fam : PTm n) (B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h) (he : Γ ⊢[PRAAx] le one e)
    (len : Γ ⊢[PRAAx] length F ≐ d * h)
    (hf : Γ ⊢[PRAAx] rowShape F (d * h) zero)
    (rows_f : Γ ⊢[PRAAx] shapes f_fam (d * h) N_fam x_fam)
    (hP : Γ ⊢[PRAAx] h * P_sc ≐ S_sc)
    (hi : Γ ⊢[PRAAx] rowShape H (d * h) zero)
    (check : Γ ⊢[PRAAx] modularInverseCertificate p F
      (comparison f_fam F (constant q (d * h)) (d * h) N_fam x_fam e) H (d * h))
    (obs : Γ ⊢[PRAAx] valuations f_fam b_fam p d P_sc F (d * h) N_fam x_fam y_fam)
    (hsum : Γ ⊢[PRAAx] zle (ZT.ofNat e * b_fam.sum N_fam y_fam) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p q)) B :=
  zle_neg_mul_of_eq_mul_sum_scale h P_sc S_sc e (value p q) (b_fam.sum N_fam y_fam) B hP
    (constant_of_inverse hp hd hh he len hf rows_f hi check obs) hsum

/-- 2. Lift a single `familyInverseValRow` to `scalarValRow`. -/
theorem familyInverseValRow_to_scalarValRow (E_X b_fam : ZB) (f_fam H_inv y_tab : PTm 2)
    (p F q d h e P_sc S_sc N_fam x_fam x_H x_y N_sp x_sp : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h) (he : Γ ⊢[PRAAx] le one e)
    (len : Γ ⊢[PRAAx] length F ≐ d * h)
    (hf : Γ ⊢[PRAAx] rowShape F (d * h) zero)
    (rows_f : Γ ⊢[PRAAx] shapes f_fam (d * h) N_fam x_fam)
    (hP : Γ ⊢[PRAAx] h * P_sc ≐ S_sc)
    (src : Γ ⊢[PRAAx] familyInverseValRow E_X b_fam f_fam H_inv y_tab p
      F q d h e P_sc N_fam x_fam x_H x_y N_sp x_sp) :
    Γ ⊢[PRAAx] scalarValRow E_X p q S_sc N_sp x_sp := by
  have hi := src.andE₁
  have check := src.andE₂.andE₁
  have obs := src.andE₂.andE₂.andE₁
  have hlt := src.andE₂.andE₂.andE₂.andE₁
  have hge := src.andE₂.andE₂.andE₂.andE₂
  exact .andI
    (.impI (familyInverse_val_bound b_fam f_fam p F q (inst2 H_inv p x_H) d h e P_sc S_sc
      N_fam x_fam (inst2 y_tab p x_y) (E_X.val p x_sp)
      hp.wk hd.wk hh.wk he.wk len.wk hf.wk rows_f.wk hP.wk
      hi.wk check.wk obs.wk (hlt.wk.impE Prf.hyp0)))
    (.impI (familyInverse_val_bound b_fam f_fam p F q (inst2 H_inv p x_H) d h e P_sc S_sc
      N_fam x_fam (inst2 y_tab p x_y) (ZT.ofNat zero)
      hp.wk hd.wk hh.wk he.wk len.wk hf.wk rows_f.wk hP.wk
      hi.wk check.wk obs.wk (hge.wk.impE Prf.hyp0)))

/-- 3. Lift `familyInverseValChecks` to `scalarValChecks`. -/
theorem familyInverseValChecks_to_scalarValChecks (E_X b_fam : ZB) (f_fam H_inv y_tab : PTm 2)
    (F q d h e P_sc S_sc N_fam x_fam x_H x_y N_sp x_sp : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h) (he : Γ ⊢[PRAAx] le one e)
    (len : Γ ⊢[PRAAx] length F ≐ d * h)
    (hf : Γ ⊢[PRAAx] rowShape F (d * h) zero)
    (rows_f : Γ ⊢[PRAAx] shapes f_fam (d * h) N_fam x_fam)
    (hP : Γ ⊢[PRAAx] h * P_sc ≐ S_sc)
    (src : Γ ⊢[PRAAx] familyInverseValChecks E_X b_fam f_fam H_inv y_tab
      F q d h e P_sc N_fam x_fam x_H x_y N_sp x_sp) :
    Γ ⊢[PRAAx] scalarValChecks E_X q S_sc N_sp x_sp := by
  unfold scalarValChecks
  ipra_enter [hlt, hp] with [hd, hh, he, len, hf, rows_f, hP]
  have r_cur := (src.allOpen.wk.wk.impE hlt).impE hp
  exact familyInverseValRow_to_scalarValRow E_X b_fam f_fam H_inv y_tab (var 0)
    (Syn.shift F) (Syn.shift q) (Syn.shift d) (Syn.shift h) (Syn.shift e)
    (Syn.shift P_sc) (Syn.shift S_sc) (Syn.shift N_fam) (Syn.shift x_fam)
    (Syn.shift x_H) (Syn.shift x_y) (Syn.shift N_sp) (Syn.shift x_sp)
    hp hd hh he len hf rows_f hP r_cur

/-- 4. Nonvanishing and nonpositive scaled valuation for a lattice-preserving monic comparison. -/
theorem comparison_in_lattice_scalarVal_nonneg (f_fam : PTm 2)
    (p F A B m N_fam x_fam e_exp S_sc : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hs : Γ ⊢[PRAAx] shapes f_fam m N_fam x_fam)
    (base : Γ ⊢[PRAAx] rationalEq (norm F A m) B)
    (reduced : Γ ⊢[PRAAx] lattice p F (comparison f_fam F A m N_fam x_fam e_exp) m)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (comparison f_fam F A m N_fam x_fam e_exp) m)) :
    let R := multiply B (power (product (norms f_fam) N_fam (arg F m x_fam)) e_exp)
    Γ ⊢[PRAAx] nonzero R ⋏ zle (-(ZT.ofNat S_sc * value p R)) (ZT.ofNat zero) := by
  intro R
  have h := comparison_in_lattice hp hm len hf ha hs base reduced hn
  have hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p R) :=
    (atLeast_zero_of_integral hp h.andE₂).impE h.andE₁
  exact .andI h.andE₁ (zle_neg_mul_zero_of_nonneg S_sc (value p R) hv)

/-- 5. Nonvanishing and nonpositive scaled valuation from integral modulus and comparison rows. -/
theorem integral_comparison_scalarVal_nonneg (f_fam : PTm 2)
    (p F A B m N_fam x_fam e_exp S_sc : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hs : Γ ⊢[PRAAx] shapes f_fam m N_fam x_fam)
    (base : Γ ⊢[PRAAx] rationalEq (norm F A m) B)
    (modulus : Γ ⊢[PRAAx] rows p F m)
    (reduced : Γ ⊢[PRAAx] rows p (comparison f_fam F A m N_fam x_fam e_exp) m)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (comparison f_fam F A m N_fam x_fam e_exp) m)) :
    let R := multiply B (power (product (norms f_fam) N_fam (arg F m x_fam)) e_exp)
    Γ ⊢[PRAAx] nonzero R ⋏ zle (-(ZT.ofNat S_sc * value p R)) (ZT.ofNat zero) := by
  intro R
  have h := integral_comparison hp hm len hf ha hs base modulus reduced hn
  have hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p R) :=
    (atLeast_zero_of_integral hp h.andE₂).impE h.andE₁
  exact .andI h.andE₁ (zle_neg_mul_zero_of_nonneg S_sc (value p R) hv)

/-- 6. Norm nonvanishing in the quadratic field `X² + 1` with no external separating root. -/
theorem quadratic_nonzero_norm (F A : PTm n)
    (len : Γ ⊢[PRAAx] length F ≐ two) (hf : Γ ⊢[PRAAx] rowShape F two zero)
    (ha : Γ ⊢[PRAAx] rowShape A two zero)
    (a : Γ ⊢[PRAAx] embed (cell F zero zero) ≐ qzero)
    (b : Γ ⊢[PRAAx] embed (cell F one zero) ≐ qone)
    (nz : Γ ⊢[PRAAx] neg (_root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalQuotientKernel.zeroAt A two)) :
    Γ ⊢[PRAAx] nonzero (norm F A two) :=
  nonzero_norm F A two Common.one_le_two len hf ha (quadratic_domain len hf a b) nz

/-- 7. Family regularity in the quadratic field `X² + 1`. -/
theorem quadratic_regular_of_live (F N_fam x_fam : PTm n) (f_fam : PTm 2)
    (len : Γ ⊢[PRAAx] length F ≐ two) (hf : Γ ⊢[PRAAx] rowShape F two zero)
    (a : Γ ⊢[PRAAx] embed (cell F zero zero) ≐ qzero)
    (b : Γ ⊢[PRAAx] embed (cell F one zero) ≐ qone)
    (hs : Γ ⊢[PRAAx] shapes f_fam two N_fam x_fam)
    (nz : Γ ⊢[PRAAx] liveFactors f_fam two N_fam x_fam) :
    Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalProductValues.regular
      (norms f_fam) N_fam (arg F two x_fam) :=
  regular_of_live Common.one_le_two len hf (quadratic_domain len hf a b) hs nz

/-- 8. Fixed-point-free determinant nonvanishing in `X² + 1` from a nonidentity entry. -/
theorem quadratic_free_of_nontrivial (F G i : PTm n)
    (len : Γ ⊢[PRAAx] length F ≐ two) (hf : Γ ⊢[PRAAx] rowShape F two zero)
    (hg : Γ ⊢[PRAAx] rowShape G two zero)
    (a : Γ ⊢[PRAAx] embed (cell F zero zero) ≐ qzero)
    (b : Γ ⊢[PRAAx] embed (cell F one zero) ≐ qone)
    (hi : Γ ⊢[PRAAx] lt i two)
    (hne : Γ ⊢[PRAAx] neg (embed (cell G i zero) ≐ embed (cell (constant scalarOne two) i zero))) :
    Γ ⊢[PRAAx] nonzero (determinant (difference (multiplicationMatrix F G two) two) two) :=
  free_of_residue Common.one_le_two len hf hg (quadratic_domain len hf a b)
    (nontrivial_of_entry hi hne)

/-- 9. Cyclic divisor integrality in `X² + 1` directly from a quotient lattice witness. -/
theorem quadratic_cyclic_divisor_of_quotient (p F G R i_ent x_val T e_exp i_exp : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (len : Γ ⊢[PRAAx] length F ≐ two) (hf : Γ ⊢[PRAAx] rowShape F two zero)
    (hg : Γ ⊢[PRAAx] rowShape G two zero) (hr : Γ ⊢[PRAAx] rowShape R two zero)
    (a : Γ ⊢[PRAAx] embed (cell F zero zero) ≐ qzero)
    (b : Γ ⊢[PRAAx] embed (cell F one zero) ≐ qone)
    (hi : Γ ⊢[PRAAx] lt i_ent two)
    (hne : Γ ⊢[PRAAx] neg (embed (cell G i_ent zero) ≐ embed (cell (constant scalarOne two) i_ent zero)))
    (hx : Γ ⊢[PRAAx] nonzero x_val) (eq_r : Γ ⊢[PRAAx] rationalEq (norm F R two) x_val)
    (q_lat : Γ ⊢[PRAAx] lattice p F
      (quotient F (dividend p F G two T e_exp) (factorPower p F R two T i_exp) two) two) :
    Γ ⊢[PRAAx] atPrime p (divisor p (multiplicationMatrix F G two) two x_val T e_exp i_exp) :=
  divisor_of_quotient hp Common.one_le_two len hf hg hr
    (quadratic_free_of_nontrivial F G i_ent len hf hg a b hi hne) hx eq_r q_lat

/-- 10. Euler-quotient Bézout unit identity at any point `z`. -/
theorem euler_unit_bezout_at (F G m z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (rank : Γ ⊢[PRAAx] regular (multiplicationMatrix F G m) m) :
    let H := witness F G m
    Γ ⊢[PRAAx] qmul (evaluate (scalarRows G m) z) (evaluate (scalarRows H m) z) ≐
      qadd (qmul (evaluate (polynomial F m) z) (evaluate (productQuotient F G H m) z))
        (evaluate (_root_.LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction.constant qone m) z) :=
  unit F G m z hm len hf hg rank

/-- 11. Unit-quotient evaluation of a constant polynomial row at any point `z`. -/
theorem unit_quotient_constant_eval (F q m z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] evaluate (coefficients (_root_.LeanProofs.IPRA.Analysis.RationalMonicQuotient.quotient F (constant q m) (constant scalarOne m) m) m) z ≐
      embed q :=
  constant_by_one q z hm len hf

#print axioms familyInverse_val_bound
#print axioms familyInverseValRow_to_scalarValRow
#print axioms familyInverseValChecks_to_scalarValChecks
#print axioms comparison_in_lattice_scalarVal_nonneg
#print axioms integral_comparison_scalarVal_nonneg
#print axioms quadratic_nonzero_norm
#print axioms quadratic_regular_of_live
#print axioms quadratic_free_of_nontrivial
#print axioms quadratic_cyclic_divisor_of_quotient
#print axioms euler_unit_bezout_at
#print axioms unit_quotient_constant_eval

end LeanProofs.IPRA.Analysis.FamilyPlacesAndQuadraticDomainCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.FamilyPlacesAndQuadraticDomainCertificates
  (familyInverseValChecks familyInverseValChecks_to_scalarValChecks)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalDyadicRounding (scalar)
open _root_.LeanProofs.IPRA.Analysis.RationalFiniteProduct (product)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct (shapes)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalProductNormalization (rootB rootT)
open _root_.LeanProofs.IPRA.Analysis.ShortLongSplitAndGraphBasisCertificates
  (shortLongGramChecks_to_columnShift)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

/-- 12. Direct `nonzero` and `signedBounds` on `a.withConstantScalars q_G q_Z` from
`shortLongGramChecks` and `familyInverseValChecks` for both scalars. -/
theorem shortLong_and_familyInverse_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb b_G b_Z : ZB)
    (f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab : PTm 2)
    (q_G q_Z F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
     F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
     r S N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S u_D r S N (var 0))
    (hdG : Δ ⊢[PRAAx] le one d_G) (hhG : Δ ⊢[PRAAx] le one h_G) (heG : Δ ⊢[PRAAx] le one e_G)
    (hlenG : Δ ⊢[PRAAx] length F_G ≐ d_G * h_G) (hfG : Δ ⊢[PRAAx] rowShape F_G (d_G * h_G) zero)
    (hrowsG : Δ ⊢[PRAAx] shapes f_G_fam (d_G * h_G) N_G_fam x_G_fam) (hPG : Δ ⊢[PRAAx] h_G * P_G ≐ S)
    (hG_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees G_zb one a.degree) b_G f_G_fam H_G_inv y_G_tab
      F_G q_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y N (var 0))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hhZ : Δ ⊢[PRAAx] le one h_Z) (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hlenZ : Δ ⊢[PRAAx] length F_Z ≐ d_Z * h_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z (d_Z * h_Z) zero)
    (hrowsZ : Δ ⊢[PRAAx] shapes f_Z_fam (d_Z * h_Z) N_Z_fam x_Z_fam) (hPZ : Δ ⊢[PRAAx] h_Z * P_Z ≐ S)
    (hZ_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees Z_zb one a.degree) b_Z f_Z_fam H_Z_inv y_Z_tab
      F_Z q_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withConstantScalars q_G q_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb q_G q_Z r S N C u_D
    hN hm hr hD_rk hqG_nz hqZ_nz
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S N (var 0) hD_chk)
    (familyInverseValChecks_to_scalarValChecks (fees G_zb one a.degree) b_G f_G_fam H_G_inv y_G_tab
      F_G q_G d_G h_G e_G P_G S N_G_fam x_G_fam x_G_H x_G_y N (var 0)
      hdG hhG heG hlenG hfG hrowsG hPG hG_chk)
    (familyInverseValChecks_to_scalarValChecks (fees Z_zb one a.degree) b_Z f_Z_fam H_Z_inv y_Z_tab
      F_Z q_Z d_Z h_Z e_Z P_Z S N_Z_fam x_Z_fam x_Z_H x_Z_y N (var 0)
      hdZ hhZ heZ hlenZ hfZ hrowsZ hPZ hZ_chk)

/-- 13. Specialization of `shortLong_and_familyInverse_settled_at` to finite-product constant scalars. -/
theorem shortLong_and_familyInverse_autoRootProduct_settled_at {Δ : List (Fm PTm 1)}
    (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb b_G b_Z : ZB)
    (f_G_prod f_Z_prod f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab : PTm 2)
    (N_G_prod N_Z_prod F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
     F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
     r S N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero (product f_G_prod N_G_prod (var 0)))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (product f_Z_prod N_Z_prod (var 0)))
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S u_D r S N (var 0))
    (hdG : Δ ⊢[PRAAx] le one d_G) (hhG : Δ ⊢[PRAAx] le one h_G) (heG : Δ ⊢[PRAAx] le one e_G)
    (hlenG : Δ ⊢[PRAAx] length F_G ≐ d_G * h_G) (hfG : Δ ⊢[PRAAx] rowShape F_G (d_G * h_G) zero)
    (hrowsG : Δ ⊢[PRAAx] shapes f_G_fam (d_G * h_G) N_G_fam x_G_fam) (hPG : Δ ⊢[PRAAx] h_G * P_G ≐ S)
    (hG_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees G_zb one a.degree) b_G f_G_fam H_G_inv y_G_tab
      F_G (product f_G_prod N_G_prod (var 0)) d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y N (var 0))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hhZ : Δ ⊢[PRAAx] le one h_Z) (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hlenZ : Δ ⊢[PRAAx] length F_Z ≐ d_Z * h_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z (d_Z * h_Z) zero)
    (hrowsZ : Δ ⊢[PRAAx] shapes f_Z_fam (d_Z * h_Z) N_Z_fam x_Z_fam) (hPZ : Δ ⊢[PRAAx] h_Z * P_Z ≐ S)
    (hZ_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees Z_zb one a.degree) b_Z f_Z_fam H_Z_inv y_Z_tab
      F_Z (product f_Z_prod N_Z_prod (var 0)) d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withConstantScalars (product f_G_prod N_G_prod (var 0)) (product f_Z_prod N_Z_prod (var 0))
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S a.degree :=
  a.shortLong_and_familyInverse_settled_at a_zb I_zb G_zb Z_zb b_G b_Z
    f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab
    (product f_G_prod N_G_prod (var 0)) (product f_Z_prod N_Z_prod (var 0))
    F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
    F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
    r S N C u_D hN hm hr hD_rk hqG_nz hqZ_nz hD_chk
    hdG hhG heG hlenG hfG hrowsG hPG hG_chk
    hdZ hhZ heZ hlenZ hfZ hrowsZ hPZ hZ_chk

/-- 14. Combined finite-place settlement and `logBound` on `a.withConstantScalars q_G q_Z`
using `familyInverseValChecks`. -/
theorem direct_familyInverse_log_of_strict {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb b_G b_Z : ZB)
    (f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab : PTm 2)
    (q_G q_Z F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
     F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
     r S D N C : PTm 1) (u_D : ZT 2)
    (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hqG_cap : Δ ⊢[PRAAx] bounded (embed q_G)
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hqZ_cap : Δ ⊢[PRAAx] bounded (embed q_Z)
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S u_D r S N (var 0))
    (hdG : Δ ⊢[PRAAx] le one d_G) (hhG : Δ ⊢[PRAAx] le one h_G) (heG : Δ ⊢[PRAAx] le one e_G)
    (hlenG : Δ ⊢[PRAAx] length F_G ≐ d_G * h_G) (hfG : Δ ⊢[PRAAx] rowShape F_G (d_G * h_G) zero)
    (hrowsG : Δ ⊢[PRAAx] shapes f_G_fam (d_G * h_G) N_G_fam x_G_fam) (hPG : Δ ⊢[PRAAx] h_G * P_G ≐ S)
    (hG_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees G_zb one a.degree) b_G f_G_fam H_G_inv y_G_tab
      F_G q_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y N (var 0))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hhZ : Δ ⊢[PRAAx] le one h_Z) (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hlenZ : Δ ⊢[PRAAx] length F_Z ≐ d_Z * h_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z (d_Z * h_Z) zero)
    (hrowsZ : Δ ⊢[PRAAx] shapes f_Z_fam (d_Z * h_Z) N_Z_fam x_Z_fam) (hPZ : Δ ⊢[PRAAx] h_Z * P_Z ≐ S)
    (hZ_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees Z_zb one a.degree) b_Z f_Z_fam H_Z_inv y_Z_tab
      F_Z q_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withConstantScalars q_G q_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S a.degree ⋏
      logBound (fc.q r) S D (ZT.ofNat (a.degree * S) * b.padded.arch (a.auxiliary r)) := by
  have hfin := a.shortLong_and_familyInverse_settled_at a_zb I_zb G_zb Z_zb b_G b_Z
    f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab q_G q_Z
    F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
    F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
    r S N C u_D hN hm hr hD_rk hqG_nz hqZ_nz hD_chk
    hdG hhG heG hlenG hfG hrowsG hPG hG_chk
    hdZ hhZ heZ hlenZ hfZ hrowsZ hPZ hZ_chk
  have hlog := a.constScalars_log_of_strict q_G q_Z r S D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk hqG_cap hqZ_cap
  exact .andI hfin.andE₁ (.andI hfin.andE₂ hlog)

/-- 15. Combined finite-place settlement and `logBound` for automatic dyadic-root products
with `familyInverseValChecks`. -/
theorem direct_familyInverse_autoRootProduct_log_of_scalar {Δ : List (Fm PTm 1)}
    (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb b_G b_Z : ZB)
    (f_G_prod f_Z_prod f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab : PTm 2)
    (e_G_rt N_G_prod U_G V_G e_Z_rt N_Z_prod U_Z V_Z
     F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
     F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
     r S D N C : PTm 1) (u_D : ZT 2)
    (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (heG_rt : Δ ⊢[PRAAx] le one e_G_rt)
    (hqG_nz : Δ ⊢[PRAAx] nonzero (product f_G_prod N_G_prod (var 0)))
    (hVG_in : Δ ⊢[PRAAx] le one V_G)
    (hcap_cG : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f_G_prod e_G_rt) (rootB f_G_prod e_G_rt)) N_G_prod (var 0))) U_G V_G)
    (hcrossG : Δ ⊢[PRAAx] le (pw U_G e_G_rt * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G e_G_rt))
    (heZ_rt : Δ ⊢[PRAAx] le one e_Z_rt)
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (product f_Z_prod N_Z_prod (var 0)))
    (hVZ_in : Δ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f_Z_prod e_Z_rt) (rootB f_Z_prod e_Z_rt)) N_Z_prod (var 0))) U_Z V_Z)
    (hcrossZ : Δ ⊢[PRAAx] le (pw U_Z e_Z_rt * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * pw V_Z e_Z_rt))
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S u_D r S N (var 0))
    (hdG : Δ ⊢[PRAAx] le one d_G) (hhG : Δ ⊢[PRAAx] le one h_G) (heG : Δ ⊢[PRAAx] le one e_G)
    (hlenG : Δ ⊢[PRAAx] length F_G ≐ d_G * h_G) (hfG : Δ ⊢[PRAAx] rowShape F_G (d_G * h_G) zero)
    (hrowsG : Δ ⊢[PRAAx] shapes f_G_fam (d_G * h_G) N_G_fam x_G_fam) (hPG : Δ ⊢[PRAAx] h_G * P_G ≐ S)
    (hG_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees G_zb one a.degree) b_G f_G_fam H_G_inv y_G_tab
      F_G (product f_G_prod N_G_prod (var 0)) d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y N (var 0))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hhZ : Δ ⊢[PRAAx] le one h_Z) (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hlenZ : Δ ⊢[PRAAx] length F_Z ≐ d_Z * h_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z (d_Z * h_Z) zero)
    (hrowsZ : Δ ⊢[PRAAx] shapes f_Z_fam (d_Z * h_Z) N_Z_fam x_Z_fam) (hPZ : Δ ⊢[PRAAx] h_Z * P_Z ≐ S)
    (hZ_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees Z_zb one a.degree) b_Z f_Z_fam H_Z_inv y_Z_tab
      F_Z (product f_Z_prod N_Z_prod (var 0)) d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withConstantScalars (product f_G_prod N_G_prod (var 0)) (product f_Z_prod N_Z_prod (var 0))
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S a.degree ⋏
      logBound (fc.q r) S D (ZT.ofNat (a.degree * S) * b.padded.arch (a.auxiliary r)) := by
  have hfin := a.shortLong_and_familyInverse_autoRootProduct_settled_at a_zb I_zb G_zb Z_zb b_G b_Z
    f_G_prod f_Z_prod f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab
    N_G_prod N_Z_prod F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
    F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
    r S N C u_D hN hm hr hD_rk hqG_nz hqZ_nz hD_chk
    hdG hhG heG hlenG hfG hrowsG hPG hG_chk
    hdZ hhZ heZ hlenZ hfZ hrowsZ hPZ hZ_chk
  have hlog := a.direct_autoRootProduct_log_of_scalar r S D e_G_rt N_G_prod U_G V_G
    e_Z_rt N_Z_prod U_Z V_Z f_G_prod f_Z_prod b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hD_rk heG_rt hqG_nz hVG_in hcap_cG hcrossG
    heZ_rt hqZ_nz hVZ_in hcap_cZ hcrossZ
  exact .andI hfin.andE₁ (.andI hfin.andE₂ hlog)

/-- 16. Lift `shortLong_and_familyInverse_settled_at` to scaled split-buffer tables. -/
theorem familyInverseScaledSplit_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (B_P B_Q G_aux m_G : PTm 1) (f_aux : ZT 2) (x N_sp_t r_t d_out : PTm 1)
    (a_zb I_zb G_zb Z_zb b_G b_Z : ZB)
    (f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab : PTm 2)
    (q_G q_Z F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
     F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
     r S N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N_sp_t r_t d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N_sp_t r_t d_out).D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hD_chk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N_sp_t r_t d_out).shortLongGramChecks
      a_zb (fees I_zb one a.degree) S u_D r S N (var 0))
    (hdG : Δ ⊢[PRAAx] le one d_G) (hhG : Δ ⊢[PRAAx] le one h_G) (heG : Δ ⊢[PRAAx] le one e_G)
    (hlenG : Δ ⊢[PRAAx] length F_G ≐ d_G * h_G) (hfG : Δ ⊢[PRAAx] rowShape F_G (d_G * h_G) zero)
    (hrowsG : Δ ⊢[PRAAx] shapes f_G_fam (d_G * h_G) N_G_fam x_G_fam) (hPG : Δ ⊢[PRAAx] h_G * P_G ≐ S)
    (hG_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees G_zb one a.degree) b_G f_G_fam H_G_inv y_G_tab
      F_G q_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y N (var 0))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hhZ : Δ ⊢[PRAAx] le one h_Z) (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hlenZ : Δ ⊢[PRAAx] length F_Z ≐ d_Z * h_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z (d_Z * h_Z) zero)
    (hrowsZ : Δ ⊢[PRAAx] shapes f_Z_fam (d_Z * h_Z) N_Z_fam x_Z_fam) (hPZ : Δ ⊢[PRAAx] h_Z * P_Z ≐ S)
    (hZ_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees Z_zb one a.degree) b_Z f_Z_fam H_Z_inv y_Z_tab
      F_Z q_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y N (var 0)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N_sp_t r_t d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withConstantScalars q_G q_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S fm.degree :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N_sp_t r_t d_out).shortLong_and_familyInverse_settled_at
    a_zb I_zb G_zb Z_zb b_G b_Z f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab
    q_G q_Z F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
    F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
    r S N C u_D hN hm hr hD_rk hqG_nz hqZ_nz hD_chk
    hdG hhG heG hlenG hfG hrowsG hPG hG_chk
    hdZ hhZ heZ hlenZ hfZ hrowsZ hPZ hZ_chk

/-- 17. Lift `shortLong_and_familyInverse_settled_at` to binary-addressed tables. -/
theorem familyInverseBinaryAddressed_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G : PTm 1)
    (f_aux : ZT 2) (x N_sp_t r_t d_out : PTm 1)
    (a_zb I_zb G_zb Z_zb b_G b_Z : ZB)
    (f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab : PTm 2)
    (q_G q_Z F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
     F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
     r S N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N_sp_t r_t d_out).fullRankOf
      (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N_sp_t r_t d_out).D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hD_chk : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N_sp_t r_t d_out).shortLongGramChecks
      a_zb (fees I_zb one a.degree) S u_D r S N (var 0))
    (hdG : Δ ⊢[PRAAx] le one d_G) (hhG : Δ ⊢[PRAAx] le one h_G) (heG : Δ ⊢[PRAAx] le one e_G)
    (hlenG : Δ ⊢[PRAAx] length F_G ≐ d_G * h_G) (hfG : Δ ⊢[PRAAx] rowShape F_G (d_G * h_G) zero)
    (hrowsG : Δ ⊢[PRAAx] shapes f_G_fam (d_G * h_G) N_G_fam x_G_fam) (hPG : Δ ⊢[PRAAx] h_G * P_G ≐ S)
    (hG_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees G_zb one a.degree) b_G f_G_fam H_G_inv y_G_tab
      F_G q_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y N (var 0))
    (hdZ : Δ ⊢[PRAAx] le one d_Z) (hhZ : Δ ⊢[PRAAx] le one h_Z) (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hlenZ : Δ ⊢[PRAAx] length F_Z ≐ d_Z * h_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z (d_Z * h_Z) zero)
    (hrowsZ : Δ ⊢[PRAAx] shapes f_Z_fam (d_Z * h_Z) N_Z_fam x_Z_fam) (hPZ : Δ ⊢[PRAAx] h_Z * P_Z ≐ S)
    (hZ_chk : Δ ⊢[PRAAx] familyInverseValChecks (fees Z_zb one a.degree) b_Z f_Z_fam H_Z_inv y_Z_tab
      F_Z q_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y N (var 0)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N_sp_t r_t d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withConstantScalars q_G q_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S) N C (var 0)) C (fc.q r) S fm.degree := by
  let a' : CorrectedGramData 1 :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.familyInverseScaledSplit_settled_at B_P B_Q G_aux m_G f_aux x N_sp_t r_t d_out
    a_zb I_zb G_zb Z_zb b_G b_Z f_G_fam H_G_inv y_G_tab f_Z_fam H_Z_inv y_Z_tab
    q_G q_Z F_G d_G h_G e_G P_G N_G_fam x_G_fam x_G_H x_G_y
    F_Z d_Z h_Z e_Z P_Z N_Z_fam x_Z_fam x_Z_H x_Z_y
    r S N C u_D hN hm hr hD_rk hqG_nz hqZ_nz hD_chk
    hdG hhG heG hlenG hfG hrowsG hPG hG_chk
    hdZ hhZ heZ hlenZ hfZ hrowsZ hPZ hZ_chk

#print axioms shortLong_and_familyInverse_settled_at
#print axioms shortLong_and_familyInverse_autoRootProduct_settled_at
#print axioms direct_familyInverse_log_of_strict
#print axioms direct_familyInverse_autoRootProduct_log_of_scalar
#print axioms familyInverseScaledSplit_settled_at
#print axioms familyInverseBinaryAddressed_settled_at

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
