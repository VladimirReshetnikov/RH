import IPRADerivations.Algebra.FiniteSeries.TowerPowerBasis
import IPRADerivations.Algebra.FiniteSeries.TowerPrescribedPoly
import IPRADerivations.Algebra.FiniteSeries.TowerFourierWordRead
import IPRADerivations.Algebra.FiniteSeries.TowerSourcePacket
import IPRADerivations.Algebra.FiniteSeries.SingleSlot
import IPRADerivations.Algebra.FiniteSeries.Distributivity
import IPRADerivations.Algebra.FiniteSeries.UnitReduction
import IPRADerivations.Algebra.FiniteSeries.UnitTail
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient
import IPRADerivations.Algebra.FiniteSeries.WordTopProduct
import IPRADerivations.Foundations.KroneckerLetters
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.UnitDivisionAgreement
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NegativeAgreement
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedAgreement
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeight

/-! # Generic First-Block Exponential Reads and the Unconditional Four-Site Degree-4 Computation

Formalizes in iPRA (outside `GRH/`, with zero open obligations, zero custom axioms, and zero
rational canonical-equality helpers) prime-power exponential-weight residues, generic first-block
`jetExponential` / `WordRead.normalizedRead` extraction, and the unconditional concrete four-site
witness at `p = 3, H = 5, D = 8, d = 4, L = 4, F = 32, k = 8`:

1. **Section 1 (`ExponentialWeightPrimeMod`)**:
   Proves `expRatio p d 0 = natCode (p^d)`, multiplicative cancellation by `natCode d` via
   `inverse_nat`, `expRatio p (d + 1) 1 = natCode (p^d)`, `scalarResidue p k (natCode a) = a mod p^k`,
   the cleared exponential weights `weight p k d 0` and `weight p k (d + 1) 1`, unit-denominator and
   negated unit-denominator residue laws (`unit_denom_residue`, `neg_unit_denom_residue`,
   `prime_scaled_neg_unit_denom_residue`), and `p^k`-multiple addition invariance
   (`p_integral_add_cleared_residue`).
2. **Section 2 (`GeneralFirstBlockNormalizedRead`)**:
   Extracts the constant entry (`jet_exponential_zero_entry`), first-block vanishing below the
   source support (`jet_exponential_vanish_below`), first-order entry
   (`jet_exponential_first_order_entry`), product with a shifted prefactor `1 + W_d`
   (`jet_mul_unit_plus_deg_d_at`), and full `WordRead.normalizedRead` reduction to cleared
   unit scaling (`first_block_normalized_read_scalar`) when `p + 1 = d`.
3. **Section 3 (`FourSiteDegreeFourRead`)**:
   Verifies via small numerals the concrete four-site witnesses (`four_site_3_pow_7`,
   `four_site_3_pow_8`, `four_site_inv4_mod_6561`, `four_site_inv25_mod_6561`,
   `four_site_word_3100_address` at index `2508`, `four_site_neg_quarter_residue` giving `4374`,
   `four_site_packed_1836_check` checking `1836`, `-1/4 + 3·(7/100) ≡ -1/25`, and
   `3^4 * 1836 ≡ 4374 ≠ 0 (mod 6561)`), instantiates `four_site_tower_root_p3_H5` and
   `tower_parameter_power_monic` (`four_site_tower_packet_p3_H5`), proves the nonvanishing routed
   degree-4 read (`four_site_degree4_routed_read_p3_H5`) and vanishing nonrouted read
   (`four_site_degree4_nonrouted_read_p3_H5`), and transports across monic presentation isomorphisms
   via `TowerPowerBasis` (`four_site_degree4_read_transport_iso`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four prime_three)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_mul' eq_of_dvd' dvd_of_eq')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word letterIndex letter_degree)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation)
open LeanProofs.IPRA.Analysis.ExponentialScalar
  (divisor expRatio clear_ratio divisor_positive weight subst_weight)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds
  (natCode natCode_congr natCode_multiply)
open LeanProofs.IPRA.Analysis.RationalArithmetic
  (add multiply negative multiply_guard)
open LeanProofs.IPRA.Analysis.RationalAlgebra
  (multiply_congr multiply_associative)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral
  (integral integral_add integral_multiply integral_negative)
open LeanProofs.IPRA.Analysis.RationalHalfNinthProductLower (add_negative_cancel)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (subst_normalize)
open LeanProofs.IPRA.Analysis.RationalNaturalFractions (unitWeight inverseNat inverse_nat)
open LeanProofs.IPRA.Analysis.RationalNormalForm (wellFormed normalize_well_formed)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
  (scalarResidue subst_scalarResidue scalar_residue scalar_residue_lt
   sDivisible sDivisible_congr sDivisible_congr_exp sDivisible_normalize sDivisible_multiply
   sDivisible_zero_exp agreesAt nat_integral natural_agreement agree_unit_division
   agree_negative_natural scalar_residue_eq_of_agreement scalar_residue_product
   residues q_agree_embed)
open LeanProofs.IPRA.Analysis.RationalSumConstants (multiply_one_right)

/-! ## Section 1: Prime-Power Exponential Weights and Rational Residues -/

section ExponentialWeightPrimeMod

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `expRatio p d 0 = natCode (p^d)` via `divisor p 0 = 1`. -/
theorem exp_ratio_zero (p d : PTm n) :
    Γ ⊢[PRAAx] expRatio p d zero ≐ natCode (pw p d) := by
  have hdiv : Γ ⊢[PRAAx] divisor p zero ≐ one := by
    unfold divisor
    exact (congrMul (pw_zero p) (fact_zero (zero : PTm n))).eqTrans (one_mul one)
  unfold expRatio natCode
  ipra_rw [Common.mul_one_right (pw p d), hdiv] using [subst_normalize, ZT.subst_ofNat]

private theorem mul_natCode_cancel (d x y : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hx : Γ ⊢[PRAAx] wellFormed x) (hy : Γ ⊢[PRAAx] wellFormed y)
    (h : Γ ⊢[PRAAx] multiply x (natCode d) ≐ multiply y (natCode d)) :
    Γ ⊢[PRAAx] x ≐ y := by
  have cancel : ∀ u : PTm n, (Γ ⊢[PRAAx] wellFormed u) →
      (Γ ⊢[PRAAx] multiply (multiply u (natCode d)) (inverseNat d) ≐ u) := fun u hu =>
    (multiply_associative u (natCode d) (inverseNat d)).eqTrans
      ((multiply_congr (.eqRefl u) (inverse_nat d hd)).eqTrans (multiply_one_right u hu))
  exact (cancel x hx).eqSymm.eqTrans ((multiply_congr h (.eqRefl (inverseNat d))).eqTrans (cancel y hy))

/-- For prime `p`, `expRatio p (d + 1) 1 = natCode (p^d)`. -/
theorem exp_ratio_one (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] expRatio p (succ d) one ≐ natCode (pw p d) := by
  have hp1 := le_trans Common.one_le_two hp.andE₁
  have hdiv : Γ ⊢[PRAAx] divisor p one ≐ p := by
    unfold divisor
    have hf1 : Γ ⊢[PRAAx] fact one ≐ one :=
      (fact_succ (zero : PTm n) zero).eqTrans
        ((congrMul (fact_zero (zero : PTm n)) (.eqRefl one)).eqTrans (one_mul one))
    exact (congrMul (pw_one p) hf1).eqTrans (Common.mul_one_right p)
  have hcl := clear_ratio p (succ d) one hp
  have heq : Γ ⊢[PRAAx] multiply (expRatio p (succ d) one) (natCode p) ≐
      multiply (natCode (pw p d)) (natCode p) := by
    refine (multiply_congr (.eqRefl _) (natCode_congr hdiv.eqSymm)).eqTrans ?_
    exact hcl.eqTrans ((natCode_congr (pw_succ p d)).eqTrans (natCode_multiply (pw p d) p).eqSymm)
  exact mul_natCode_cancel p (expRatio p (succ d) one) (natCode (pw p d)) hp1
    (normalize_well_formed _ _ (divisor_positive p one hp))
    (normalize_well_formed _ _ (le_refl one)) heq

/-- `scalarResidue p k (natCode a) = a mod p^k` for every natural `a` and prime `p`. -/
theorem scalar_residue_nat_rem (p k a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] scalarResidue p k (natCode a) ≐ rem a (pw p k) := by
  have r := residues hp (q_agree_embed hp (scalar_residue p k (natCode a) hp (nat_integral p a hp)))
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  exact (Division.div_mod_of_lt pos (scalar_residue_lt p k (natCode a) hp)).andE₂.eqSymm.eqTrans r.eqSymm

/-- `weight p k d 0 = p^d mod p^k`. -/
theorem weight_zero (p k d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] weight p k d zero ≐ rem (pw p d) (pw p k) := by
  unfold weight
  ipra_rw [exp_ratio_zero p d] using [subst_scalarResidue]
  exact scalar_residue_nat_rem p k (pw p d) hp

/-- `weight p k (d + 1) 1 = p^d mod p^k`. -/
theorem weight_one (p k d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] weight p k (succ d) one ≐ rem (pw p d) (pw p k) := by
  unfold weight
  ipra_rw [exp_ratio_one p d hp] using [subst_scalarResidue]
  exact scalar_residue_nat_rem p k (pw p d) hp

/-- Residue of `a / b` modulo `p^k` given `p ∤ b` and `b · u ≡ 1 (mod p^k)`. -/
theorem unit_denom_residue (p k a b u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] le one b) (unit : Γ ⊢[PRAAx] neg (dvd p b))
    (inv : Γ ⊢[PRAAx] rem (b * u) (pw p k) ≐ rem one (pw p k)) :
    Γ ⊢[PRAAx] integral p (unitWeight (natCode a) b) ⋏
      scalarResidue p k (unitWeight (natCode a) b) ≐ rem (u * a) (pw p k) := by
  have hdiv := agree_unit_division p k (natCode a) a b u hp hb unit inv
    (normalize_well_formed _ _ (le_refl one)) (natural_agreement hp (.eqRefl _))
  refine .andI hdiv.andE₁ ?_
  have hsr := scalar_residue_eq_of_agreement hp hdiv.andE₁ (nat_integral p (u * a) hp) hdiv.andE₂
  exact hsr.eqTrans (scalar_residue_nat_rem p k (u * a) hp)

/-- Residue of `-(a / b)` modulo `p^k` given `p ∤ b` and `b · u ≡ 1 (mod p^k)`. -/
theorem neg_unit_denom_residue (p k a b u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] le one b) (unit : Γ ⊢[PRAAx] neg (dvd p b))
    (inv : Γ ⊢[PRAAx] rem (b * u) (pw p k) ≐ rem one (pw p k)) :
    Γ ⊢[PRAAx] integral p (negative (unitWeight (natCode a) b)) ⋏
      scalarResidue p k (negative (unitWeight (natCode a) b)) ≐
        rem (pred (pw p k) * (u * a)) (pw p k) := by
  have hdiv := agree_unit_division p k (natCode a) a b u hp hb unit inv
    (normalize_well_formed _ _ (le_refl one)) (natural_agreement hp (.eqRefl _))
  have hint : Γ ⊢[PRAAx] integral p (negative (unitWeight (natCode a) b)) :=
    integral_negative p _ hp hdiv.andE₁
  have hneg := agree_negative_natural hp hdiv.andE₂
  refine .andI hint ?_
  have hsr := scalar_residue_eq_of_agreement hp hint (nat_integral p _ hp) hneg
  exact hsr.eqTrans (scalar_residue_nat_rem p _ _ hp)

/-- Residue of `p^m · (-(a / b))` modulo `p^k`. -/
theorem prime_scaled_neg_unit_denom_residue (p k m a b u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] le one b) (unit : Γ ⊢[PRAAx] neg (dvd p b))
    (inv : Γ ⊢[PRAAx] rem (b * u) (pw p k) ≐ rem one (pw p k)) :
    let w := negative (unitWeight (natCode a) b)
    let z := multiply (natCode (pw p m)) w
    Γ ⊢[PRAAx] integral p z ⋏
      scalarResidue p k z ≐ rem (pw p m * (pred (pw p k) * (u * a))) (pw p k) := by
  intro w z
  have hw := neg_unit_denom_residue p k a b u hp hb unit inv
  have hint : Γ ⊢[PRAAx] integral p z :=
    integral_multiply p _ _ hp (nat_integral p (pw p m) hp) hw.andE₁
  refine .andI hint ?_
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  have hprod := scalar_residue_product p k (natCode (pw p m)) w hp
    (nat_integral p (pw p m) hp) hw.andE₁
  have hlt_z : Γ ⊢[PRAAx] scalarResidue p k z ≐ rem (scalarResidue p k z) (pw p k) :=
    (Division.div_mod_of_lt pos (scalar_residue_lt p k z hp)).andE₂.eqSymm
  have hsr1 : Γ ⊢[PRAAx] rem (scalarResidue p k (natCode (pw p m))) (pw p k) ≐
      rem (pw p m) (pw p k) :=
    (congrAp2 remF (scalar_residue_nat_rem p k (pw p m) hp) (.eqRefl _)).eqTrans
      (Division.div_mod_of_lt pos (div_mod_at pos).andE₂).andE₂
  have hsr2 : Γ ⊢[PRAAx] rem (scalarResidue p k w) (pw p k) ≐
      rem (pred (pw p k) * (u * a)) (pw p k) :=
    (congrAp2 remF hw.andE₂ (.eqRefl _)).eqTrans
      (Division.div_mod_of_lt pos (div_mod_at pos).andE₂).andE₂
  exact hlt_z.eqTrans (hprod.eqSymm.eqTrans (rem_mul_congr_both pos hsr1 hsr2))

/-- Adding `p^k · x` (for `p`-integral `x`) preserves `p`-integrality and `scalarResidue p k`. -/
theorem p_integral_add_cleared_residue (p k x y r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y)
    (hr : Γ ⊢[PRAAx] scalarResidue p k y ≐ r) :
    let z := add (multiply (natCode (pw p k)) x) y
    Γ ⊢[PRAAx] integral p z ⋏ scalarResidue p k z ≐ r := by
  intro z
  have hmul_int : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p k)) x) :=
    integral_multiply p _ _ hp (nat_integral p (pw p k) hp) hx
  have hz_int : Γ ⊢[PRAAx] integral p z := integral_add p _ _ hp hmul_int hy
  refine .andI hz_int ?_
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  have hpk_div : Γ ⊢[PRAAx] sDivisible p k (natCode (pw p k)) :=
    sDivisible_normalize hp (le_refl one) (not_dvd_one hp.andE₁)
      (dvd_congr (zabs_ofNat (pw p k)).eqSymm (dvd_self' pos))
  have hsd_mul : Γ ⊢[PRAAx] sDivisible p k (multiply (natCode (pw p k)) x) :=
    sDivisible_congr_exp p (multiply (natCode (pw p k)) x) (add_zero k)
      (sDivisible_multiply hp hpk_div (sDivisible_zero_exp hx))
  have hcancel : Γ ⊢[PRAAx] add z (negative y) ≐ multiply (natCode (pw p k)) x :=
    add_negative_cancel (multiply (natCode (pw p k)) x) y (multiply_guard _ _)
  have hag : Γ ⊢[PRAAx] agreesAt p k z y := sDivisible_congr p k hcancel.eqSymm hsd_mul
  exact (scalar_residue_eq_of_agreement hp hz_int hy hag).eqTrans hr

end ExponentialWeightPrimeMod

/-! ## Section 2: General First-Block Exponential Entries and Normalized Word Reads -/

section GeneralFirstBlockNormalizedRead

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem jet_main_congr (p k F R S X d N A : PTm n) {j j' : PTm n} (h : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] jetMainTerm p k F R S X d N A j ≐ jetMainTerm p k F R S X d N A j' := by
  ipra_rw [h] using [subst_jetMainTerm]

private theorem jet_unit_at_succ (q F R S N i : PTm n) (hi : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] entry (jetUnit q F R S N) (succ i) ≐ coeffZero q F :=
  (sequence_decode constantBody hi).eqTrans (constant_succ q F (coeffUnit q F R S) i)

private theorem jet_main_zero_higher (p k F R S X d N A i : PTm n)
    (hi : Γ ⊢[PRAAx] lt zero i) (hN : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetMainTerm p k F R S X d N A zero) i ≐ coeffZero (pw p k) F := by
  let q := pw p k
  have hsi : Γ ⊢[PRAAx] i ≐ succ (pred i) := Common.pos_of_one_le hi
  have hsN : Γ ⊢[PRAAx] lt (succ (pred i)) N := lt_congr hsi (.eqRefl N) hN
  have hju : Γ ⊢[PRAAx] entry (jetUnit q F R S N) i ≐ coeffZero q F :=
    (entry_congr (.eqRefl _) hsi).eqTrans (jet_unit_at_succ q F R S N (pred i) hsN)
  unfold jetMainTerm jetPiece
  refine (jet_scale_at q F N _ _ i hN).eqTrans ?_
  refine (scalar_right_congr q F _ ((jet_act_at q F R S N _ _ i hN).eqTrans ?_)).eqTrans
    (scalar_zero_vec q F _)
  refine (mul_pair_congr q F R S (.eqRefl _)
    ((entry_congr (jet_power_zero q F R S N A) (.eqRefl i)).eqTrans hju)).eqTrans ?_
  exact empty_product q F R S _

/-- Constant (`0`-th) entry of `jetExponential p k F R S X d N A m` when `A` has no constant term. -/
theorem jet_exponential_zero_entry (p k F R S X d N A a m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hN : Γ ⊢[PRAAx] lt zero N) (ha : Γ ⊢[PRAAx] le one a)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a) :
    Γ ⊢[PRAAx] entry (jetExponential p k F R S X d N A m) zero ≐
      coeffScale (pw p k) F (weight p k d zero) (coeffUnit (pw p k) F R S) := by
  let q := pw p k
  have posq := le_trans Common.one_le_two hq
  refine (jet_sum_at jetMainBody q F N (succ m) (jetMainData p k F R S X d N A) zero hN).eqTrans ?_
  have hslot : Γ ⊢[PRAAx] coeffSum (jetSlice jetMainBody) (pw p k) F (succ m)
      (pairT zero (jetMainData p k F R S X d N A)) ≐
      coeffAdd (pw p k) F (coeffZero (pw p k) F) (inst2 (jetSlice jetMainBody) zero
        (pairT zero (jetMainData p k F R S X d N A))) := by
    refine fold_single_slot (jetSlice jetMainBody) (pw p k) F (succ m) _ zero posq (Common.one_le_succ m) ?_
    ipra_enter [hj, hne] with [hN, ha, hA] using [subst_jetVanish, subst_jetMainData, pw]
    ipra_scope j sh Δ shifting [p, k, F, R, S, X, d, N, A, a, m]
    refine (jet_slice_at jetMainBody zero _ j).eqTrans ?_
    refine (entry_congr (jet_main_at p' k' F' R' S' X' d' N' A' j) (.eqRefl zero)).eqTrans ?_
    refine .orE (zero_or_succ j) ?_ ?_
    · exact .botE _ (hne.wk.impE Prf.hyp0.eqSymm)
    · have hj1 : ((j ≐ succ (pred j)) :: Δ) ⊢[PRAAx] le one j :=
        le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred j))
      have ham : ((j ≐ succ (pred j)) :: Δ) ⊢[PRAAx] lt zero (a' * j) :=
        le_trans ha.wk (le_congr (Common.mul_one_right _) (.eqRefl _)
          (mul_le_mul_left a' hj1))
      exact jet_main_below p' k' F' R' S' X' d' N' A' a' j zero hA.wk hN.wk ham
  refine hslot.eqTrans ?_
  have h0 : Γ ⊢[PRAAx] inst2 (jetSlice jetMainBody) zero (pairT zero (jetMainData p k F R S X d N A)) ≐
      coeffScale q F (weight p k d zero) (coeffUnit q F R S) := by
    refine (jet_slice_at jetMainBody zero _ zero).eqTrans ?_
    refine (entry_congr (jet_main_at p k F R S X d N A zero) (.eqRefl zero)).eqTrans ?_
    unfold jetMainTerm jetPiece
    refine (jet_scale_at q F N _ _ zero hN).eqTrans (scalar_right_congr q F _ ?_)
    refine (jet_act_at q F R S N _ _ zero hN).eqTrans ?_
    have hp0 : Γ ⊢[PRAAx] coeffPower q F R S X ((p + one) * zero) ≐ coeffUnit q F R S :=
      (coeff_power_congr q F R S (.eqRefl X) (mul_zero _)).eqTrans (coeff_power_zero q F R S X)
    have hjp0 : Γ ⊢[PRAAx] entry (jetPower q F R S N A zero) zero ≐ coeffUnit q F R S :=
      (entry_congr (jet_power_zero q F R S N A) (.eqRefl zero)).eqTrans (jet_unit_at_zero q F R S N hN)
    exact (mul_pair_congr q F R S hp0 hjp0).eqTrans (unit_square q F R S hq hF hR)
  exact (sum_congr q F (.eqRefl _) h0).eqTrans (zero_scalar q F (weight p k d zero) _ posq)

/-- If `A` vanishes below `a` and `0 < idx < N` with `idx < a`, then `jetExponential` vanishes at `idx`. -/
theorem jet_exponential_vanish_below (p k F R S X d N A a m idx : PTm n)
    (hidx0 : Γ ⊢[PRAAx] lt zero idx) (hidxN : Γ ⊢[PRAAx] lt idx N)
    (hidxa : Γ ⊢[PRAAx] lt idx a) (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a) :
    Γ ⊢[PRAAx] entry (jetExponential p k F R S X d N A m) idx ≐ coeffZero (pw p k) F := by
  refine (jet_sum_at jetMainBody (pw p k) F N (succ m) (jetMainData p k F R S X d N A) idx hidxN).eqTrans ?_
  refine fold_zero (jetSlice jetMainBody) (pw p k) F (succ m) (pairT idx (jetMainData p k F R S X d N A)) ?_
  ipra_enter [hj] with [hidx0, hidxN, hidxa, hA] using [subst_jetVanish, subst_jetMainData, pw]
  ipra_scope j sh Δ shifting [p, k, F, R, S, X, d, N, A, a, m, idx]
  refine (jet_slice_at jetMainBody idx' _ j).eqTrans ?_
  refine (entry_congr (jet_main_at p' k' F' R' S' X' d' N' A' j) (.eqRefl idx')).eqTrans ?_
  refine .orE (zero_or_succ j) ?_ ?_
  · exact (entry_congr (jet_main_congr p' k' F' R' S' X' d' N' A' Prf.hyp0) (.eqRefl idx')).eqTrans
      (jet_main_zero_higher p' k' F' R' S' X' d' N' A' idx' hidx0.wk hidxN.wk)
  · have hj1 : ((j ≐ succ (pred j)) :: Δ) ⊢[PRAAx] le one j :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred j))
    have hlow : ((j ≐ succ (pred j)) :: Δ) ⊢[PRAAx] lt idx' (a' * j) :=
      lt_of_lt_of_le hidxa.wk (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left a' hj1))
    exact jet_main_below p' k' F' R' S' X' d' N' A' a' j idx' hA.wk hidxN.wk hlow

/-- First-order entry of `jetExponential`: when `0 < idx < N`, `idx < a * 2`, `1 ≤ m`, and `A`
vanishes below `a`, only `j = 1` contributes at `idx`. -/
theorem jet_exponential_first_order_entry [UnitReduction] (p k F R S X d N A a m idx : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] le one m)
    (hidx0 : Γ ⊢[PRAAx] lt zero idx) (hidxN : Γ ⊢[PRAAx] lt idx N)
    (hidxa : Γ ⊢[PRAAx] lt idx (a * two)) (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a) :
    let q := pw p k
    Γ ⊢[PRAAx] entry (jetExponential p k F R S X d N A m) idx ≐
      coeffScale q F (weight p k d one)
        (coeffMul q F R S (coeffPower q F R S X (p + one)) (entry A idx)) := by
  intro q
  have posq := le_trans Common.one_le_two hq
  refine (jet_sum_at jetMainBody q F N (succ m) (jetMainData p k F R S X d N A) idx hidxN).eqTrans ?_
  have hslot : Γ ⊢[PRAAx] coeffSum (jetSlice jetMainBody) (pw p k) F (succ m)
      (pairT idx (jetMainData p k F R S X d N A)) ≐
      coeffAdd (pw p k) F (coeffZero (pw p k) F) (inst2 (jetSlice jetMainBody) one
        (pairT idx (jetMainData p k F R S X d N A))) := by
    refine fold_single_slot (jetSlice jetMainBody) (pw p k) F (succ m) _ one posq
      (Common.succ_le_succ hm) ?_
    ipra_enter [hj, hne] with [hidx0, hidxN, hidxa, hA] using [subst_jetVanish, subst_jetMainData, pw]
    ipra_scope j sh Δ shifting [p, k, F, R, S, X, d, N, A, a, m, idx]
    refine (jet_slice_at jetMainBody idx' _ j).eqTrans ?_
    refine (entry_congr (jet_main_at p' k' F' R' S' X' d' N' A' j) (.eqRefl idx')).eqTrans ?_
    refine .orE (zero_or_succ j) ?_ ?_
    · exact (entry_congr (jet_main_congr p' k' F' R' S' X' d' N' A' Prf.hyp0) (.eqRefl idx')).eqTrans
        (jet_main_zero_higher p' k' F' R' S' X' d' N' A' idx' hidx0.wk hidxN.wk)
    · refine .orE (zero_or_succ (pred j)) ?_ ?_
      · have hj1 : ((pred j ≐ zero) :: (j ≐ succ (pred j)) :: Δ) ⊢[PRAAx] one ≐ j :=
          (congrSucc Prf.hyp0.eqSymm).eqTrans Prf.hyp1.eqSymm
        exact .botE _ (hne.wk.wk.impE hj1)
      · have hj2 : ((pred j ≐ succ (pred (pred j))) :: (j ≐ succ (pred j)) :: Δ) ⊢[PRAAx] le two j :=
          le_congr (.eqRefl two) ((congrSucc Prf.hyp0.eqSymm).eqTrans Prf.hyp1.eqSymm)
            (Common.succ_le_succ (Common.one_le_succ (pred (pred j))))
        have hlow : ((pred j ≐ succ (pred (pred j))) :: (j ≐ succ (pred j)) :: Δ) ⊢[PRAAx]
            lt idx' (a' * j) :=
          lt_of_lt_of_le hidxa.wk.wk (mul_le_mul_left a' hj2)
        exact jet_main_below p' k' F' R' S' X' d' N' A' a' j idx' hA.wk.wk hidxN.wk.wk hlow
  refine hslot.eqTrans ?_
  have h1 : Γ ⊢[PRAAx] inst2 (jetSlice jetMainBody) one (pairT idx (jetMainData p k F R S X d N A)) ≐
      coeffScale q F (weight p k d one)
        (coeffMul q F R S (coeffPower q F R S X (p + one)) (entry A idx)) := by
    refine (jet_slice_at jetMainBody idx _ one).eqTrans ?_
    refine (entry_congr (jet_main_at p k F R S X d N A one) (.eqRefl idx)).eqTrans ?_
    unfold jetMainTerm jetPiece
    refine (jet_scale_at q F N _ _ idx hidxN).eqTrans (scalar_right_congr q F _ ?_)
    refine (jet_act_at q F R S N _ _ idx hidxN).eqTrans ?_
    have hpowX : Γ ⊢[PRAAx] coeffPower q F R S X ((p + one) * one) ≐ coeffPower q F R S X (p + one) :=
      coeff_power_congr q F R S (.eqRefl X) (Common.mul_one_right (p + one))
    have hpowA1 : Γ ⊢[PRAAx] jetPower q F R S N A one ≐ jetScale q F N one A :=
      (jet_power_succ q F R S N A zero).eqTrans
        ((jet_mul_congr q F R S N (jet_power_zero q F R S N A) (.eqRefl A)).eqTrans
          ((jet_mul_comm q F R S N (jetUnit q F R S N) A posq hF).eqTrans
            (jet_mul_unit_as_scale_one q F R S N A hq hF hR)))
    have hAidx : Γ ⊢[PRAAx] entry (jetPower q F R S N A one) idx ≐ coeffScale q F one (entry A idx) :=
      (entry_congr hpowA1 (.eqRefl idx)).eqTrans (jet_scale_at q F N one A idx hidxN)
    refine (mul_pair_congr q F R S hpowX hAidx).eqTrans ?_
    exact (coeff_scalar_right q F R S one (coeffPower q F R S X (p + one)) (entry A idx) posq hF).eqTrans
      (one_product q F R S _ _ posq)
  exact (sum_congr q F (.eqRefl _) h1).eqTrans (zero_scalar q F (weight p k d one) _ posq)

/-- Multiplying `(1 + W_d)` (with `W_d` vanishing below degree `d`) by `E_jet` (vanishing on
`0 < t < wordBlock d L`) at a degree-`d` word index `idx = wordIndex d L j d`. -/
theorem jet_mul_unit_plus_deg_d_at [UnitReduction] (q F R S d L W_d E_jet j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hw : Γ ⊢[PRAAx] word d L j d)
    (hW : Γ ⊢[PRAAx] jetVanish q F (wordLength d L) W_d (wordBlock d L * d))
    (hE : Γ ⊢[PRAAx] Fm.all (lt zero (var 0) ⟶ lt (var 0) (Syn.shift (wordBlock d L)) ⟶
      entry (Syn.shift E_jet) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))) :
    let N := wordLength d L
    let idx := wordIndex d L j d
    let W_jet := jetAdd q F N (jetUnit q F R S N) W_d
    Γ ⊢[PRAAx] entry (jetMul q F R S N W_jet E_jet) idx ≐
      coeffAdd q F (coeffScale q F one (entry E_jet idx))
        (coeffMul q F R S (entry W_d idx) (entry E_jet zero)) := by
  intro N idx W_jet
  have posq := le_trans Common.one_le_two hq
  have hidx : Γ ⊢[PRAAx] lt idx N := word_index_lt d L j d hw (le_refl d)
  have hsplit : Γ ⊢[PRAAx] jetMul q F R S N W_jet E_jet ≐
      jetAdd q F N (jetScale q F N one E_jet) (jetMul q F R S N W_d E_jet) :=
    (jet_add_mul q F R S N (jetUnit q F R S N) W_d E_jet posq).eqTrans
      (jet_add_congr q F N
        ((jet_mul_comm q F R S N (jetUnit q F R S N) E_jet posq hF).eqTrans
          (jet_mul_unit_as_scale_one q F R S N E_jet hq hF hR))
        (.eqRefl _))
  refine (entry_congr hsplit (.eqRefl idx)).eqTrans ((jet_add_at q F N _ _ idx hidx).eqTrans ?_)
  refine sum_congr q F (jet_scale_at q F N one E_jet idx hidx) ?_
  refine (jet_mul_at q F R S N W_d E_jet idx hidx).eqTrans ?_
  unfold cauchy
  have hslot : Γ ⊢[PRAAx] coeffSum (crossBody jetEntry jetEntry) q F (succ (wordIndex d L j d))
      (crossData q F R S W_d E_jet (wordIndex d L j d)) ≐
      coeffAdd q F (coeffZero q F)
        (inst2 (crossBody jetEntry jetEntry) (wordIndex d L j d)
          (crossData q F R S W_d E_jet (wordIndex d L j d))) := by
    refine fold_single_slot (crossBody jetEntry jetEntry) q F (succ (wordIndex d L j d)) _
      (wordIndex d L j d) posq (le_refl (succ (wordIndex d L j d))) ?_
    ipra_enter [ht, hne] with [hw, hW, hE] using
      [subst_crossData, subst_jetVanish, subst_wordLength, subst_wordBlock,
       subst_wordIndex, subst_word, subst_entry, subst_coeffZero]
    ipra_scope t sh Δ shifting [q, F, R, S, d, L, W_d, E_jet, j]
    refine (cross_at jetEntry jetEntry q' F' R' S' W_d' E_jet' (wordIndex d' L' j' d') t).eqTrans ?_
    refine (mul_pair_congr q' F' R' S' (jet_entry W_d' t) (jet_entry E_jet' _)).eqTrans ?_
    have hlt_idx : Δ ⊢[PRAAx] lt t (wordIndex d' L' j' d') :=
      .orE (lt_or_eq_of_le (Common.le_of_lt_succ ht)) Prf.hyp0 (.botE _ (hne.wk.impE Prf.hyp0.eqSymm))
    have htN : Δ ⊢[PRAAx] lt t (wordLength d' L') :=
      lt_of_lt_of_le hlt_idx (le_of_lt (word_index_lt d' L' j' d' hw (le_refl d')))
    refine (lt_or_le t (wordBlock d' L' * d')).orE ?_ ?_
    · have h0 := jet_vanish_at q' F' (wordLength d' L') W_d' (wordBlock d' L' * d') t hW.wk htN.wk Prf.hyp0
      exact (mul_pair_congr q' F' R' S' h0 (.eqRefl _)).eqTrans (empty_left_product q' F' R' S' _)
    · let Δ2 := le (wordBlock d' L' * d') t :: Δ
      let idx' := wordIndex d' L' j' d'
      let u := monus idx' t
      have hu0 : Δ2 ⊢[PRAAx] lt zero u := Common.one_le_monus_of_lt t idx' hlt_idx.wk
      have hu_eq : Δ2 ⊢[PRAAx] t + u ≐ idx' := (eq_add_of_le (le_of_lt hlt_idx.wk)).eqSymm
      have huB : Δ2 ⊢[PRAAx] lt u (wordBlock d' L') := by
        refine (lt_or_le u (wordBlock d' L')).orE Prf.hyp0 ?_
        have h1 : (le (wordBlock d' L') u :: Δ2) ⊢[PRAAx]
            le (wordBlock d' L' * d' + wordBlock d' L') (t + u) :=
          add_le_add₂ Prf.hyp1 Prf.hyp0
        have h2 : (le (wordBlock d' L') u :: Δ2) ⊢[PRAAx]
            lt (t + u) (wordBlock d' L' * d' + wordBlock d' L') :=
          lt_congr hu_eq.wk.eqSymm (by unfold wordLength; ipra_ring) (word_index_lt d' L' j' d' hw.wk.wk (le_refl d'))
        exact le_lt_absurd _ h1 h2
      have hEu : Δ2 ⊢[PRAAx] entry E_jet' u ≐ coeffZero q' F' := by
        have ha := (hE.wk (ψ := le (wordBlock d' L' * d') t)).allE u
        have hup (x : PTm n) :
            Syn.subst (Syn.up (fun i : Fin n => var i.succ))
              (Syn.subst (fun i : Fin n => var i.succ) x) = Syn.shift (sh x) := by
          change Syn.subst (Syn.up (fun i : Fin n => var i.succ)) (Syn.shift x) =
            Syn.shift (Syn.subst (fun i : Fin n => var i.succ) x)
          rw [Syn.subst_shift, Syn.shift_subst]; simp
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_wordBlock, subst_entry, subst_coeffZero,
          PTm.subst_zero, Syn.subst_var, Syn.inst_zero, hup, Syn.subst_inst_shift] at ha
        exact (ha.impE hu0).impE huB
      exact (mul_pair_congr q' F' R' S' (.eqRefl _) hEu).eqTrans (empty_product q' F' R' S' _)
  refine hslot.eqTrans ?_
  have hmid : Γ ⊢[PRAAx] inst2 (crossBody jetEntry jetEntry) idx (crossData q F R S W_d E_jet idx) ≐
      coeffMul q F R S (entry W_d idx) (entry E_jet zero) := by
    refine (cross_at jetEntry jetEntry q F R S W_d E_jet idx idx).eqTrans ?_
    exact mul_pair_congr q F R S (jet_entry W_d idx)
      ((jet_entry E_jet (monus idx idx)).eqTrans (entry_congr (.eqRefl E_jet) (monus_self idx)))
  refine (sum_congr q F (.eqRefl _) (hmid.eqTrans (one_product q F R S _ _ posq).eqSymm)).eqTrans ?_
  exact (zero_scalar q F one _ posq).eqTrans (one_product q F R S _ _ posq)

/-- Full generic first-block `WordRead.normalizedRead` reduction when `p + 1 = d`, `X^D = p • U`,
`U · V = 1`, `W_jet = 1 + W_d`, and `A` vanishes below `a` with `wordBlock d L ≤ a` and
`wordIndex d L j d < a * 2`. -/
theorem first_block_normalized_read_scalar [ModularCoefficients] [MonicCoefficients]
    [CoordinateCoefficients]
    (p D d L F R S X U V W_d A a w_c a_c m j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdp : Γ ⊢[PRAAx] p + one ≐ d)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F) (hm : Γ ⊢[PRAAx] le one m)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d + d)) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p (d + d)) F R S X D ≐ coeffScale (pw p (d + d)) F p U)
    (inv : Γ ⊢[PRAAx] coeffMul (pw p (d + d)) F R S U V ≐ coeffUnit (pw p (d + d)) F R S)
    (hw : Γ ⊢[PRAAx] word d L j d)
    (hWd : Γ ⊢[PRAAx] jetVanish (pw p (d + d)) F (wordLength d L) W_d (wordBlock d L * d))
    (hA : Γ ⊢[PRAAx] jetVanish (pw p (d + d)) F (wordLength d L) A a)
    (ha_block : Γ ⊢[PRAAx] le (wordBlock d L) a)
    (ha_two : Γ ⊢[PRAAx] lt (wordIndex d L j d) (a * two))
    (hw_entry : Γ ⊢[PRAAx] entry W_d (wordIndex d L j d) ≐
      coeffScale (pw p (d + d)) F w_c (coeffPower (pw p (d + d)) F R S X d))
    (ha_entry : Γ ⊢[PRAAx] entry A (wordIndex d L j d) ≐
      coeffScale (pw p (d + d)) F a_c (coeffUnit (pw p (d + d)) F R S)) :
    let q := pw p (d + d)
    let N := wordLength d L
    let W_jet := jetAdd q F N (jetUnit q F R S N) W_d
    let E_jet := jetExponential p (d + d) F R S X d N A m
    let Y := jetMul q F R S N W_jet E_jet
    let w0 := weight p (d + d) d zero
    let w1 := weight p (d + d) d one
    let c := pw p d * (w0 * w_c + w1 * a_c)
    Γ ⊢[PRAAx]
      WordRead.normalizedRead p D d L F R S X V Y j l ≐ entry (coeffScale q F c (coeffUnit q F R S)) l ⋏
      WordRead.normalizedRead p D d L F R S X V Y j zero ≐ rem c q := by
  intro q N W_jet E_jet Y w0 w1 c
  have posp := le_trans Common.one_le_two hp.andE₁
  have hdd1 : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp.andE₁) (pw_le_pw_exp posp hdd1)
  have posq := le_trans Common.one_le_two hq
  have hB1 : Γ ⊢[PRAAx] le one (wordBlock d L) :=
    Common.one_le_of_pos (Common.pos_pw (Common.succ_pos d) L)
  have hN0 : Γ ⊢[PRAAx] lt zero N :=
    le_trans hB1 (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (wordBlock d L) (Common.one_le_succ d)))
  have hidx0 : Γ ⊢[PRAAx] lt zero (wordIndex d L j d) := by
    unfold wordIndex
    exact le_trans hB1 (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (wordBlock d L) hd)) (le_add_right _ _))
  have hidxN : Γ ⊢[PRAAx] lt (wordIndex d L j d) N := word_index_lt d L j d hw (le_refl d)
  have ha1 : Γ ⊢[PRAAx] le one a := le_trans hB1 ha_block
  letI : UnitReduction := ⟨fun q F R S A hq hF hR => MonicCoefficients.monic_unit_action q F R S A hq hF hR⟩
  have hE0 := jet_exponential_zero_entry p (d + d) F R S X d N A a m hq hF hR hN0 ha1 hA
  have hEidx := jet_exponential_first_order_entry p (d + d) F R S X d N A a m (wordIndex d L j d)
    hq hF hR hm hidx0 hidxN ha_two hA
  have hE_low : Γ ⊢[PRAAx] Fm.all (lt zero (var 0) ⟶ lt (var 0) (Syn.shift (wordBlock d L)) ⟶
      entry (Syn.shift E_jet) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F)) := by
    dsimp only [E_jet, q, N]
    ipra_enter [ht0, htB] with [ha_block, hA] using
      [subst_jetExponential, subst_wordBlock, subst_wordLength, subst_jetVanish, subst_entry, subst_coeffZero, pw]
    ipra_scope t sh Δ shifting [p, d, L, F, R, S, X, A, a, m]
    have htB' : Δ ⊢[PRAAx] lt t (wordLength d' L') :=
      lt_of_lt_of_le htB (le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left (wordBlock d' L') (Common.one_le_succ d')))
    exact jet_exponential_vanish_below p' (d' + d') F' R' S' X' d' (wordLength d' L') A' a' m' t
      ht0 htB' (lt_of_lt_of_le htB ha_block) hA
  have hYidx := jet_mul_unit_plus_deg_d_at q F R S d L W_d E_jet j hq hF hR hw hWd hE_low
  have hunitX : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S X d) (coeffUnit q F R S) ≐
      coeffScale q F one (coeffPower q F R S X d) :=
    (coeff_mul_comm q F R S _ _ posq hF).eqTrans (MonicCoefficients.monic_unit_action q F R S _ hq hF hR)
  have hterm1 : Γ ⊢[PRAAx] coeffScale q F one (entry E_jet (wordIndex d L j d)) ≐
      coeffScale q F (w1 * a_c) (coeffPower q F R S X d) := by
    have hact : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S X (p + one)) (entry A (wordIndex d L j d)) ≐
        coeffScale q F a_c (coeffPower q F R S X d) :=
      (mul_pair_congr q F R S (coeff_power_congr q F R S (.eqRefl X) hdp) ha_entry).eqTrans
        ((coeff_scalar_right q F R S a_c _ _ posq hF).eqTrans
          ((scalar_right_congr q F a_c hunitX).eqTrans
            ((scale_mul q F a_c one _ posq).eqTrans
              (coeff_scale_congr_scalar q F _ (Common.mul_one_right a_c)))))
    have he1 := (hEidx.eqTrans (scalar_right_congr q F w1 hact)).eqTrans (scale_mul q F w1 a_c _ posq)
    exact (scalar_right_congr q F one he1).eqTrans
      ((scale_mul q F one (w1 * a_c) _ posq).eqTrans (coeff_scale_congr_scalar q F _ (one_mul _)))
  have hterm2 : Γ ⊢[PRAAx] coeffMul q F R S (entry W_d (wordIndex d L j d)) (entry E_jet zero) ≐
      coeffScale q F (w0 * w_c) (coeffPower q F R S X d) := by
    refine (mul_pair_congr q F R S hw_entry hE0).eqTrans ?_
    refine (coeff_scalar_left q F R S w_c _ _ posq).eqTrans ?_
    refine (scalar_right_congr q F w_c (coeff_scalar_right q F R S w0 _ _ posq hF)).eqTrans ?_
    refine (scalar_right_congr q F w_c (scalar_right_congr q F w0 hunitX)).eqTrans ?_
    refine (scalar_right_congr q F w_c ((scale_mul q F w0 one _ posq).eqTrans
      (coeff_scale_congr_scalar q F _ (Common.mul_one_right w0)))).eqTrans ?_
    exact (scale_mul q F w_c w0 _ posq).eqTrans (coeff_scale_congr_scalar q F _ (mul_comm w_c w0))
  have hYsum : Γ ⊢[PRAAx] entry Y (wordIndex d L j d) ≐
      coeffScale q F (w0 * w_c + w1 * a_c) (coeffPower q F R S X d) := by
    refine hYidx.eqTrans ((sum_congr q F hterm1 hterm2).eqTrans ?_)
    exact (add_comm_vec q F _ _).eqTrans (scalar_add_vec q F (w0 * w_c) (w1 * a_c) _ posq).eqSymm
  have hsplit : Γ ⊢[PRAAx] d ≐ D * zero + d :=
    (zero_add d).eqSymm.eqTrans (congrAdd (mul_zero D).eqSymm (.eqRefl d))
  have hdeg := degree_factor_split q F R S p D d X U V zero d hq hF hR hD hsplit root inv
  have hdegX : Γ ⊢[PRAAx] coeffMul q F R S (degreeFactor q F R S X V D d) (coeffPower q F R S X d) ≐
      coeffScale q F (pw p d) (coeffUnit q F R S) := by
    have hpar : Γ ⊢[PRAAx] parameterPart q F R S X U zero d ≐
        coeffScale q F one (coeffPower q F R S X d) := by
      unfold parameterPart
      exact (mul_pair_congr q F R S (.eqRefl _) (coeff_power_zero q F R S U)).eqTrans hunitX
    have hsc1 : Γ ⊢[PRAAx] coeffMul q F R S (degreeFactor q F R S X V D d)
        (coeffScale q F one (coeffPower q F R S X d)) ≐
        coeffMul q F R S (degreeFactor q F R S X V D d) (coeffPower q F R S X d) :=
      (coeff_scalar_right q F R S one _ _ posq hF).eqTrans (one_product q F R S _ _ posq)
    refine hsc1.eqSymm.eqTrans ((mul_pair_congr q F R S (.eqRefl _) hpar.eqSymm).eqTrans ?_)
    exact hdeg.eqTrans (coeff_scale_congr_scalar q F _ (congrAp2 powF (monus_zero d) (.eqRefl p)))
  have hnorm : Γ ⊢[PRAAx] coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y (wordIndex d L j d)) ≐
      coeffScale q F c (coeffUnit q F R S) := by
    refine (mul_pair_congr q F R S (.eqRefl _) hYsum).eqTrans ?_
    refine (coeff_scalar_right q F R S (w0 * w_c + w1 * a_c) _ _ posq hF).eqTrans ?_
    exact (scalar_right_congr q F _ hdegX).eqTrans
      ((scale_mul q F (w0 * w_c + w1 * a_c) (pw p d) _ posq).eqTrans
        (coeff_scale_congr_scalar q F _ (mul_comm _ (pw p d))))
  refine .andI (entry_congr hnorm (.eqRefl l)) ?_
  have hl0_eq := entry_congr hnorm (.eqRefl zero)
  have hu0 : Γ ⊢[PRAAx] entry (coeffUnit q F R S) zero ≐ one :=
    (entry_congr (MonicCoefficients.unit_basis q F R S hq hF hR) (.eqRefl zero)).eqTrans
      ((basis_at q F zero zero hq hF).eqTrans (eqb_of_eq (.eqRefl zero)))
  have hsc0 : Γ ⊢[PRAAx] entry (coeffScale q F c (coeffUnit q F R S)) zero ≐ rem c q := by
    rw [CoordinateCoefficients.coordinate_scale]
    refine (scalar_vector_at q F c (coeffUnit q F R S) zero hF).eqTrans ?_
    exact congrAp2 remF ((congrMul (.eqRefl c) hu0).eqTrans (Common.mul_one_right c)) (.eqRefl q)
  exact hl0_eq.eqTrans hsc0

end GeneralFirstBlockNormalizedRead

/-! ## Section 3: Unconditional Four-Site Degree-4 Witness (`p = 3, H = 5, D = 8, d = 4, k = 8`) -/

section FourSiteDegreeFourRead

private theorem three_eq_num3 {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] (three : PTm n) ≐ num 3 := by
  apply deriveNat; ipra_simps; norm_num

private theorem four_eq_num4 {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] (four : PTm n) ≐ num 4 := by
  apply deriveNat; ipra_simps; norm_num

private theorem num_lt_of_lt {n : ℕ} {Γ : List (Fm PTm n)} (a b : ℕ) (h : a < b) :
    Γ ⊢[PRAAx] lt (num a : PTm n) (num b) :=
  OrderTactics.num_le_num (a := a + 1) (b := b) h

/-- Small multiplicative/additive encoding of `4921 ≡ 4⁻¹ (mod 6561)`. -/
def c4921 {n : ℕ} : PTm n := num 49 * num 100 + num 21
/-- Small multiplicative/additive encoding of `2362 ≡ 25⁻¹ (mod 6561)`. -/
def c2362 {n : ℕ} : PTm n := num 23 * num 100 + num 62
/-- Small multiplicative/additive encoding of `1836 ≡ -27 / 25 (mod 6561)`. -/
def c1836 {n : ℕ} : PTm n := num 18 * num 100 + num 36
/-- Small multiplicative/additive encoding of word address `2508 = 4 * 5^4 + 8`. -/
def c2508 {n : ℕ} : PTm n := num 25 * num 100 + num 8
/-- Small multiplicative encoding of `4374 = 2 · 3^7`. -/
def c4374 {n : ℕ} : PTm n := two * pw three (num 7)

theorem subst_c4921 {n m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (c4921 : PTm n) = c4921 := by simp [c4921]
theorem subst_c2362 {n m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (c2362 : PTm n) = c2362 := by simp [c2362]
theorem subst_c1836 {n m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (c1836 : PTm n) = c1836 := by simp [c1836]
theorem subst_c2508 {n m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (c2508 : PTm n) = c2508 := by simp [c2508]
theorem subst_c4374 {n m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (c4374 : PTm n) = c4374 := by simp [c4374, pw]

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pow3_4_eq_81 : Γ ⊢[PRAAx] pw (three : PTm n) four ≐ num 81 :=
  (congrAp2 powF four_eq_num4 three_eq_num3).eqTrans (pw_numeral 3 4)

private theorem pow3_3_eq_27 : Γ ⊢[PRAAx] pw (three : PTm n) three ≐ num 27 :=
  (congrAp2 powF three_eq_num3 three_eq_num3).eqTrans (pw_numeral 3 3)

/-- `3^7 = 27 · 81`. -/
theorem four_site_3_pow_7 : Γ ⊢[PRAAx] pw (three : PTm n) (num 7) ≐ num 27 * num 81 := by
  have h7 : Γ ⊢[PRAAx] (num 7 : PTm n) ≐ three + four := by apply deriveNat; ipra_simps; norm_num
  exact (congrAp2 powF h7 (.eqRefl three)).eqTrans
    ((pw_add three three four).eqTrans (congrMul pow3_3_eq_27 pow3_4_eq_81))

/-- `3^8 = 81 · 81`. -/
theorem four_site_3_pow_8 : Γ ⊢[PRAAx] pw (three : PTm n) (num 8) ≐ num 81 * num 81 := by
  have h8 : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ four + four := by apply deriveNat; ipra_simps; norm_num
  exact (congrAp2 powF h8 (.eqRefl three)).eqTrans
    ((pw_add three four four).eqTrans (congrMul pow3_4_eq_81 pow3_4_eq_81))

private theorem pow3_8_pos_succ :
    Γ ⊢[PRAAx] pw (three : PTm n) (num 8) ≐ succ (pred (pw (three : PTm n) (num 8))) :=
  Common.pos_pw (Common.succ_pos two) (num 8)

private theorem one_lt_6561 : Γ ⊢[PRAAx] lt (one : PTm n) (pw three (num 8)) :=
  lt_congr (.eqRefl one) four_site_3_pow_8.eqSymm
    (lt_of_lt_of_le (num_lt_of_lt 1 81 (by omega))
      (le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left (num 81) (Order.succ_le_succ (zero_le (num 80))))))

/-- `4 · 4921 ≡ 1 (mod 3^8)`. -/
theorem four_site_inv4_mod_6561 :
    Γ ⊢[PRAAx] rem (four * (c4921 : PTm n)) (pw three (num 8)) ≐ rem one (pw three (num 8)) := by
  have h4 : Γ ⊢[PRAAx] (four : PTm n) * c4921 ≐ (num 81 * num 81) * three + one := by
    unfold c4921
    apply deriveNat; ipra_simps; norm_num
  have hl := (div_mod_unique_at pow3_8_pos_succ
    (h4.eqTrans (congrAdd (congrMul four_site_3_pow_8.eqSymm (.eqRefl three)) (.eqRefl one)))
    one_lt_6561).andE₂
  have hr : Γ ⊢[PRAAx] rem (one : PTm n) (pw three (num 8)) ≐ one :=
    (Division.div_mod_of_lt pow3_8_pos_succ one_lt_6561).andE₂
  exact hl.eqTrans hr.eqSymm

/-- `25 · 2362 ≡ 1 (mod 3^8)`. -/
theorem four_site_inv25_mod_6561 :
    Γ ⊢[PRAAx] rem (num 25 * (c2362 : PTm n)) (pw three (num 8)) ≐ rem one (pw three (num 8)) := by
  have h25 : Γ ⊢[PRAAx] (num 25 : PTm n) * c2362 ≐ (num 81 * num 81) * num 9 + one := by
    unfold c2362
    apply deriveNat; ipra_simps; norm_num
  have hl := (div_mod_unique_at pow3_8_pos_succ
    (h25.eqTrans (congrAdd (congrMul four_site_3_pow_8.eqSymm (.eqRefl _)) (.eqRefl one)))
    one_lt_6561).andE₂
  have hr : Γ ⊢[PRAAx] rem (one : PTm n) (pw three (num 8)) ≐ one :=
    (Division.div_mod_of_lt pow3_8_pos_succ one_lt_6561).andE₂
  exact hl.eqTrans hr.eqSymm

/-- Routed word `(1, 1, 1, 2)` at `d = 4, L = 4` is valid of degree `4` and sits at address `2508`. -/
theorem four_site_word_3100_address :
    Γ ⊢[PRAAx] word four four (num 8 : PTm n) four ⋏ wordIndex four four (num 8) four ≐ c2508 := by
  have h04 : Γ ⊢[PRAAx] lt (zero : PTm n) four := Common.one_le_succ three
  have h14 : Γ ⊢[PRAAx] lt (one : PTm n) four := num_lt_of_lt 1 4 (by omega)
  have hld := letter_degree four four zero one three h04 h14 (le_refl four)
  have hlet : Γ ⊢[PRAAx] letterIndex four (zero : PTm n) one three ≐ num 8 := by
    unfold letterIndex
    have hs4 : Γ ⊢[PRAAx] succ (four : PTm n) ≐ num 5 := by apply deriveNat; ipra_simps; norm_num
    have h1 : Γ ⊢[PRAAx] pw (succ (four : PTm n)) one ≐ num 5 := (pw_one _).eqTrans hs4
    exact (congrAdd (congrMul (.eqRefl three) (pw_zero _)) h1).eqTrans
      (by apply deriveNat; ipra_simps; norm_num)
  have hw8 : Γ ⊢[PRAAx] word four four (num 8 : PTm n) four := by
    have h4 : Γ ⊢[PRAAx] succ (three : PTm n) ≐ four := .eqRefl four
    ipra_rw [hlet.eqSymm, h4.eqSymm] using [subst_word]
    exact hld
  refine .andI hw8 ?_
  unfold wordIndex wordBlock c2508
  have hB : Γ ⊢[PRAAx] pw (succ (four : PTm n)) four ≐ num 25 * num 25 := by
    have hs5 : Γ ⊢[PRAAx] succ (four : PTm n) ≐ num 5 := by apply deriveNat; ipra_simps; norm_num
    have hpw : Γ ⊢[PRAAx] pw (num 5 : PTm n) four ≐ pw (num 5) (two + two) :=
      congrAp2 powF (by apply deriveNat; ipra_simps; norm_num) (.eqRefl _)
    have h25 : Γ ⊢[PRAAx] pw (num 5 : PTm n) two ≐ num 25 :=
      (congrAp2 powF (by apply deriveNat; ipra_simps; norm_num) (.eqRefl _)).eqTrans (pw_numeral 5 2)
    exact (congrAp2 powF (.eqRefl _) hs5).eqTrans (hpw.eqTrans ((pw_add _ two two).eqTrans (congrMul h25 h25)))
  exact (congrAdd (congrMul hB (.eqRefl four)) (.eqRefl (num 8))).eqTrans
    (by apply deriveNat; ipra_simps; norm_num)

private theorem c4374_lt_6561 : Γ ⊢[PRAAx] lt (c4374 : PTm n) (pw three (num 8)) := by
  have hl : Γ ⊢[PRAAx] (c4374 : PTm n) ≐ (two * num 27) * num 81 :=
    (congrMul (.eqRefl two) four_site_3_pow_7).eqTrans (mul_assoc _ _ _).eqSymm
  have h27 : Γ ⊢[PRAAx] lt ((two : PTm n) * num 27) (num 81) := by
    have h54 : Γ ⊢[PRAAx] (two : PTm n) * num 27 ≐ num 54 := by apply deriveNat; ipra_simps; norm_num
    exact lt_congr h54.eqSymm (.eqRefl _) (num_lt_of_lt 54 81 (by omega))
  exact lt_congr hl.eqSymm four_site_3_pow_8.eqSymm
    (Order.mul_lt_mul_right (Common.one_le_succ (num 80)) h27)

private theorem c1836_lt_6561 : Γ ⊢[PRAAx] lt (c1836 : PTm n) (pw three (num 8)) := by
  have hdiff : Γ ⊢[PRAAx] succ (c1836 : PTm n) + (num 47 * num 100 + num 24) ≐ num 81 * num 81 := by
    unfold c1836
    apply deriveNat; ipra_simps; norm_num
  exact lt_congr (.eqRefl _) four_site_3_pow_8.eqSymm (le_of_eq_add hdiff.eqSymm)

private theorem rem_neg_mul_of_sum_dvd (q A C R k : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hsum : Γ ⊢[PRAAx] A * C + R ≐ q * k)
    (hk_le : Γ ⊢[PRAAx] le k (A * C))
    (hR : Γ ⊢[PRAAx] lt R q) :
    Γ ⊢[PRAAx] rem (A * (pred q * C)) q ≐ R := by
  let M := monus (A * C) k
  have hM : Γ ⊢[PRAAx] A * C ≐ k + M := eq_add_of_le hk_le
  have hid : Γ ⊢[PRAAx] A * (pred q * C) + A * C ≐ (q * M + R) + A * C := by
    have hL : Γ ⊢[PRAAx] A * (pred q * C) + A * C ≐ (A * C) * q :=
      (by ipra_ring : Γ ⊢[PRAAx] A * (pred q * C) + A * C ≐ (A * C) * succ (pred q)).eqTrans
        (congrMul (.eqRefl _) hq.eqSymm)
    have hR1 : Γ ⊢[PRAAx] (A * C) * q ≐ q * k + q * M :=
      (congrMul hM (.eqRefl q)).eqTrans (by ipra_ring)
    have hR2 : Γ ⊢[PRAAx] q * k + q * M ≐ (q * M + R) + A * C :=
      (congrAdd hsum.eqSymm (.eqRefl _)).eqTrans (by ipra_ring)
    exact hL.eqTrans (hR1.eqTrans hR2)
  have heq : Γ ⊢[PRAAx] A * (pred q * C) ≐ q * M + R := add_right_cancel hid
  exact (div_mod_unique_at hq heq hR).andE₂

/-- `3^7 · (-1/4)` is `3`-integral and has residue `4374 = 2 · 3^7` modulo `3^8`. -/
theorem four_site_neg_quarter_residue :
    let x := multiply (natCode (pw three (num 7))) (negative (unitWeight (natCode one) four))
    Γ ⊢[PRAAx] integral three x ⋏ scalarResidue three (num 8) x ≐ c4374 := by
  intro x
  have h4_1 : Γ ⊢[PRAAx] le one (four : PTm n) := Common.one_le_succ three
  have hnd4 : Γ ⊢[PRAAx] neg (dvd (three : PTm n) four) := by
    refine .impI ?_
    have h4eq : (dvd three four :: Γ) ⊢[PRAAx] (four : PTm n) ≐ three * one + one := by ipra_ring
    have hr1 : (dvd three four :: Γ) ⊢[PRAAx] rem (four : PTm n) three ≐ one :=
      (div_mod_unique_at (Common.succ_pos two) h4eq
        (lt_congr (.eqRefl one) three_eq_num3.eqSymm (num_lt_of_lt 1 3 (by omega)))).andE₂
    exact succ_ne_zero (hr1.eqSymm.eqTrans Prf.hyp0)
  have hr := prime_scaled_neg_unit_denom_residue three (num 8) (num 7) one four c4921
    prime_three h4_1 hnd4 four_site_inv4_mod_6561
  refine .andI hr.andE₁ (hr.andE₂.eqTrans ?_)
  let q : PTm n := pw three (num 8)
  let k0 : PTm n := num 16 * num 100 + num 41
  have hsum : Γ ⊢[PRAAx] pw three (num 7) * c4921 + c4374 ≐ q * k0 := by
    have hsmall : Γ ⊢[PRAAx] (num 27 * num 81 : PTm n) * c4921 + two * (num 27 * num 81) ≐
        (num 81 * num 81) * k0 := by
      unfold c4921
      dsimp only [k0]
      apply deriveNat; ipra_simps; norm_num
    refine (congrAdd (congrMul four_site_3_pow_7 (.eqRefl _))
      (congrMul (.eqRefl two) four_site_3_pow_7)).eqTrans (hsmall.eqTrans ?_)
    exact congrMul four_site_3_pow_8.eqSymm (.eqRefl k0)
  have hk_le : Γ ⊢[PRAAx] le k0 (pw three (num 7) * c4921) := by
    have hkc : Γ ⊢[PRAAx] le k0 (c4921 : PTm n) := by
      have hgap : Γ ⊢[PRAAx] k0 + (num 32 * num 100 + num 80) ≐ (c4921 : PTm n) := by
        unfold c4921
        dsimp only [k0]
        apply deriveNat; ipra_simps; norm_num
      exact le_of_eq_add hgap.eqSymm
    have hA1 : Γ ⊢[PRAAx] le one (pw (three : PTm n) (num 7)) :=
      Common.one_le_of_pos (Common.pos_pw (Common.succ_pos two) (num 7))
    exact le_trans hkc (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right c4921 hA1))
  have hm1 : Γ ⊢[PRAAx]
      rem (pw three (num 7) * (pred q * (c4921 * one))) q ≐
      rem (pw three (num 7) * (pred q * c4921)) q :=
    congrAp2 remF
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) (Common.mul_one_right (c4921 : PTm n)))) (.eqRefl q)
  exact hm1.eqTrans (rem_neg_mul_of_sum_dvd q (pw three (num 7)) c4921 c4374 k0 pow3_8_pos_succ
    hsum hk_le c4374_lt_6561)

private theorem four_site_neg25_and_error :
    let q : PTm n := pw three (num 8)
    Γ ⊢[PRAAx]
      rem (pw three four * (c1836 : PTm n)) q ≐ c4374 ⋏
      rem (pw three three * (pred q * c2362)) q ≐ c1836 ⋏
      rem (pred q * c4921 + three * (c4921 * c2362 * num 7)) q ≐ rem (pred q * c2362) q := by
  intro q
  have h81_1836 : Γ ⊢[PRAAx] (num 81 : PTm n) * c1836 ≐
      (num 81 * num 81) * num 22 + two * (num 27 * num 81) := by
    unfold c1836
    apply deriveNat; ipra_simps; norm_num
  have hrem1 : Γ ⊢[PRAAx] rem (pw three four * (c1836 : PTm n)) q ≐ c4374 := by
    have heq : Γ ⊢[PRAAx] pw three four * (c1836 : PTm n) ≐ q * num 22 + c4374 :=
      (congrMul pow3_4_eq_81 (.eqRefl c1836)).eqTrans
        (h81_1836.eqTrans (congrAdd (congrMul four_site_3_pow_8.eqSymm (.eqRefl _))
          (congrMul (.eqRefl two) four_site_3_pow_7.eqSymm)))
    exact (div_mod_unique_at pow3_8_pos_succ heq c4374_lt_6561).andE₂
  have hsum2 : Γ ⊢[PRAAx] pw three three * (c2362 : PTm n) + c1836 ≐ q * num 10 := by
    have hsmall : Γ ⊢[PRAAx] (num 27 : PTm n) * c2362 + c1836 ≐ (num 81 * num 81) * num 10 := by
      unfold c2362 c1836
      apply deriveNat; ipra_simps; norm_num
    exact (congrAdd (congrMul pow3_3_eq_27 (.eqRefl c2362)) (.eqRefl c1836)).eqTrans
      (hsmall.eqTrans (congrMul four_site_3_pow_8.eqSymm (.eqRefl (num 10))))
  have hk2_le : Γ ⊢[PRAAx] le (num 10 : PTm n) (pw three three * c2362) := by
    have h10 : Γ ⊢[PRAAx] le (num 10 : PTm n) c2362 := by
      have hgap : Γ ⊢[PRAAx] (num 10 : PTm n) + (num 23 * num 100 + num 52) ≐ c2362 := by
        unfold c2362
        apply deriveNat; ipra_simps; norm_num
      exact le_of_eq_add hgap.eqSymm
    exact le_trans h10 (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right c2362 (Common.one_le_of_pos (Common.pos_pw (Common.succ_pos two) three))))
  have hrem2 : Γ ⊢[PRAAx] rem (pw three three * (pred q * c2362)) q ≐ c1836 :=
    rem_neg_mul_of_sum_dvd q (pw three three) c2362 c1836 (num 10) pow3_8_pos_succ hsum2 hk2_le c1836_lt_6561
  let c4199 : PTm n := num 41 * num 100 + num 99
  let c1640 : PTm n := num 16 * num 100 + num 40
  let c2559 : PTm n := num 25 * num 100 + num 59
  have hc4199_lt : Γ ⊢[PRAAx] lt c4199 q := by
    have hgap : Γ ⊢[PRAAx] succ c4199 + (num 23 * num 100 + num 61) ≐ num 81 * num 81 := by
      dsimp only [c4199]
      apply deriveNat; ipra_simps; norm_num
    exact lt_congr (.eqRefl _) four_site_3_pow_8.eqSymm (le_of_eq_add hgap.eqSymm)
  have hc1640_lt : Γ ⊢[PRAAx] lt c1640 q := by
    have hgap : Γ ⊢[PRAAx] succ c1640 + (num 49 * num 100 + num 20) ≐ num 81 * num 81 := by
      dsimp only [c1640]
      apply deriveNat; ipra_simps; norm_num
    exact lt_congr (.eqRefl _) four_site_3_pow_8.eqSymm (le_of_eq_add hgap.eqSymm)
  have hc2559_lt : Γ ⊢[PRAAx] lt c2559 q := by
    have hgap : Γ ⊢[PRAAx] succ c2559 + (num 40 * num 100 + num 1) ≐ num 81 * num 81 := by
      dsimp only [c2559]
      apply deriveNat; ipra_simps; norm_num
    exact lt_congr (.eqRefl _) four_site_3_pow_8.eqSymm (le_of_eq_add hgap.eqSymm)
  have hr_4199 : Γ ⊢[PRAAx] rem (pred q * (c2362 : PTm n)) q ≐ c4199 := by
    have hsum_r : Γ ⊢[PRAAx] one * (c2362 : PTm n) + c4199 ≐ q * one := by
      have hsmall : Γ ⊢[PRAAx] one * (c2362 : PTm n) + c4199 ≐ (num 81 * num 81) * one := by
        unfold c2362
        dsimp only [c4199]
        apply deriveNat; ipra_simps; norm_num
      exact hsmall.eqTrans (congrMul four_site_3_pow_8.eqSymm (.eqRefl one))
    have h1 : Γ ⊢[PRAAx] le (one : PTm n) (one * c2362) := by
      unfold c2362
      exact le_congr (.eqRefl one) (one_mul _).eqSymm (le_trans (Common.one_le_succ (num 61)) (le_add_left _ _))
    exact (congrAp2 remF (one_mul _).eqSymm (.eqRefl q)).eqTrans
      (rem_neg_mul_of_sum_dvd q one c2362 c4199 one pow3_8_pos_succ hsum_r h1 hc4199_lt)
  have hl1_1640 : Γ ⊢[PRAAx] rem (pred q * (c4921 : PTm n)) q ≐ c1640 := by
    have hsum_l1 : Γ ⊢[PRAAx] one * (c4921 : PTm n) + c1640 ≐ q * one := by
      have hsmall : Γ ⊢[PRAAx] one * (c4921 : PTm n) + c1640 ≐ (num 81 * num 81) * one := by
        unfold c4921
        dsimp only [c1640]
        apply deriveNat; ipra_simps; norm_num
      exact hsmall.eqTrans (congrMul four_site_3_pow_8.eqSymm (.eqRefl one))
    have h1 : Γ ⊢[PRAAx] le (one : PTm n) (one * c4921) := by
      unfold c4921
      exact le_congr (.eqRefl one) (one_mul _).eqSymm (le_trans (Common.one_le_succ (num 20)) (le_add_left _ _))
    exact (congrAp2 remF (one_mul _).eqSymm (.eqRefl q)).eqTrans
      (rem_neg_mul_of_sum_dvd q one c4921 c1640 one pow3_8_pos_succ hsum_l1 h1 hc1640_lt)
  have hl2_2559 : Γ ⊢[PRAAx] rem (three * ((c4921 : PTm n) * c2362 * num 7)) q ≐ c2559 := by
    let quot : PTm n := num 37 * num 100 * num 10 + num 2 * num 100 + num 3
    have hbig : Γ ⊢[PRAAx] three * ((c4921 : PTm n) * c2362 * num 7) ≐
        (num 81 * num 81) * quot + c2559 := by
      unfold c4921 c2362
      dsimp only [quot, c2559]
      apply deriveNat; ipra_simps; norm_num
    exact (div_mod_unique_at pow3_8_pos_succ
      (hbig.eqTrans (congrAdd (congrMul four_site_3_pow_8.eqSymm (.eqRefl quot)) (.eqRefl c2559)))
      hc2559_lt).andE₂
  have hl_sum : Γ ⊢[PRAAx] rem (pred q * c4921 + three * (c4921 * c2362 * num 7)) q ≐
      rem (pred q * c2362) q := by
    have h1 : Γ ⊢[PRAAx] rem (pred q * c4921) q ≐ rem c1640 q :=
      hl1_1640.eqTrans (Division.div_mod_of_lt pow3_8_pos_succ hc1640_lt).andE₂.eqSymm
    have h2 : Γ ⊢[PRAAx] rem (three * (c4921 * c2362 * num 7)) q ≐ rem c2559 q :=
      hl2_2559.eqTrans (Division.div_mod_of_lt pow3_8_pos_succ hc2559_lt).andE₂.eqSymm
    have hadd : Γ ⊢[PRAAx] c1640 + c2559 ≐ c4199 := by
      dsimp only [c1640, c2559, c4199]
      apply deriveNat; ipra_simps; norm_num
    have h4199 : Γ ⊢[PRAAx] rem c4199 q ≐ c4199 :=
      (Division.div_mod_of_lt pow3_8_pos_succ hc4199_lt).andE₂
    exact (rem_add_congr pow3_8_pos_succ h1 h2).eqTrans
      (((congrAp2 remF hadd (.eqRefl q)).eqTrans h4199).eqTrans hr_4199.eqSymm)
  exact .andI hrem1 (.andI hrem2 hl_sum)

/-- Exact packed `X^4` coefficient `1836` from `3^4 · (-1/75) = 3^3 · (-1/25)`, verifying
`-1/4 + 3·(7/100) ≡ -1/25`, `3^4 · 1836 ≡ 4374`, and `4374 ≠ 0 (mod 3^8)`. -/
theorem four_site_packed_1836_check :
    let q : PTm n := pw three (num 8)
    let z := multiply (natCode (pw three three)) (negative (unitWeight (natCode one) (num 25)))
    Γ ⊢[PRAAx]
      integral three z ⋏
      scalarResidue three (num 8) z ≐ c1836 ⋏
      rem (pw three four * c1836) q ≐ c4374 ⋏
      rem (pred q * c4921 + three * (c4921 * c2362 * num 7)) q ≐ rem (pred q * c2362) q ⋏
      neg (c4374 ≐ zero) := by
  intro q z
  have h25_1 : Γ ⊢[PRAAx] le one (num 25 : PTm n) := Common.one_le_succ (num 24)
  have hnd25 : Γ ⊢[PRAAx] neg (dvd (three : PTm n) (num 25)) := by
    refine .impI ?_
    have h25eq : (dvd three (num 25) :: Γ) ⊢[PRAAx] (num 25 : PTm n) ≐ three * num 8 + one := by
      apply deriveNat; ipra_simps; norm_num
    have hr1 : (dvd three (num 25) :: Γ) ⊢[PRAAx] rem (num 25 : PTm n) three ≐ one :=
      (div_mod_unique_at (Common.succ_pos two) h25eq
        (lt_congr (.eqRefl one) three_eq_num3.eqSymm (num_lt_of_lt 1 3 (by omega)))).andE₂
    exact succ_ne_zero (hr1.eqSymm.eqTrans Prf.hyp0)
  have hr := prime_scaled_neg_unit_denom_residue three (num 8) three one (num 25) c2362
    prime_three h25_1 hnd25 four_site_inv25_mod_6561
  have hmul := four_site_neg25_and_error (n := n) (Γ := Γ)
  have hz_rem : Γ ⊢[PRAAx] scalarResidue three (num 8) z ≐ c1836 :=
    hr.andE₂.eqTrans
      ((congrAp2 remF (congrMul (.eqRefl _) (congrMul (.eqRefl _) (Common.mul_one_right c2362)))
        (.eqRefl q)).eqTrans hmul.andE₂.andE₁)
  have hne : Γ ⊢[PRAAx] neg ((c4374 : PTm n) ≐ zero) := by
    refine .impI ?_
    have hc1 : (((c4374 : PTm n) ≐ zero) :: Γ) ⊢[PRAAx] le one (c4374 : PTm n) :=
      le_congr (one_mul one) (.eqRefl _)
        (Common.mul_le_mul Common.one_le_two (Common.one_le_of_pos (Common.pos_pw (Common.succ_pos two) (num 7))))
    exact succ_ne_zero ((Common.pos_of_one_le hc1).eqSymm.eqTrans Prf.hyp0)
  exact .andI hr.andE₁ (.andI hz_rem (.andI hmul.andE₁ (.andI hmul.andE₂.andE₂ hne)))

/-- Unconditional four-site tower packet for `Φ₅(Y)` at `p = 3, k = 8, D = 8, a = 4, F = 32`
combining `tower_parameter_power_monic` and `four_site_tower_root_p3_H5`. -/
theorem four_site_tower_packet_p3_H5 [Coefficients] [ModularCoefficients] [MonicCoefficients]
    [CoordinateCoefficients] [PackedMonicCoefficients]
    (N S S0 T T₀ U0 V S₂ : PTm n)
    (size : Γ ⊢[PRAAx] lt (succ (num 32)) N)
    (inv :
      let A := cyclotomic5Seq N
      let q := pw three (num 8)
      let R := generatorRelation q (num 32)
        (substitutionVector q (num 32) N A (num 8) (coeffScale q (num 32) three U0))
      Γ ⊢[PRAAx] coeffMul q (num 32) R S U0 V ≐ coeffUnit q (num 32) R S) :
    let A := cyclotomic5Seq N
    let q := pw three (num 8)
    let R0 := generatorRelation q four (residueVector q four A)
    let Z_k := basis three four one
    let w0 := coeffScale q four one Z_k
    let Z_E := nthRootIter q four R0 S0 (coeffUnit q four R0 S0) (num 5) w0 (coeffScale q four two w0) (num 8)
    let R := generatorRelation q (num 32)
      (substitutionVector q (num 32) N A (num 8) (coeffScale q (num 32) three U0))
    let u0 := packedEval q (num 32) R S (basis q (num 32) one) four cyclotomic5SepSeq
    let W := newtonRoot q (num 32) R S (num 5) A (basis q (num 32) one) u0 (num 8 * num 8)
    let Z_𝒜 := packedEval q (num 32) R S W four Z_E
    let rI := generatorRelation three (num 16) (substitutionVector three (num 16) N A four (coeffZero three (num 16)))
    let xI := pairT (pairT three (num 32)) (packedEvalData three (num 16) rI T (basis three (num 16) one) (num 32))
    let wI := coeffPower three (num 16) rI T (basis three (num 16) one) (pw three (four * one))
    let X := packedEval q (num 32) R S (basis q (num 32) one) (succ four) A
    Γ ⊢[PRAAx]
      lt R (pw q (num 32)) ⋏
      coeffPower q (num 32) R S X (num 8) ≐ coeffScale q (num 32) three U0 ⋏
      coeffMul q (num 32) R S U0 V ≐ coeffUnit q (num 32) R S ⋏
      coeffHom packedEvalBody q four R0 S0 q (num 32) R S (packedEvalData q (num 32) R S W four) ⋏
      coeffScale q (num 32) one Z_𝒜 ≐ Z_𝒜 ⋏
      coeffPower q (num 32) R S Z_𝒜 (num 5) ≐ coeffUnit q (num 32) R S ⋏
      separatedPowers q (num 32) R S Z_𝒜 (num 5) ⋏
      inst2 (composeBody projectBody packedEvalBody) Z_𝒜 xI ≐
        packedEval three (num 16) rI T wI four Z_k := by
  intro A q R0 Z_k w0 Z_E R u0 W Z_𝒜 rI xI wI X
  have hk : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ (num 7)
  have hF : Γ ⊢[PRAAx] le two (num 32 : PTm n) := OrderTactics.num_le_num (a := 2) (b := 32) (by omega)
  have hG : Γ ⊢[PRAAx] le two (num 16 : PTm n) := OrderTactics.num_le_num (a := 2) (b := 16) (by omega)
  have hI : Γ ⊢[PRAAx] le one (four : PTm n) := Common.one_le_succ three
  have hFD : Γ ⊢[PRAAx] (num 8 : PTm n) * four ≐ num 32 := by apply deriveNat; ipra_simps; norm_num
  have hGI : Γ ⊢[PRAAx] (four : PTm n) * four ≐ num 16 := by apply deriveNat; ipra_simps; norm_num
  have hIE : Γ ⊢[PRAAx] (four : PTm n) + four ≐ num 8 := by apply deriveNat; ipra_simps; norm_num
  have hm : Γ ⊢[PRAAx] le (four : PTm n) (pw three (four * one)) :=
    le_congr (.eqRefl four) ((congrAp2 powF (Common.mul_one_right four) (.eqRefl three)).eqTrans pow3_4_eq_81).eqSymm
      (le_of_lt (num_lt_of_lt 4 81 (by omega)))
  have hq : Γ ⊢[PRAAx] le two q :=
    le_congr (.eqRefl two) four_site_3_pow_8.eqSymm
      (le_trans (OrderTactics.num_le_num (a := 2) (b := 81) (by omega))
        (le_congr (Common.mul_one_right _) (.eqRefl _)
          (mul_le_mul_left (num 81) (Order.succ_le_succ (zero_le (num 80))))))
  have haN : Γ ⊢[PRAAx] lt (four : PTm n) N :=
    let h5 : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ four := by apply deriveNat; ipra_simps; norm_num
    let h33 : Γ ⊢[PRAAx] (num 33 : PTm n) ≐ succ (num 32) := by apply deriveNat; ipra_simps; norm_num
    le_trans (le_congr h5 h33 (OrderTactics.num_le_num (a := 5) (b := 33) (by omega))) (le_of_lt size)
  have hlead : Γ ⊢[PRAAx] rem (entry A four) q ≐ one :=
    (congrAp2 remF (monic_word_seq_top three four (num 40) N haN) (.eqRefl q)).eqTrans
      (Division.div_mod_of_lt (Common.pos_pw (Common.succ_pos two) (num 8)) one_lt_6561).andE₂
  have hhigh := monic_word_seq_high_dvd (Γ := Γ) three four (num 40) N q
  have hpar := tower_parameter_power_monic three (num 8) (num 32) N A (num 8) four S U0
    hq hF hFD size haN hlead hhigh
  have hroot := four_site_tower_root_p3_H5 (num 8) (num 32) (num 16) N (num 8) four four S S0 T T₀
    U0 V S₂ one hk hF hFD size hG hGI hI hIE hm inv
  exact .andI hpar.andE₁ (.andI hpar.andE₂ (.andI inv hroot))

/-- Routed degree-4 normalized word read at word `(1, 1, 1, 2)` (index `2508`): evaluates to
`4374 ≡ 2 · 3^7 ≠ 0 (mod 3^8)` in the four-site tower. -/
theorem four_site_degree4_routed_read_p3_H5 [Coefficients] [ModularCoefficients] [MonicCoefficients]
    [CoordinateCoefficients]
    (R S X U V W_d A a w_c a_c m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw three (num 8)) (num 32)))
    (root : Γ ⊢[PRAAx] coeffPower (pw three (num 8)) (num 32) R S X (num 8) ≐
      coeffScale (pw three (num 8)) (num 32) three U)
    (inv : Γ ⊢[PRAAx] coeffMul (pw three (num 8)) (num 32) R S U V ≐
      coeffUnit (pw three (num 8)) (num 32) R S)
    (hWd : Γ ⊢[PRAAx] jetVanish (pw three (num 8)) (num 32) (wordLength four four) W_d
      (wordBlock four four * four))
    (hA : Γ ⊢[PRAAx] jetVanish (pw three (num 8)) (num 32) (wordLength four four) A a)
    (ha_block : Γ ⊢[PRAAx] le (wordBlock four four) a)
    (ha_two : Γ ⊢[PRAAx] lt (wordIndex four four (num 8) four) (a * two))
    (hw_entry : Γ ⊢[PRAAx] entry W_d (wordIndex four four (num 8) four) ≐
      coeffScale (pw three (num 8)) (num 32) w_c (coeffPower (pw three (num 8)) (num 32) R S X four))
    (ha_entry : Γ ⊢[PRAAx] entry A (wordIndex four four (num 8) four) ≐
      coeffScale (pw three (num 8)) (num 32) a_c (coeffUnit (pw three (num 8)) (num 32) R S))
    (hw_zero : Γ ⊢[PRAAx] rem w_c (pw three (num 8)) ≐ zero)
    (ha_routed : Γ ⊢[PRAAx] rem a_c (pw three (num 8)) ≐
      rem (pred (pw three (num 8)) * c2362) (pw three (num 8))) :
    let q := pw three (num 8)
    let N := wordLength four four
    let W_jet := jetAdd q (num 32) N (jetUnit q (num 32) R S N) W_d
    let E_jet := jetExponential three (num 8) (num 32) R S X four N A m
    let Y := jetMul q (num 32) R S N W_jet E_jet
    Γ ⊢[PRAAx]
      WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y (num 8) zero ≐ c4374 ⋏
      neg (WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y (num 8) zero ≐ zero) := by
  intro q N W_jet E_jet Y
  have h44 : Γ ⊢[PRAAx] (four : PTm n) + four ≐ num 8 := by apply deriveNat; ipra_simps; norm_num
  have hq_eq : Γ ⊢[PRAAx] pw (three : PTm n) (four + four) ≐ q := congrAp2 powF h44 (.eqRefl three)
  have hR' : Γ ⊢[PRAAx] lt R (pw (pw three (four + four)) (num 32)) :=
    lt_congr (.eqRefl R) (congrAp2 powF (.eqRefl _) hq_eq.eqSymm) hR
  have root' : Γ ⊢[PRAAx] coeffPower (pw three (four + four)) (num 32) R S X (num 8) ≐
      coeffScale (pw three (four + four)) (num 32) three U := by
    ipra_rw [hq_eq] using [subst_coeffPower, subst_coeffScale]
    exact root
  have inv' : Γ ⊢[PRAAx] coeffMul (pw three (four + four)) (num 32) R S U V ≐
      coeffUnit (pw three (four + four)) (num 32) R S := by
    ipra_rw [hq_eq] using [subst_coeffMul, subst_coeffUnit]
    exact inv
  have hWd' : Γ ⊢[PRAAx] jetVanish (pw three (four + four)) (num 32) N W_d
      (wordBlock four four * four) := by
    ipra_rw [hq_eq] using [subst_jetVanish]
    exact hWd
  have hA' : Γ ⊢[PRAAx] jetVanish (pw three (four + four)) (num 32) N A a := by
    ipra_rw [hq_eq] using [subst_jetVanish]
    exact hA
  have hw_entry' : Γ ⊢[PRAAx] entry W_d (wordIndex four four (num 8) four) ≐
      coeffScale (pw three (four + four)) (num 32) w_c
        (coeffPower (pw three (four + four)) (num 32) R S X four) := by
    ipra_rw [hq_eq] using [subst_coeffScale, subst_coeffPower]
    exact hw_entry
  have ha_entry' : Γ ⊢[PRAAx] entry A (wordIndex four four (num 8) four) ≐
      coeffScale (pw three (four + four)) (num 32) a_c
        (coeffUnit (pw three (four + four)) (num 32) R S) := by
    ipra_rw [hq_eq] using [subst_coeffScale, subst_coeffUnit]
    exact ha_entry
  have h1 := first_block_normalized_read_scalar three (num 8) four four (num 32) R S X U V W_d A a
    w_c a_c m (num 8) zero prime_three (Common.one_le_succ three) (by ipra_ring)
    (Common.one_le_succ (num 7)) (Common.one_le_succ (num 31)) hm hR' root' inv'
    four_site_word_3100_address.andE₁ hWd' hA' ha_block ha_two hw_entry' ha_entry'
  have hY_eq : Γ ⊢[PRAAx] jetMul (pw three (four + four)) (num 32) R S N
      (jetAdd (pw three (four + four)) (num 32) N (jetUnit (pw three (four + four)) (num 32) R S N) W_d)
      (jetExponential three (four + four) (num 32) R S X four N A m) ≐ Y := by
    ipra_rw [hq_eq, h44] using [subst_jetMul, subst_jetAdd, subst_jetUnit, subst_jetExponential]
  have hread_rem : Γ ⊢[PRAAx]
      WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y (num 8) zero ≐
      rem (pw three four * (weight three (four + four) four zero * w_c +
        weight three (four + four) four one * a_c)) q :=
    (WordRead.normalized_read_congr three (num 8) four four (num 32) R S X V _ Y (num 8) zero hY_eq).eqSymm.eqTrans
      (h1.andE₂.eqTrans (congrAp2 remF (.eqRefl _) hq_eq))
  have posq := pow3_8_pos_succ (n := n) (Γ := Γ)
  have hw0 : Γ ⊢[PRAAx] weight three (four + four) four zero ≐ pw three four := by
    have hlt81 : Γ ⊢[PRAAx] lt (pw (three : PTm n) four) q :=
      lt_congr pow3_4_eq_81.eqSymm four_site_3_pow_8.eqSymm
        (lt_congr (one_mul (num 81)) (.eqRefl _)
          (Order.mul_lt_mul_right (Common.one_le_succ (num 80)) (num_lt_of_lt 1 81 (by omega))))
    exact (weight_zero three (four + four) four prime_three).eqTrans
      ((congrAp2 remF (.eqRefl _) hq_eq).eqTrans (Division.div_mod_of_lt posq hlt81).andE₂)
  have hw1 : Γ ⊢[PRAAx] weight three (four + four) four one ≐ pw three three := by
    have hlt27 : Γ ⊢[PRAAx] lt (pw (three : PTm n) three) q :=
      lt_congr pow3_3_eq_27.eqSymm four_site_3_pow_8.eqSymm
        (lt_of_lt_of_le (num_lt_of_lt 27 81 (by omega))
          (le_congr (Common.mul_one_right _) (.eqRefl _)
            (mul_le_mul_left (num 81) (Order.succ_le_succ (zero_le (num 80))))))
    exact (weight_one three (four + four) three prime_three).eqTrans
      ((congrAp2 remF (.eqRefl _) hq_eq).eqTrans (Division.div_mod_of_lt posq hlt27).andE₂)
  have hw_part : Γ ⊢[PRAAx] rem (weight three (four + four) four zero * w_c) q ≐ rem zero q := by
    have h1 := (congrAp2 remF (congrMul hw0 (.eqRefl w_c)) (.eqRefl q)).eqTrans
      (rem_mul_congr_both posq (.eqRefl _)
        (hw_zero.eqTrans (Division.div_mod_of_lt posq (Common.one_le_of_pos posq)).andE₂.eqSymm))
    exact h1.eqTrans (congrAp2 remF (mul_zero _) (.eqRefl q))
  have ha_part : Γ ⊢[PRAAx] rem (weight three (four + four) four one * a_c) q ≐ rem c1836 q := by
    have h1 := (congrAp2 remF (congrMul hw1 (.eqRefl a_c)) (.eqRefl q)).eqTrans
      (rem_mul_congr_both posq (.eqRefl _) ha_routed)
    have h2 : Γ ⊢[PRAAx] rem (pw three three * (pred q * c2362)) q ≐ c1836 :=
      four_site_neg25_and_error.andE₂.andE₁
    exact h1.eqTrans (h2.eqTrans (Division.div_mod_of_lt posq c1836_lt_6561).andE₂.eqSymm)
  have hinner : Γ ⊢[PRAAx] rem (weight three (four + four) four zero * w_c +
      weight three (four + four) four one * a_c) q ≐ rem c1836 q :=
    (rem_add_congr posq hw_part ha_part).eqTrans (congrAp2 remF (zero_add c1836) (.eqRefl q))
  have houter : Γ ⊢[PRAAx] WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y (num 8) zero ≐
      c4374 :=
    hread_rem.eqTrans ((rem_mul_congr_both posq (.eqRefl _) hinner).eqTrans
      four_site_neg25_and_error.andE₁)
  refine .andI houter ?_
  refine .impI ?_
  exact four_site_packed_1836_check.andE₂.andE₂.andE₂.andE₂.wk.impE (houter.wk.eqSymm.eqTrans Prf.hyp0)

/-- Nonrouted degree-4 vanishing read in the four-site tower: whenever `3^4 ∣ (3^4 * w_c + 3^3 * a_c)`
(zero edge route, `G = W + error` is `3`-integral), `normalizedRead` vanishes modulo `3^8`. -/
theorem four_site_degree4_nonrouted_read_p3_H5 [Coefficients] [ModularCoefficients] [MonicCoefficients]
    [CoordinateCoefficients]
    (R S X U V W_d A a w_c a_c m j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw three (num 8)) (num 32)))
    (root : Γ ⊢[PRAAx] coeffPower (pw three (num 8)) (num 32) R S X (num 8) ≐
      coeffScale (pw three (num 8)) (num 32) three U)
    (inv : Γ ⊢[PRAAx] coeffMul (pw three (num 8)) (num 32) R S U V ≐
      coeffUnit (pw three (num 8)) (num 32) R S)
    (hw : Γ ⊢[PRAAx] word four four j four)
    (hWd : Γ ⊢[PRAAx] jetVanish (pw three (num 8)) (num 32) (wordLength four four) W_d
      (wordBlock four four * four))
    (hA : Γ ⊢[PRAAx] jetVanish (pw three (num 8)) (num 32) (wordLength four four) A a)
    (ha_block : Γ ⊢[PRAAx] le (wordBlock four four) a)
    (ha_two : Γ ⊢[PRAAx] lt (wordIndex four four j four) (a * two))
    (hw_entry : Γ ⊢[PRAAx] entry W_d (wordIndex four four j four) ≐
      coeffScale (pw three (num 8)) (num 32) w_c (coeffPower (pw three (num 8)) (num 32) R S X four))
    (ha_entry : Γ ⊢[PRAAx] entry A (wordIndex four four j four) ≐
      coeffScale (pw three (num 8)) (num 32) a_c (coeffUnit (pw three (num 8)) (num 32) R S))
    (hinteg : Γ ⊢[PRAAx] dvd (pw three four) (pw three four * w_c + pw three three * a_c)) :
    let q := pw three (num 8)
    let N := wordLength four four
    let W_jet := jetAdd q (num 32) N (jetUnit q (num 32) R S N) W_d
    let E_jet := jetExponential three (num 8) (num 32) R S X four N A m
    let Y := jetMul q (num 32) R S N W_jet E_jet
    Γ ⊢[PRAAx] WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y j zero ≐ zero := by
  intro q N W_jet E_jet Y
  have h44 : Γ ⊢[PRAAx] (four : PTm n) + four ≐ num 8 := by apply deriveNat; ipra_simps; norm_num
  have hq_eq : Γ ⊢[PRAAx] pw (three : PTm n) (four + four) ≐ q := congrAp2 powF h44 (.eqRefl three)
  have hR' : Γ ⊢[PRAAx] lt R (pw (pw three (four + four)) (num 32)) :=
    lt_congr (.eqRefl R) (congrAp2 powF (.eqRefl _) hq_eq.eqSymm) hR
  have root' : Γ ⊢[PRAAx] coeffPower (pw three (four + four)) (num 32) R S X (num 8) ≐
      coeffScale (pw three (four + four)) (num 32) three U := by
    ipra_rw [hq_eq] using [subst_coeffPower, subst_coeffScale]
    exact root
  have inv' : Γ ⊢[PRAAx] coeffMul (pw three (four + four)) (num 32) R S U V ≐
      coeffUnit (pw three (four + four)) (num 32) R S := by
    ipra_rw [hq_eq] using [subst_coeffMul, subst_coeffUnit]
    exact inv
  have hWd' : Γ ⊢[PRAAx] jetVanish (pw three (four + four)) (num 32) N W_d
      (wordBlock four four * four) := by
    ipra_rw [hq_eq] using [subst_jetVanish]
    exact hWd
  have hA' : Γ ⊢[PRAAx] jetVanish (pw three (four + four)) (num 32) N A a := by
    ipra_rw [hq_eq] using [subst_jetVanish]
    exact hA
  have hw_entry' : Γ ⊢[PRAAx] entry W_d (wordIndex four four j four) ≐
      coeffScale (pw three (four + four)) (num 32) w_c
        (coeffPower (pw three (four + four)) (num 32) R S X four) := by
    ipra_rw [hq_eq] using [subst_coeffScale, subst_coeffPower]
    exact hw_entry
  have ha_entry' : Γ ⊢[PRAAx] entry A (wordIndex four four j four) ≐
      coeffScale (pw three (four + four)) (num 32) a_c
        (coeffUnit (pw three (four + four)) (num 32) R S) := by
    ipra_rw [hq_eq] using [subst_coeffScale, subst_coeffUnit]
    exact ha_entry
  have h1 := first_block_normalized_read_scalar three (num 8) four four (num 32) R S X U V W_d A a
    w_c a_c m j zero prime_three (Common.one_le_succ three) (by ipra_ring)
    (Common.one_le_succ (num 7)) (Common.one_le_succ (num 31)) hm hR' root' inv'
    hw hWd' hA' ha_block ha_two hw_entry' ha_entry'
  have hY_eq : Γ ⊢[PRAAx] jetMul (pw three (four + four)) (num 32) R S N
      (jetAdd (pw three (four + four)) (num 32) N (jetUnit (pw three (four + four)) (num 32) R S N) W_d)
      (jetExponential three (four + four) (num 32) R S X four N A m) ≐ Y := by
    ipra_rw [hq_eq, h44] using [subst_jetMul, subst_jetAdd, subst_jetUnit, subst_jetExponential]
  have hread_rem : Γ ⊢[PRAAx]
      WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y j zero ≐
      rem (pw three four * (weight three (four + four) four zero * w_c +
        weight three (four + four) four one * a_c)) q :=
    (WordRead.normalized_read_congr three (num 8) four four (num 32) R S X V _ Y j zero hY_eq).eqSymm.eqTrans
      (h1.andE₂.eqTrans (congrAp2 remF (.eqRefl _) hq_eq))
  have posq := pow3_8_pos_succ (n := n) (Γ := Γ)
  have hw0 : Γ ⊢[PRAAx] weight three (four + four) four zero ≐ pw three four := by
    have hlt81 : Γ ⊢[PRAAx] lt (pw (three : PTm n) four) q :=
      lt_congr pow3_4_eq_81.eqSymm four_site_3_pow_8.eqSymm
        (lt_congr (one_mul (num 81)) (.eqRefl _)
          (Order.mul_lt_mul_right (Common.one_le_succ (num 80)) (num_lt_of_lt 1 81 (by omega))))
    exact (weight_zero three (four + four) four prime_three).eqTrans
      ((congrAp2 remF (.eqRefl _) hq_eq).eqTrans (Division.div_mod_of_lt posq hlt81).andE₂)
  have hw1 : Γ ⊢[PRAAx] weight three (four + four) four one ≐ pw three three := by
    have hlt27 : Γ ⊢[PRAAx] lt (pw (three : PTm n) three) q :=
      lt_congr pow3_3_eq_27.eqSymm four_site_3_pow_8.eqSymm
        (lt_of_lt_of_le (num_lt_of_lt 27 81 (by omega))
          (le_congr (Common.mul_one_right _) (.eqRefl _)
            (mul_le_mul_left (num 81) (Order.succ_le_succ (zero_le (num 80))))))
    exact (weight_one three (four + four) three prime_three).eqTrans
      ((congrAp2 remF (.eqRefl _) hq_eq).eqTrans (Division.div_mod_of_lt posq hlt27).andE₂)
  have hsum_mod : Γ ⊢[PRAAx] rem (weight three (four + four) four zero * w_c +
      weight three (four + four) four one * a_c) q ≐
      rem (pw three four * w_c + pw three three * a_c) q :=
    congrAp2 remF (congrAdd (congrMul hw0 (.eqRefl w_c)) (congrMul hw1 (.eqRefl a_c))) (.eqRefl q)
  have hfac := eq_of_dvd' (Common.pos_pw (Common.succ_pos two) four) hinteg
  have hdvd_q : Γ ⊢[PRAAx] dvd q (pw three four * (pw three four * w_c + pw three three * a_c)) := by
    have hq_mul : Γ ⊢[PRAAx] pw three four * (pw three four * w_c + pw three three * a_c) ≐
        q * quo (pw three four * w_c + pw three three * a_c) (pw three four) :=
      (congrMul (.eqRefl _) hfac).eqTrans
        ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul ((pw_add three four four).eqSymm.eqTrans hq_eq) (.eqRefl _)))
    exact dvd_congr hq_mul.eqSymm (dvd_mul' posq _ (dvd_self' posq))
  exact hread_rem.eqTrans
    ((rem_mul_congr_both posq (.eqRefl _) hsum_mod).eqTrans hdvd_q)

/-- Transporting the four-site degree-4 presentation, distinguished generators `(W_alt, X_alt)`,
`jetExponential`, and `degreeFactor` across any isomorphic monic presentation `(3^8, 32, R_alt, S_alt)`
↔ `(3^8, 32, R_tower, S_tower)`. -/
theorem four_site_degree4_read_transport_iso [Coefficients] [ModularCoefficients] [MonicCoefficients]
    [CoordinateCoefficients]
    (Ψ₀ : PTm 2) (R_alt S_alt R_tower S_tower X_alt V_alt X_to z₀ W_tower X_tower Z_alt
      N A_alt B_tower m : PTm n)
    (hR : Γ ⊢[PRAAx] lt R_alt (pw (pw three (num 8)) (num 32)))
    (hr : Γ ⊢[PRAAx] lt R_tower (pw (pw three (num 8)) (num 32)))
    (root : Γ ⊢[PRAAx] packedEval (pw three (num 8)) (num 32) R_tower S_tower X_to (num 32)
      (coeffPower (pw three (num 8)) (num 32) R_alt S_alt (basis (pw three (num 8)) (num 32) one) (num 32)) ≐
      coeffPower (pw three (num 8)) (num 32) R_tower S_tower X_to (num 32))
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ three (pw three (num 8)) (num 32) R_tower S_tower X_to z₀)
    (hleft : Γ ⊢[PRAAx] modPLeftInv Ψ₀ three (pw three (num 8)) (num 32) R_tower S_tower X_to z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ three (num 32) z₀)
    (hW_red : Γ ⊢[PRAAx] coeffScale (pw three (num 8)) (num 32) one W_tower ≐ W_tower)
    (hX_red : Γ ⊢[PRAAx] coeffScale (pw three (num 8)) (num 32) one X_tower ≐ X_tower) :
    let q := pw three (num 8)
    let fwdData := packedEvalData q (num 32) R_tower S_tower X_to (num 32)
    let bwdData := padicLiftParam three q (num 32) R_tower S_tower X_to z₀ (num 8)
    let W_alt := inst2 (padicLiftBody Ψ₀) W_tower bwdData
    let X_gen := inst2 (padicLiftBody Ψ₀) X_tower bwdData
    Γ ⊢[PRAAx]
      coeffHom packedEvalBody q (num 32) R_alt S_alt q (num 32) R_tower S_tower fwdData ⋏
      coeffHom (padicLiftBody Ψ₀) q (num 32) R_tower S_tower q (num 32) R_alt S_alt bwdData ⋏
      inst2 packedEvalBody W_alt fwdData ≐ W_tower ⋏
      inst2 packedEvalBody X_gen fwdData ≐ X_tower ⋏
      jetMap packedEvalBody N fwdData (jetExponential three (num 8) (num 32) R_alt S_alt Z_alt four N A_alt m) ≐
        jetExponential three (num 8) (num 32) R_tower S_tower (inst2 packedEvalBody Z_alt fwdData) four N
          (jetMap packedEvalBody N fwdData A_alt) m ⋏
      jetMap (padicLiftBody Ψ₀) N bwdData (jetExponential three (num 8) (num 32) R_tower S_tower W_tower four N B_tower m) ≐
        jetExponential three (num 8) (num 32) R_alt S_alt (inst2 (padicLiftBody Ψ₀) W_tower bwdData) four N
          (jetMap (padicLiftBody Ψ₀) N bwdData B_tower) m ⋏
      inst2 packedEvalBody (degreeFactor q (num 32) R_alt S_alt X_alt V_alt (num 8) four) fwdData ≐
        degreeFactor q (num 32) R_tower S_tower (inst2 packedEvalBody X_alt fwdData)
          (inst2 packedEvalBody V_alt fwdData) (num 8) four := by
  intro q fwdData bwdData W_alt X_gen
  have hk : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ (num 7)
  have hF : Γ ⊢[PRAAx] le two (num 32 : PTm n) := OrderTactics.num_le_num (a := 2) (b := 32) (by omega)
  have hiso := tower_monic_presentation_iso Ψ₀ three (num 8) (num 32) R_alt S_alt R_tower S_tower
    X_to z₀ W_tower X_tower prime_three.andE₁ hk hF hR hr root hright hleft hzero hW_red hX_red
  have hexp := tower_monic_presentation_exponential_transport Ψ₀ three (num 8) (num 32)
    R_alt S_alt R_tower S_tower X_to z₀ Z_alt W_tower four N A_alt B_tower m
    prime_three.andE₁ hk hF hR hr root hright hleft hzero
  have hfwd := hiso.andE₁
  have hdeg : Γ ⊢[PRAAx]
      inst2 packedEvalBody (degreeFactor q (num 32) R_alt S_alt X_alt V_alt (num 8) four) fwdData ≐
      degreeFactor q (num 32) R_tower S_tower (inst2 packedEvalBody X_alt fwdData)
        (inst2 packedEvalBody V_alt fwdData) (num 8) four := by
    unfold degreeFactor
    refine (coeff_map_mul packedEvalBody q (num 32) R_alt S_alt q (num 32) R_tower S_tower fwdData
      _ _ hfwd).eqTrans ?_
    exact mul_pair_congr q (num 32) R_tower S_tower
      (coeff_map_power packedEvalBody q (num 32) R_alt S_alt q (num 32) R_tower S_tower fwdData
        X_alt (monus (num 8) one * four) hfwd)
      (coeff_map_power packedEvalBody q (num 32) R_alt S_alt q (num 32) R_tower S_tower fwdData
        V_alt four hfwd)
  exact .andI hiso.andE₁ (.andI hiso.andE₂.andE₁ (.andI hiso.andE₂.andE₂.andE₁
    (.andI hiso.andE₂.andE₂.andE₂ (.andI hexp.andE₁ (.andI hexp.andE₂ hdeg)))))

end FourSiteDegreeFourRead

#print axioms exp_ratio_zero
#print axioms exp_ratio_one
#print axioms scalar_residue_nat_rem
#print axioms weight_zero
#print axioms weight_one
#print axioms unit_denom_residue
#print axioms neg_unit_denom_residue
#print axioms prime_scaled_neg_unit_denom_residue
#print axioms p_integral_add_cleared_residue
#print axioms jet_exponential_zero_entry
#print axioms jet_exponential_vanish_below
#print axioms jet_exponential_first_order_entry
#print axioms jet_mul_unit_plus_deg_d_at
#print axioms first_block_normalized_read_scalar
#print axioms subst_c4921
#print axioms subst_c2362
#print axioms subst_c1836
#print axioms subst_c2508
#print axioms subst_c4374
#print axioms four_site_3_pow_7
#print axioms four_site_3_pow_8
#print axioms four_site_inv4_mod_6561
#print axioms four_site_inv25_mod_6561
#print axioms four_site_word_3100_address
#print axioms four_site_neg_quarter_residue
#print axioms four_site_packed_1836_check
#print axioms four_site_tower_packet_p3_H5
#print axioms four_site_degree4_routed_read_p3_H5
#print axioms four_site_degree4_nonrouted_read_p3_H5
#print axioms four_site_degree4_read_transport_iso

end LeanProofs.IPRA.Algebra.FiniteSeries
