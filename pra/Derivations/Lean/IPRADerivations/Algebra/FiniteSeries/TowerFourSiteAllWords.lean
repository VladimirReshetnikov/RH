import IPRADerivations.Algebra.FiniteSeries.TowerFourSiteRead
import IPRADerivations.Algebra.FiniteSeries.RationalDegreeFactor
import IPRADerivations.Foundations.KroneckerSubstitution
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ResidueProducts
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # All-35-Word Four-Site Realization and Scalar Symmetry Obstruction in iPRA

Formalizes in iPRA (outside `GRH/`, with zero `GRH` imports, zero custom axioms, and zero
rational canonical-equality calls):

1. **Section 1 (`ScalarFourCycleObstruction`)**:
   Object-language iPRA formalization of the scalar 4-cycle obstruction (`Frontier.no_four_cycle`):
   `x^3 ≡ x (mod 3)` (`cube_rem_three`), symmetry of weighted diagonal sums modulo 3
   (`scalar_four_cell_symm`), and impossibility of realizing the asymmetric partner matrix
   (`partner(1,2) = 1`, `partner(2,1) = 0`) by any scalar cell (`scalar_no_four_cycle`).
2. **Section 2 (`FourSiteWordClassification`)**:
   Exact base-5 word decoding (`four_site_base5_reconstruct`, `four_site_word_iff_digits`),
   conceptual mod-5 classification of ALL 35 degree-4 words (`four_site_div5_iff`) isolating
   the 4 routed words `{8, 76, 140, 400}` (`four_site_routed_words_valid`) and 3 balanced
   nonrouted words `{60, 156, 252}` (`four_site_balanced_words_valid`) via uniqueness of
   division by `3` without 35-case enumeration, uniform mod-3 multinomial congruence
   (`four_site_multinomial_mod3`), `3`-integrality, cleared mod-`3^8` residues (`4374` on
   `{8, 76, 140, 400}`, `0` on the other 31 words), and exact rational target/error equations
   across all 35 words (`four_site_all35_error_and_target_identities`).
3. **Section 3 (`FourSiteAll35NormalizedRead`)**:
   Uniform `WordRead.normalizedRead` realization for ALL 35 degree-4 words and ALL 32 algebra
   coordinates in the `Φ₅(Y)^8 - 3 U₀` tower (`four_site_all35_normalized_read_p3_H5`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four prime_three)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.Analysis.ExponentialScalar (weight subst_weight)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word decode decode_at word_bound)
open private degreeBody degree_body_at exponentBody exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
  (totalDegree substitutedExponent)
open LeanProofs.IPRA.Probability.ProductPower (dg dg_low dg_top)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_mul' eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds
  (natCode subst_natCode natCode_congr natCode_add natCode_multiply)
open LeanProofs.IPRA.Analysis.RationalArithmetic
  (add multiply negative subst_negative select subst_select select_zero select_one
   recode add_guard negative_guard multiply_guard)
open LeanProofs.IPRA.Analysis.RationalAlgebra
  (add_congr add_associative add_commutative multiply_congr multiply_associative multiply_commutative
   multiply_add multiply_negative negative_congr negative_add minusOne negative_minus_multiply)
open LeanProofs.IPRA.Analysis.RationalDivision
  (add_zero_left add_zero_right multiply_zero_right multiply_one_right)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral
  (integral integral_multiply integral_negative integral_normalize subst_integral)
open LeanProofs.IPRA.Analysis.RationalNaturalFractions
  (unitWeight subst_unitWeight inverseNat inverse_nat unit_weight_cancel)
open LeanProofs.IPRA.Analysis.RationalNormalForm (wellFormed normalize_well_formed)
open LeanProofs.IPRA.Analysis.RationalHalfNinthProductLower (add_negative_cancel)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
  (scalarResidue subst_scalarResidue scalar_residue_product nat_integral scalar_residue_lt)

/-! ## Compact Numeral Abbreviations and Arithmetic Helpers -/

section SmallNumeralConstants

/-- Small encoding of word index `140` (`(2,2,2,4)`). -/
def c140 {n : ℕ} : PTm n := num 14 * num 10
/-- Small encoding of word index `156` (`(1,2,3,4)`). -/
def c156 {n : ℕ} : PTm n := num 15 * num 10 + num 6
/-- Small encoding of word index `252` (`(1,1,4,4)`). -/
def c252 {n : ℕ} : PTm n := num 25 * num 10 + num 2
/-- Small encoding of word index `400` (`(3,4,4,4)`). -/
def c400 {n : ℕ} : PTm n := num 4 * num 100
/-- Small encoding of packed address `2576` (`(1,3,3,3)`). -/
def c2576 {n : ℕ} : PTm n := num 25 * num 100 + num 76
/-- Small encoding of packed address `2640` (`(2,2,2,4)`). -/
def c2640 {n : ℕ} : PTm n := num 26 * num 100 + num 40
/-- Small encoding of packed address `2900` (`(3,4,4,4)`). -/
def c2900 {n : ℕ} : PTm n := num 29 * num 100

theorem subst_c140 {n m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (c140 : PTm n) = c140 := by simp [c140]
theorem subst_c156 {n m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (c156 : PTm n) = c156 := by simp [c156]
theorem subst_c252 {n m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (c252 : PTm n) = c252 := by simp [c252]
theorem subst_c400 {n m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (c400 : PTm n) = c400 := by simp [c400]
theorem subst_c2576 {n m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (c2576 : PTm n) = c2576 := by simp [c2576]
theorem subst_c2640 {n m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (c2640 : PTm n) = c2640 := by simp [c2640]
theorem subst_c2900 {n m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (c2900 : PTm n) = c2900 := by simp [c2900]

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem three_eq_num3 : Γ ⊢[PRAAx] (three : PTm n) ≐ num 3 := by
  apply deriveNat; ipra_simps; norm_num

private theorem num_lt_of_lt (a b : ℕ) (h : a < b) : Γ ⊢[PRAAx] lt (num a : PTm n) (num b) :=
  OrderTactics.num_le_num (a := a + 1) (b := b) h

private theorem le_one_cases (x : PTm n) (hx : Γ ⊢[PRAAx] le x one) :
    Γ ⊢[PRAAx] (x ≐ zero) ⋎ (x ≐ one) := by
  refine .orE (zero_or_succ x) (.orI₁ Prf.hyp0) (.orI₂ ?_)
  have hpx : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] le (pred x) zero :=
    Order.le_of_lt_succ (le_congr Prf.hyp0 (.eqRefl one) hx.wk)
  exact Prf.hyp0.eqTrans (congrSucc (le_antisymm hpx (zero_le _)))

private theorem le_two_cases (x : PTm n) (hx : Γ ⊢[PRAAx] le x two) :
    Γ ⊢[PRAAx] (x ≐ zero) ⋎ (x ≐ one) ⋎ (x ≐ two) := by
  refine .orE (zero_or_succ x) (.orI₁ Prf.hyp0) (.orI₂ ?_)
  have hpx : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] le (pred x) one :=
    Order.le_of_lt_succ (le_congr Prf.hyp0 (.eqRefl two) hx.wk)
  exact .orE (le_one_cases (pred x) hpx)
    (.orI₁ (Prf.hyp0.wk.eqTrans (congrSucc Prf.hyp0)))
    (.orI₂ (Prf.hyp0.wk.eqTrans (congrSucc Prf.hyp0)))

private theorem le_three_cases (x : PTm n) (hx : Γ ⊢[PRAAx] le x three) :
    Γ ⊢[PRAAx] (x ≐ zero) ⋎ (x ≐ one) ⋎ (x ≐ two) ⋎ (x ≐ three) := by
  refine .orE (zero_or_succ x) (.orI₁ Prf.hyp0) (.orI₂ ?_)
  have hpx : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] le (pred x) two :=
    Order.le_of_lt_succ (le_congr Prf.hyp0 (.eqRefl three) hx.wk)
  exact .orE (le_two_cases (pred x) hpx)
    (.orI₁ (Prf.hyp0.wk.eqTrans (congrSucc Prf.hyp0)))
    (.orE Prf.hyp0
      (.orI₂ (.orI₁ (Prf.hyp0.wk.wk.eqTrans (congrSucc Prf.hyp0))))
      (.orI₂ (.orI₂ (Prf.hyp0.wk.wk.eqTrans (congrSucc Prf.hyp0)))))

private theorem sum_three_eq_one {a b c : PTm n} (h : Γ ⊢[PRAAx] a + b + c ≐ one) :
    Γ ⊢[PRAAx]
      (a ≐ one ⋏ b ≐ zero ⋏ c ≐ zero) ⋎
      (a ≐ zero ⋏ b ≐ one ⋏ c ≐ zero) ⋎
      (a ≐ zero ⋏ b ≐ zero ⋏ c ≐ one) := by
  have ha1 : Γ ⊢[PRAAx] le a one :=
    le_congr (.eqRefl a) h (le_trans (le_add_right a b) (le_add_right (a + b) c))
  refine .orE (le_one_cases a ha1) ?_ ?_
  · have hbc : ((a ≐ zero) :: Γ) ⊢[PRAAx] b + c ≐ one := by
      refine withEq Prf.hyp0 fun ha => withEq h.wk fun hs => ?_
      apply deriveNat; ipra_simps; linear_combination hs - ha
    have hb1 : ((a ≐ zero) :: Γ) ⊢[PRAAx] le b one := le_congr (.eqRefl b) hbc (le_add_right b c)
    refine .orE (le_one_cases b hb1) ?_ ?_
    · have hc1 : ((b ≐ zero) :: (a ≐ zero) :: Γ) ⊢[PRAAx] c ≐ one := by
        refine withEq Prf.hyp0 fun hb => withEq hbc.wk fun hs => ?_
        apply deriveNat; ipra_simps; linear_combination hs - hb
      exact .orI₂ (.orI₂ (.andI Prf.hyp1 (.andI Prf.hyp0 hc1)))
    · have hc0 : ((b ≐ one) :: (a ≐ zero) :: Γ) ⊢[PRAAx] c ≐ zero := by
        refine withEq Prf.hyp0 fun hb => withEq hbc.wk fun hs => ?_
        apply deriveNat; ipra_simps; linear_combination hs - hb
      exact .orI₂ (.orI₁ (.andI Prf.hyp1 (.andI Prf.hyp0 hc0)))
  · have hbc0 : ((a ≐ one) :: Γ) ⊢[PRAAx] b + c ≐ zero := by
      refine withEq Prf.hyp0 fun ha => withEq h.wk fun hs => ?_
      apply deriveNat; ipra_simps; linear_combination hs - ha
    have hb0 : ((a ≐ one) :: Γ) ⊢[PRAAx] b ≐ zero :=
      le_antisymm (le_congr (.eqRefl b) hbc0 (le_add_right b c)) (zero_le b)
    have hc0 : ((a ≐ one) :: Γ) ⊢[PRAAx] c ≐ zero :=
      le_antisymm (le_congr (.eqRefl c) hbc0 (le_add_left c b)) (zero_le c)
    exact .orI₁ (.andI Prf.hyp0 (.andI hb0 hc0))

private theorem sum_two_eq_two {a b : PTm n} (h : Γ ⊢[PRAAx] a + b ≐ two) :
    Γ ⊢[PRAAx] (a ≐ zero ⋏ b ≐ two) ⋎ (a ≐ one ⋏ b ≐ one) ⋎ (a ≐ two ⋏ b ≐ zero) := by
  have ha2 : Γ ⊢[PRAAx] le a two := le_congr (.eqRefl a) h (le_add_right a b)
  refine .orE (le_two_cases a ha2) ?_ ?_
  · have hb2 : ((a ≐ zero) :: Γ) ⊢[PRAAx] b ≐ two := by
      refine withEq Prf.hyp0 fun ha => withEq h.wk fun hs => ?_
      apply deriveNat; ipra_simps; linear_combination hs - ha
    exact .orI₁ (.andI Prf.hyp0 hb2)
  · refine .orE Prf.hyp0 ?_ ?_
    · have hb1 : ((a ≐ one) :: (a ≐ one ⋎ a ≐ two) :: Γ) ⊢[PRAAx] b ≐ one := by
        refine withEq Prf.hyp0 fun ha => withEq h.wk.wk fun hs => ?_
        apply deriveNat; ipra_simps; linear_combination hs - ha
      exact .orI₂ (.orI₁ (.andI Prf.hyp0 hb1))
    · have hb0 : ((a ≐ two) :: (a ≐ one ⋎ a ≐ two) :: Γ) ⊢[PRAAx] b ≐ zero := by
        refine withEq Prf.hyp0 fun ha => withEq h.wk.wk fun hs => ?_
        apply deriveNat; ipra_simps; linear_combination hs - ha
      exact .orI₂ (.orI₂ (.andI Prf.hyp0 hb0))

private theorem mul_natCode_cancel' (d x y : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hx : Γ ⊢[PRAAx] wellFormed x) (hy : Γ ⊢[PRAAx] wellFormed y)
    (h : Γ ⊢[PRAAx] multiply x (natCode d) ≐ multiply y (natCode d)) :
    Γ ⊢[PRAAx] x ≐ y := by
  have cancel : ∀ u : PTm n, (Γ ⊢[PRAAx] wellFormed u) →
      (Γ ⊢[PRAAx] multiply (multiply u (natCode d)) (inverseNat d) ≐ u) := fun u hu =>
    (multiply_associative u (natCode d) (inverseNat d)).eqTrans
      ((multiply_congr (.eqRefl u) (inverse_nat d hd)).eqTrans
        (Analysis.RationalSumConstants.multiply_one_right u hu))
  exact (cancel x hx).eqSymm.eqTrans ((multiply_congr h (.eqRefl (inverseNat d))).eqTrans (cancel y hy))

private theorem recode_wf (x : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] recode x ≐ x :=
  (multiply_one_right x).eqSymm.eqTrans (Analysis.RationalSumConstants.multiply_one_right x hx)

private theorem add_zero_left_wf (x : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] add (natCode zero) x ≐ x :=
  (add_zero_left x).eqTrans (recode_wf x hx)

private theorem add_zero_right_wf (x : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] add x (natCode zero) ≐ x :=
  (add_zero_right x).eqTrans (recode_wf x hx)

private theorem neg_natCode_zero :
    Γ ⊢[PRAAx] negative (natCode (zero : PTm n)) ≐ natCode zero :=
  (negative_minus_multiply (natCode (zero : PTm n))).eqTrans (multiply_zero_right minusOne)

private theorem multiply_negative_left (a b : PTm n) :
    Γ ⊢[PRAAx] multiply (negative a) b ≐ negative (multiply a b) :=
  (multiply_commutative _ _).eqTrans
    ((multiply_negative b a).eqTrans (negative_congr (multiply_commutative b a)))

private theorem unitWeight_zero_num (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] unitWeight (natCode zero) b ≐ natCode zero := by
  refine mul_natCode_cancel' b (unitWeight (natCode zero) b) (natCode zero) hb
    (multiply_guard _ _) (normalize_well_formed _ _ (le_refl one)) ?_
  have hl := (unit_weight_cancel (natCode zero) b hb (normalize_well_formed _ _ (le_refl one))).eqSymm
  have hr : Γ ⊢[PRAAx] multiply (natCode (zero : PTm n)) (natCode b) ≐ natCode zero := (natCode_multiply (zero : PTm n) b).eqTrans (natCode_congr (zero_mul b))
  exact hl.eqTrans hr.eqSymm

private theorem unitWeight_mul_nat (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] multiply (unitWeight (natCode a) b) (natCode b) ≐ natCode a :=
  (unit_weight_cancel (natCode a) b hb (normalize_well_formed _ _ (le_refl one))).eqSymm

private theorem unitWeight_mul_k (a b k : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] multiply (unitWeight (natCode a) b) (natCode (b * k)) ≐ natCode (a * k) :=
  (multiply_congr (.eqRefl _) (natCode_multiply b k).eqSymm).eqTrans
    ((multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (unitWeight_mul_nat a b hb) (.eqRefl _)).eqTrans (natCode_multiply a k)))

private theorem unitWeight_mul_k_right (a b k : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] multiply (natCode (b * k)) (unitWeight (natCode a) b) ≐ natCode (a * k) :=
  (multiply_commutative _ _).eqTrans (unitWeight_mul_k a b k hb)

private theorem mul_sub_eq_of_cleared (a b c d A B C : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (ha : Γ ⊢[PRAAx] wellFormed a)
    (hA : Γ ⊢[PRAAx] multiply a (natCode d) ≐ natCode A)
    (hB : Γ ⊢[PRAAx] multiply b (natCode d) ≐ natCode B)
    (hC : Γ ⊢[PRAAx] multiply c (natCode d) ≐ natCode C)
    (hadd : Γ ⊢[PRAAx] A + C ≐ B) :
    Γ ⊢[PRAAx] add b (negative c) ≐ a := by
  refine mul_natCode_cancel' d _ _ hd (add_guard _ _) ha ?_
  have hmul : Γ ⊢[PRAAx] multiply (add b (negative c)) (natCode d) ≐
      add (natCode B) (negative (natCode C)) :=
    (multiply_commutative _ _).eqTrans
      ((multiply_add (natCode d) b (negative c)).eqTrans
        (add_congr ((multiply_commutative _ _).eqTrans hB)
          ((multiply_negative (natCode d) c).eqTrans
            (negative_congr ((multiply_commutative _ _).eqTrans hC)))))
  have hcanc : Γ ⊢[PRAAx] add (natCode B) (negative (natCode C)) ≐ natCode A :=
    (add_congr (natCode_congr hadd.eqSymm) (.eqRefl _)).eqTrans
      ((add_congr (natCode_add A C).eqSymm (.eqRefl _)).eqTrans
        (add_negative_cancel (natCode A) (natCode C) (normalize_well_formed _ _ (le_refl one))))
  exact hmul.eqTrans (hcanc.eqTrans hA.eqSymm)

private theorem mul_sub_neg_eq_of_cleared (a b c d A B C : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (hA : Γ ⊢[PRAAx] multiply a (natCode d) ≐ natCode A)
    (hB : Γ ⊢[PRAAx] multiply b (natCode d) ≐ natCode B)
    (hC : Γ ⊢[PRAAx] multiply c (natCode d) ≐ natCode C)
    (hadd : Γ ⊢[PRAAx] A + B ≐ C) :
    Γ ⊢[PRAAx] add b (negative c) ≐ negative a := by
  refine mul_natCode_cancel' d _ _ hd (add_guard _ _) (negative_guard _) ?_
  have hmul : Γ ⊢[PRAAx] multiply (add b (negative c)) (natCode d) ≐
      add (natCode B) (negative (natCode C)) :=
    (multiply_commutative _ _).eqTrans
      ((multiply_add (natCode d) b (negative c)).eqTrans
        (add_congr ((multiply_commutative _ _).eqTrans hB)
          ((multiply_negative (natCode d) c).eqTrans
            (negative_congr ((multiply_commutative _ _).eqTrans hC)))))
  have hnegC : Γ ⊢[PRAAx] negative (natCode C) ≐
      add (negative (natCode A)) (negative (natCode B)) :=
    (negative_congr (natCode_congr hadd.eqSymm)).eqTrans
      ((negative_congr (natCode_add A B).eqSymm).eqTrans (negative_add _ _))
  have hcanc : Γ ⊢[PRAAx] add (natCode B) (negative (natCode C)) ≐ negative (natCode A) :=
    ((add_congr (.eqRefl _) hnegC).eqTrans
      ((add_associative _ _ _).eqSymm.eqTrans (add_congr (add_commutative _ _) (.eqRefl _)))).eqTrans
      (add_negative_cancel (negative (natCode A)) (natCode B) (negative_guard _))
  have hrhs : Γ ⊢[PRAAx] multiply (negative a) (natCode d) ≐ negative (natCode A) :=
    (multiply_negative_left a (natCode d)).eqTrans (negative_congr hA)
  exact hmul.eqTrans (hcanc.eqTrans hrhs.eqSymm)

private theorem add_lt_add_of_le_of_lt {a b c d : PTm n}
    (hab : Γ ⊢[PRAAx] le a b) (hcd : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] lt (a + c) (b + d) :=
  le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add hab hcd)

private theorem quo_one_eq (a : PTm n) : Γ ⊢[PRAAx] quo a one ≐ a :=
  (div_mod_unique_at (Common.succ_pos zero) (by ipra_ring : Γ ⊢[PRAAx] a ≐ one * a + zero)
    (Order.succ_le_succ (zero_le zero))).andE₁

private theorem ne_of_lt_diff {a b d : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] a + d ≐ b) :
    Γ ⊢[PRAAx] neg (a ≐ b) :=
  Common.ne_of_lt (le_congr (by ipra_ring : Γ ⊢[PRAAx] a + one ≐ succ a) he
    (Common.add_le_add (le_refl a) hd))

end SmallNumeralConstants

/-! ## Section 1: Scalar 4-Cycle Symmetry Obstruction in iPRA (`Frontier.no_four_cycle`) -/

section ScalarFourCycleObstruction

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- In characteristic `3`, cubing is the identity modulo `3`: `x^3 ≡ x (mod 3)`. -/
theorem cube_rem_three (x : PTm n) : Γ ⊢[PRAAx] rem (pw x three) three ≐ rem x three := by
  have h3p : Γ ⊢[PRAAx] (three : PTm n) ≐ succ (pred three) := congrSucc (pred_succ two).eqSymm
  let r := rem x three
  have hrlt : Γ ⊢[PRAAx] lt r three := (div_mod_at h3p).andE₂
  have hpw3 (u : PTm n) : Γ ⊢[PRAAx] pw u three ≐ u * u * u :=
    (pw_succ u two).eqTrans
      (congrMul ((pw_succ u one).eqTrans
        (congrMul ((pw_succ u zero).eqTrans
          ((congrMul (pw_zero u) (.eqRefl u)).eqTrans (one_mul u))) (.eqRefl u))) (.eqRefl u))
  have hx := (Division.div_mod_of_lt h3p hrlt).andE₂.eqSymm
  have hred : Γ ⊢[PRAAx] rem (pw x three) three ≐ rem (r * r * r) three :=
    (congrAp2 remF (hpw3 x) (.eqRefl three)).eqTrans
      (rem_mul_congr_both h3p (rem_mul_congr_both h3p hx hx) hx)
  refine hred.eqTrans ?_
  have hle2 : Γ ⊢[PRAAx] le r two := Common.le_of_lt_succ hrlt
  refine .orE (le_two_cases r hle2) ?_ ?_
  · have h0 : ((r ≐ zero) :: Γ) ⊢[PRAAx] r * r * r ≐ zero :=
      (congrMul (congrMul Prf.hyp0 Prf.hyp0) Prf.hyp0).eqTrans
        ((congrMul (zero_mul _) (.eqRefl _)).eqTrans (zero_mul _))
    exact (congrAp2 remF h0 (.eqRefl three)).eqTrans ((rem_zero three).eqTrans Prf.hyp0.eqSymm)
  · refine .orE Prf.hyp0 ?_ ?_
    · have h1m : ((r ≐ one) :: (r ≐ one ⋎ r ≐ two) :: Γ) ⊢[PRAAx] r * r * r ≐ one :=
        (congrMul (congrMul Prf.hyp0 Prf.hyp0) Prf.hyp0).eqTrans
          ((congrMul (one_mul _) (.eqRefl _)).eqTrans (one_mul _))
      exact (congrAp2 remF h1m (.eqRefl three)).eqTrans
        ((Division.div_mod_of_lt h3p.wk.wk (num_lt_of_lt 1 3 (by omega))).andE₂.eqTrans Prf.hyp0.eqSymm)
    · have h8 : ((r ≐ two) :: (r ≐ one ⋎ r ≐ two) :: Γ) ⊢[PRAAx] r * r * r ≐ three * two + two := by
        refine (congrMul (congrMul Prf.hyp0 Prf.hyp0) Prf.hyp0).eqTrans ?_
        apply deriveNat; ipra_simps; norm_num
      exact (div_mod_unique_at h3p.wk.wk h8 (num_lt_of_lt 2 3 (by omega))).andE₂.eqTrans Prf.hyp0.eqSymm

/-- Four-site directed partner indicator `[5 ∣ (3u + v)]` matching `Frontier.partners`. -/
def fourCyclePartner (u v : PTm n) : PTm n :=
  select (eqb (rem (three * u + v) (num 5)) zero) zero one

ipra_subst fourCyclePartner [subst_select, subst_eqb]

theorem four_cycle_partner_1_2 : Γ ⊢[PRAAx] (fourCyclePartner one two : PTm n) ≐ one := by
  unfold fourCyclePartner
  have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
  have h5 : Γ ⊢[PRAAx] three * (one : PTm n) + two ≐ num 5 * one + zero := by
    apply deriveNat; ipra_simps; norm_num
  exact select_one _ _ _ (eqb_of_eq (div_mod_unique_at h5p h5 (num_lt_of_lt 0 5 (by omega))).andE₂)

theorem four_cycle_partner_2_1 : Γ ⊢[PRAAx] (fourCyclePartner two one : PTm n) ≐ zero := by
  unfold fourCyclePartner
  have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
  have h5 : Γ ⊢[PRAAx] three * (two : PTm n) + one ≐ num 5 * one + two := by
    apply deriveNat; ipra_simps; norm_num
  have hrem := (div_mod_unique_at h5p h5 (num_lt_of_lt 2 5 (by omega))).andE₂
  exact select_zero _ _ _ (eqb_of_ne (.impI (succ_ne_zero (hrem.wk.eqSymm.eqTrans Prf.hyp0))))

/-- Body of `scalarFourCell`: `a_i * (l_{i,u}^3 * l_{i,v})`. -/
def scalarFourCellBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let l := sndT (fstT (var 1))
  let u := fstT (sndT (var 1))
  let v := sndT (sndT (var 1))
  entry a (var 0) * (pw (entry (entry l (var 0)) u) three * entry (entry l (var 0)) v)

theorem scalar_four_cell_body_at (a l u v i : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarFourCellBody i (pairT (pairT a l) (pairT u v)) ≐
      entry a i * (pw (entry (entry l i) u) three * entry (entry l i) v) := by
  ipra_eval [scalarFourCellBody, subst_entry, pw]

/-- Weighted Frobenius-1 diagonal sum modulo `3` corresponding to `Frontier.cell`. -/
def scalarFourCell (a l N u v : PTm n) : PTm n :=
  rem (ap2 (sumF scalarFourCellBody) N (pairT (pairT a l) (pairT u v))) three

ipra_subst scalarFourCell [rem, subst_ap2, subst_pairT]

/-- Symmetry of every scalar weighted Frobenius-1 diagonal sum modulo `3` (`Frontier.diagonal_symmetric`). -/
theorem scalar_four_cell_symm (a l N u v : PTm n) :
    Γ ⊢[PRAAx] scalarFourCell a l N u v ≐ scalarFourCell a l N v u := by
  ipra_induct N using [subst_scalarFourCell]
  · refine (congrAp2 remF (sum_zero scalarFourCellBody _) (.eqRefl three)).eqTrans ?_
    exact (congrAp2 remF (sum_zero scalarFourCellBody _) (.eqRefl three)).eqSymm
  · ipra_step [ih] using [subst_scalarFourCell]
    ipra_scope k sh Δ shifting [a, l, u, v]
    have h3s : Δ ⊢[PRAAx] (three : PTm _) ≐ succ (pred three) := congrSucc (pred_succ two).eqSymm
    let hstep (x y : PTm _) :
        Δ ⊢[PRAAx] ap2 (sumF scalarFourCellBody) (succ k) (pairT (pairT a' l') (pairT x y)) ≐
          ap2 (sumF scalarFourCellBody) k (pairT (pairT a' l') (pairT x y)) +
            entry a' k * (pw (entry (entry l' k) x) three * entry (entry l' k) y) :=
      (sum_succ scalarFourCellBody k _).eqTrans (congrAdd (.eqRefl _) (scalar_four_cell_body_at a' l' x y k))
    have hs1 := (congrAp2 remF (hstep u' v') (.eqRefl three)).eqTrans (rem_add_congr h3s ih (.eqRefl _))
    have hterm :
        Δ ⊢[PRAAx] rem (entry a' k * (pw (entry (entry l' k) u') three * entry (entry l' k) v')) three ≐
          rem (entry a' k * (pw (entry (entry l' k) v') three * entry (entry l' k) u')) three := by
      have hl : Δ ⊢[PRAAx]
          rem (entry a' k * (pw (entry (entry l' k) u') three * entry (entry l' k) v')) three ≐
          rem (entry a' k * (entry (entry l' k) u' * entry (entry l' k) v')) three :=
        rem_mul_congr_both h3s (.eqRefl _) (rem_mul_congr_both h3s (cube_rem_three _) (.eqRefl _))
      have hr : Δ ⊢[PRAAx]
          rem (entry a' k * (pw (entry (entry l' k) v') three * entry (entry l' k) u')) three ≐
          rem (entry a' k * (entry (entry l' k) v' * entry (entry l' k) u')) three :=
        rem_mul_congr_both h3s (.eqRefl _) (rem_mul_congr_both h3s (cube_rem_three _) (.eqRefl _))
      exact hl.eqTrans
        ((congrAp2 remF (congrMul (.eqRefl _) (mul_comm _ _)) (.eqRefl three)).eqTrans hr.eqSymm)
    exact (hs1.eqTrans (rem_add_congr h3s (.eqRefl _) hterm)).eqTrans
      (congrAp2 remF (hstep v' u') (.eqRefl three)).eqSymm

/-- Impossibility of realizing the asymmetric four-site partner matrix by any scalar sum mod `3`
(`Frontier.no_four_cycle`). -/
theorem scalar_no_four_cycle (a l N : PTm n) :
    Γ ⊢[PRAAx] neg (scalarFourCell a l N one two ≐ fourCyclePartner one two ⋏
      scalarFourCell a l N two one ≐ fourCyclePartner two one) := by
  refine .impI ?_
  have h1 : ((scalarFourCell a l N one two ≐ fourCyclePartner one two ⋏ scalarFourCell a l N two one ≐ fourCyclePartner two one) :: Γ) ⊢[PRAAx] scalarFourCell a l N one two ≐ one := Prf.hyp0.andE₁.eqTrans four_cycle_partner_1_2
  have h2 : ((scalarFourCell a l N one two ≐ fourCyclePartner one two ⋏ scalarFourCell a l N two one ≐ fourCyclePartner two one) :: Γ) ⊢[PRAAx] scalarFourCell a l N two one ≐ zero := Prf.hyp0.andE₂.eqTrans four_cycle_partner_2_1
  exact succ_ne_zero (h1.eqSymm.eqTrans ((scalar_four_cell_symm a l N one two).eqTrans h2))

end ScalarFourCycleObstruction

/-! ## Section 2: All-35-Word Base-5 Classification and Exact Rational Residues -/

section FourSiteWordClassification

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `i`-th base-5 digit of word index `j`: `d5 i j = ⌊j / 5^i⌋ mod 5`. -/
def d5 (i j : PTm n) : PTm n := dg (num 5) i j

ipra_subst d5 [pw, rem, quo]

private theorem d5_congr (i : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] d5 i a ≐ d5 i b :=
  congrAp2 remF (congrAp2 quoF h (.eqRefl _)) (.eqRefl _)

/-- Predicate picking out the 4 routed degree-4 words `{8, 76, 140, 400}`. -/
def fourSiteRouted (j : PTm n) : Fm PTm n :=
  (j ≐ num 8) ⋎ ((j ≐ num 76) ⋎ ((j ≐ c140) ⋎ (j ≐ c400)))

/-- Predicate picking out the 3 balanced nonrouted degree-4 words `{60, 156, 252}`. -/
def fourSiteBalanced (j : PTm n) : Fm PTm n :=
  (j ≐ num 60) ⋎ ((j ≐ c156) ⋎ (j ≐ c252))

/-- Cyclotomic phase sum `S(c) = c_0 + 2 c_1 + 3 c_2 + 4 c_3` for the four sites. -/
def fourSiteWeightSum (j : PTm n) : PTm n :=
  one * d5 zero j + two * d5 one j + three * d5 two j + four * d5 three j

ipra_subst fourSiteWeightSum [subst_d5]

/-- Multinomial count `24 / (c_0! c_1! c_2! c_3!)` at degree `4`. -/
def fourSiteMultinomial (j : PTm n) : PTm n :=
  quo (num 24) (fact (d5 zero j) * fact (d5 one j) * fact (d5 two j) * fact (d5 three j))

ipra_subst fourSiteMultinomial [quo, fact, subst_ap2, subst_d5]

/-- Directed 4-cycle edge indicator (`1` on `{8, 76, 140, 400}`, `0` elsewhere). -/
def fourSiteEdge (j : PTm n) : PTm n :=
  select (eqb j (num 8))
    (select (eqb j (num 76))
      (select (eqb j c140)
        (select (eqb j c400) zero one)
        one)
      one)
    one

ipra_subst fourSiteEdge [subst_select, subst_eqb, subst_c140, subst_c400]

/-- Exact rational prefactor `W(j)` (`2/7` on `{60, 252}`, `4/7` on `{156}`, `0` elsewhere). -/
def fourSitePrefactor (j : PTm n) : PTm n :=
  select (eqb j (num 60))
    (select (eqb j c252)
      (select (eqb j c156) (natCode zero) (unitWeight (natCode four) (num 7)))
      (unitWeight (natCode two) (num 7)))
    (unitWeight (natCode two) (num 7))

ipra_subst fourSitePrefactor [subst_select, subst_eqb, subst_natCode, subst_unitWeight, subst_c156, subst_c252]

/-- Exact `X^4` source coefficient `F_4(j) = (M(j)/25) · [5 ∣ S(j)]`. -/
def fourSiteF4 (j : PTm n) : PTm n :=
  unitWeight (natCode (select (eqb (rem (fourSiteWeightSum j) (num 5)) zero) zero
    (fourSiteMultinomial j))) (num 25)

ipra_subst fourSiteF4 [subst_unitWeight, subst_natCode, subst_select, subst_eqb, rem,
  subst_fourSiteWeightSum, subst_fourSiteMultinomial]

/-- Exact rational perturbation error `error(j) = -(F_4(j) - edge(j)) / 12`. -/
def fourSiteError (j : PTm n) : PTm n :=
  select (fourSiteEdge j)
    (select (eqb j (num 60))
      (select (eqb j c252)
        (select (eqb j c156) (natCode zero) (negative (unitWeight (natCode two) (num 25))))
        (negative (unitWeight (natCode one) (num 50))))
      (negative (unitWeight (natCode one) (num 50))))
    (unitWeight (natCode (num 7)) (num 100))

ipra_subst fourSiteError [subst_select, subst_fourSiteEdge, subst_eqb, subst_natCode,
  subst_negative, subst_unitWeight, subst_c156, subst_c252]

/-- Exact cleared degree-4 target `G(j) = W(j) - F_4(j) / 12` (`-1/75`, `93/350`, `86/175`, or `0`). -/
def fourSiteTarget (j : PTm n) : PTm n :=
  select (fourSiteEdge j)
    (select (eqb j (num 60))
      (select (eqb j c252)
        (select (eqb j c156) (natCode zero) (unitWeight (natCode (num 86)) (num 35 * num 5)))
        (unitWeight (natCode (num 93)) (num 35 * num 10)))
      (unitWeight (natCode (num 93)) (num 35 * num 10)))
    (negative (unitWeight (natCode one) (num 75)))

ipra_subst fourSiteTarget [subst_select, subst_fourSiteEdge, subst_eqb, subst_natCode,
  subst_negative, subst_unitWeight, subst_c156, subst_c252]

private theorem weight_sum_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fourSiteWeightSum a ≐ fourSiteWeightSum b := by
  ipra_congr (fourSiteWeightSum (var 0) : PTm 1) with [h] using [subst_fourSiteWeightSum]

private theorem multinomial_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fourSiteMultinomial a ≐ fourSiteMultinomial b := by
  ipra_congr (fourSiteMultinomial (var 0) : PTm 1) with [h] using [subst_fourSiteMultinomial]

private theorem edge_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fourSiteEdge a ≐ fourSiteEdge b := by
  ipra_congr (fourSiteEdge (var 0) : PTm 1) with [h] using [subst_fourSiteEdge]

private theorem prefactor_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fourSitePrefactor a ≐ fourSitePrefactor b := by
  ipra_congr (fourSitePrefactor (var 0) : PTm 1) with [h] using [subst_fourSitePrefactor]

private theorem f4_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fourSiteF4 a ≐ fourSiteF4 b := by
  ipra_congr (fourSiteF4 (var 0) : PTm 1) with [h] using [subst_fourSiteF4]

private theorem error_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fourSiteError a ≐ fourSiteError b := by
  ipra_congr (fourSiteError (var 0) : PTm 1) with [h] using [subst_fourSiteError]

private theorem target_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fourSiteTarget a ≐ fourSiteTarget b := by
  ipra_congr (fourSiteTarget (var 0) : PTm 1) with [h] using [subst_fourSiteTarget]

private theorem pow5_zero : Γ ⊢[PRAAx] pw (num 5 : PTm n) zero ≐ one := pw_zero _
private theorem pow5_one : Γ ⊢[PRAAx] pw (num 5 : PTm n) one ≐ num 5 := pw_one _
private theorem pow5_two : Γ ⊢[PRAAx] pw (num 5 : PTm n) two ≐ num 25 := pw_numeral 5 2
private theorem pow5_three : Γ ⊢[PRAAx] pw (num 5 : PTm n) three ≐ num 5 * num 25 :=
  (pw_succ _ two).eqTrans ((congrMul pow5_two (.eqRefl _)).eqTrans (mul_comm _ _))
private theorem pow5_four : Γ ⊢[PRAAx] pw (num 5 : PTm n) four ≐ num 5 * (num 5 * num 25) :=
  (pw_succ _ three).eqTrans ((congrMul pow5_three (.eqRefl _)).eqTrans (mul_comm _ _))
private theorem num5_pos : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ four := by
  apply deriveNat; ipra_simps; norm_num

private theorem weight_sum_congr_digits {j a0 a1 a2 a3 : PTm n}
    (h0 : Γ ⊢[PRAAx] d5 zero j ≐ a0) (h1 : Γ ⊢[PRAAx] d5 one j ≐ a1)
    (h2 : Γ ⊢[PRAAx] d5 two j ≐ a2) (h3 : Γ ⊢[PRAAx] d5 three j ≐ a3) :
    Γ ⊢[PRAAx] fourSiteWeightSum j ≐ one * a0 + two * a1 + three * a2 + four * a3 := by
  unfold fourSiteWeightSum
  exact congrAdd (congrAdd (congrAdd (congrMul (.eqRefl one) h0) (congrMul (.eqRefl two) h1))
    (congrMul (.eqRefl three) h2)) (congrMul (.eqRefl four) h3)

private theorem base5_digits_eval (a0 a1 a2 a3 : PTm n)
    (h0 : Γ ⊢[PRAAx] lt a0 (num 5)) (h1 : Γ ⊢[PRAAx] lt a1 (num 5))
    (h2 : Γ ⊢[PRAAx] lt a2 (num 5)) (h3 : Γ ⊢[PRAAx] lt a3 (num 5)) :
    let j := a0 + num 5 * a1 + num 25 * a2 + (num 5 * num 25) * a3
    Γ ⊢[PRAAx]
      d5 zero j ≐ a0 ⋏ d5 one j ≐ a1 ⋏ d5 two j ≐ a2 ⋏ d5 three j ≐ a3 ⋏
      lt j (pw (num 5) four) := by
  intro j
  let u2 := a0 + num 5 * a1
  let u3 := u2 + num 25 * a2
  have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
  have hu2_lt : Γ ⊢[PRAAx] lt u2 (pw (num 5) two) := by
    have h1' : Γ ⊢[PRAAx] le a1 four := Common.le_of_lt_succ (lt_congr (.eqRefl _) num5_pos h1)
    have h1m : Γ ⊢[PRAAx] num 5 * a1 + a0 ≐ a0 + num 5 * a1 := add_comm _ _
    have hs : Γ ⊢[PRAAx] lt (a0 + num 5 * a1) (num 5 * four + num 5) :=
      lt_congr h1m (.eqRefl _) (add_lt_add_of_le_of_lt (mul_le_mul_left (num 5) h1') h0)
    have h25' : Γ ⊢[PRAAx] num 5 * four + num 5 ≐ pw (num 5 : PTm n) two :=
      (by apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] num 5 * (four : PTm n) + num 5 ≐ num 25).eqTrans pow5_two.eqSymm
    exact lt_congr (.eqRefl _) h25' hs
  have hu3_lt : Γ ⊢[PRAAx] lt u3 (pw (num 5) three) := by
    have h2' : Γ ⊢[PRAAx] le a2 four := Common.le_of_lt_succ (lt_congr (.eqRefl _) num5_pos h2)
    have hs : Γ ⊢[PRAAx] lt (a2 * num 25 + u2) (four * num 25 + pw (num 5) two) :=
      add_lt_add_of_le_of_lt (mul_le_mul_right (num 25) h2') hu2_lt
    have hl : Γ ⊢[PRAAx] a2 * num 25 + u2 ≐ u3 := (add_comm _ _).eqTrans (congrAdd (.eqRefl _) (mul_comm _ _))
    have hr : Γ ⊢[PRAAx] (four : PTm n) * num 25 + pw (num 5) two ≐ pw (num 5) three :=
      ((congrAdd (.eqRefl _) pow5_two).eqTrans
        (by apply deriveNat; ipra_simps; norm_num :
          Γ ⊢[PRAAx] (four : PTm n) * num 25 + num 25 ≐ num 5 * num 25)).eqTrans pow5_three.eqSymm
    exact lt_congr hl hr hs
  have hj_lt : Γ ⊢[PRAAx] lt j (pw (num 5) four) := by
    have h3' : Γ ⊢[PRAAx] le a3 four := Common.le_of_lt_succ (lt_congr (.eqRefl _) num5_pos h3)
    have hs : Γ ⊢[PRAAx] lt (a3 * (num 5 * num 25) + u3) (four * (num 5 * num 25) + pw (num 5) three) :=
      add_lt_add_of_le_of_lt (mul_le_mul_right _ h3') hu3_lt
    have hl : Γ ⊢[PRAAx] a3 * (num 5 * num 25) + u3 ≐ j :=
      (add_comm _ _).eqTrans (congrAdd (.eqRefl _) (mul_comm _ _))
    have hr : Γ ⊢[PRAAx] (four : PTm n) * (num 5 * num 25) + pw (num 5) three ≐ pw (num 5) four :=
      ((congrAdd (.eqRefl _) pow5_three).eqTrans
        (by ipra_ring : Γ ⊢[PRAAx] (four : PTm n) * (num 5 * num 25) + num 5 * num 25 ≐
          num 5 * (num 5 * num 25))).eqTrans pow5_four.eqSymm
    exact lt_congr hl hr hs
  have hj_form : Γ ⊢[PRAAx] a3 * pw (num 5) three + u3 ≐ j :=
    (congrAdd (congrMul (.eqRefl _) pow5_three) (.eqRefl _)).eqTrans
      ((add_comm _ _).eqTrans (congrAdd (.eqRefl _) (mul_comm _ _)))
  have hu3_form : Γ ⊢[PRAAx] a2 * pw (num 5) two + u2 ≐ u3 :=
    (congrAdd (congrMul (.eqRefl _) pow5_two) (.eqRefl _)).eqTrans
      ((add_comm _ _).eqTrans (congrAdd (.eqRefl _) (mul_comm _ _)))
  have hu2_form : Γ ⊢[PRAAx] a1 * pw (num 5) one + a0 ≐ u2 :=
    (congrAdd (congrMul (.eqRefl _) pow5_one) (.eqRefl _)).eqTrans
      ((add_comm _ _).eqTrans (congrAdd (.eqRefl _) (mul_comm _ _)))
  have hd3 : Γ ⊢[PRAAx] d5 three j ≐ a3 :=
    (congrAp2 remF (congrAp2 quoF hj_form.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      (dg_top h5p h3 hu3_lt)
  have hd2 : Γ ⊢[PRAAx] d5 two j ≐ a2 := by
    have hlow3 := (congrAp2 remF (congrAp2 quoF hj_form.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      (dg_low h5p (num_lt_of_lt 2 3 (by omega)) (a := a3) (u := u3))
    exact hlow3.eqTrans ((congrAp2 remF (congrAp2 quoF hu3_form.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      (dg_top h5p h2 hu2_lt))
  have hd1 : Γ ⊢[PRAAx] d5 one j ≐ a1 := by
    have hlow3 := (congrAp2 remF (congrAp2 quoF hj_form.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      (dg_low h5p (num_lt_of_lt 1 3 (by omega)) (a := a3) (u := u3))
    have hlow2 := (congrAp2 remF (congrAp2 quoF hu3_form.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      (dg_low h5p (num_lt_of_lt 1 2 (by omega)) (a := a2) (u := u2))
    have ha0_51 : Γ ⊢[PRAAx] lt a0 (pw (num 5) one) := lt_congr (.eqRefl _) pow5_one.eqSymm h0
    exact hlow3.eqTrans (hlow2.eqTrans
      ((congrAp2 remF (congrAp2 quoF hu2_form.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
        (dg_top h5p h1 ha0_51)))
  have hd0 : Γ ⊢[PRAAx] d5 zero j ≐ a0 := by
    have hlow3 := (congrAp2 remF (congrAp2 quoF hj_form.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      (dg_low h5p (num_lt_of_lt 0 3 (by omega)) (a := a3) (u := u3))
    have hlow2 := (congrAp2 remF (congrAp2 quoF hu3_form.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      (dg_low h5p (num_lt_of_lt 0 2 (by omega)) (a := a2) (u := u2))
    have hlow1 := (congrAp2 remF (congrAp2 quoF hu2_form.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      (dg_low h5p (num_lt_of_lt 0 1 (by omega)) (a := a1) (u := a0))
    have h0top : Γ ⊢[PRAAx] dg (num 5) zero a0 ≐ a0 := by
      unfold dg
      exact (congrAp2 remF ((congrAp2 quoF (.eqRefl a0) pow5_zero).eqTrans (quo_one_eq a0))
        (.eqRefl (num 5))).eqTrans (Division.div_mod_of_lt h5p h0).andE₂
    exact hlow3.eqTrans (hlow2.eqTrans (hlow1.eqTrans h0top))
  exact .andI hd0 (.andI hd1 (.andI hd2 (.andI hd3 hj_lt)))

/-- Every `j < 5^4` reconstructs from its four base-5 digits `d5 0..3 j`. -/
theorem four_site_base5_reconstruct (j : PTm n) (hj : Γ ⊢[PRAAx] lt j (pw (num 5) four)) :
    Γ ⊢[PRAAx] d5 zero j + num 5 * d5 one j + num 25 * d5 two j + (num 5 * num 25) * d5 three j ≐ j := by
  have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
  let q1 := quo j (num 5)
  let r0 := rem j (num 5)
  have hj1 := (div_mod_at (x := j) h5p).andE₁
  have hr0 := (div_mod_at (x := j) h5p).andE₂
  have hq1_lt : Γ ⊢[PRAAx] lt q1 (pw (num 5) three) :=
    Division.quo_lt_of_lt_mul h5p
      (lt_congr (.eqRefl j) (pow5_four.eqTrans (congrMul (.eqRefl _) pow5_three.eqSymm)) hj)
  let q2 := quo q1 (num 5)
  let r1 := rem q1 (num 5)
  have hq1_eq := (div_mod_at (x := q1) h5p).andE₁
  have hr1 := (div_mod_at (x := q1) h5p).andE₂
  have hq2_lt : Γ ⊢[PRAAx] lt q2 (num 25) :=
    Division.quo_lt_of_lt_mul h5p (lt_congr (.eqRefl q1) pow5_three hq1_lt)
  let q3 := quo q2 (num 5)
  let r2 := rem q2 (num 5)
  have hq2_eq := (div_mod_at (x := q2) h5p).andE₁
  have hr2 := (div_mod_at (x := q2) h5p).andE₂
  have hq3_lt : Γ ⊢[PRAAx] lt q3 (num 5) :=
    Division.quo_lt_of_lt_mul h5p
      (lt_congr (.eqRefl _) (by apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] (num 25 : PTm n) ≐ num 5 * num 5) hq2_lt)
  have hj_eq : Γ ⊢[PRAAx] r0 + num 5 * r1 + num 25 * r2 + (num 5 * num 25) * q3 ≐ j := by
    refine withEq hj1 fun e1 => withEq hq1_eq fun e2 => withEq hq2_eq fun e3 => ?_
    apply deriveNat; ipra_simps
    linear_combination -e1 - 5 * e2 - 25 * e3
  have hdigs := base5_digits_eval r0 r1 r2 q3 hr0 hr1 hr2 hq3_lt
  have d0 := hdigs.andE₁
  have d1 := hdigs.andE₂.andE₁
  have d2 := hdigs.andE₂.andE₂.andE₁
  have d3 := hdigs.andE₂.andE₂.andE₂.andE₁
  have d0 := (d5_congr zero hj_eq.eqSymm).eqTrans d0
  have d1 := (d5_congr one hj_eq.eqSymm).eqTrans d1
  have d2 := (d5_congr two hj_eq.eqSymm).eqTrans d2
  have d3 := (d5_congr three hj_eq.eqSymm).eqTrans d3
  exact (congrAdd (congrAdd (congrAdd d0 (congrMul (.eqRefl _) d1)) (congrMul (.eqRefl _) d2))
    (congrMul (.eqRefl _) d3)).eqTrans hj_eq

/-- Characterization of degree-4 words `word four four j four` by their base-5 digits. -/
theorem four_site_word_iff_digits (j : PTm n) :
    Γ ⊢[PRAAx]
      (word four four j four ⟶
        lt j (pw (num 5) four) ⋏ d5 zero j + d5 one j + d5 two j + d5 three j ≐ four) ⋏
      (lt j (pw (num 5) four) ⋏ d5 zero j + d5 one j + d5 two j + d5 three j ≐ four ⟶
        word four four j four) := by
  let A := decode (succ four) j four
  have h5s : Γ ⊢[PRAAx] succ (four : PTm n) ≐ num 5 := num5_pos.eqSymm
  have hd (i : PTm n) (hi : Γ ⊢[PRAAx] lt i four) : Γ ⊢[PRAAx] entry A i ≐ d5 i j :=
    (decode_at (succ four) j four i hi).eqTrans (by
      unfold dg d5
      exact congrAp2 remF (congrAp2 quoF (.eqRefl j) (congrAp2 powF (.eqRefl i) h5s)) h5s)
  have hdeg : Γ ⊢[PRAAx] totalDegree A four ≐ d5 zero j + d5 one j + d5 two j + d5 three j := by
    unfold totalDegree
    have d0_body : Syn.subst ![zero, A] degreeBody = entry A zero := degree_body_at A zero
    have d1_body : Syn.subst ![one, A] degreeBody = entry A one := degree_body_at A one
    have d2_body : Syn.subst ![two, A] degreeBody = entry A two := degree_body_at A two
    have d3_body : Syn.subst ![three, A] degreeBody = entry A three := degree_body_at A three
    have s0 : Γ ⊢[PRAAx] ap2 (sumF degreeBody) one A ≐ entry A zero := by
      have h : Γ ⊢[PRAAx] ap2 (sumF degreeBody) one A ≐ Syn.subst ![zero, A] degreeBody :=
        ((sum_succ degreeBody zero A).eqTrans (congrAdd (sum_zero degreeBody A) (.eqRefl _))).eqTrans
          (zero_add _)
      rwa [d0_body] at h
    have s4 := (sum_succ degreeBody three A).eqTrans (congrAdd ((sum_succ degreeBody two A).eqTrans
      (congrAdd ((sum_succ degreeBody one A).eqTrans (congrAdd s0 (.eqRefl _)))
        (.eqRefl _))) (.eqRefl _))
    rw [d1_body, d2_body, d3_body] at s4
    exact s4.eqTrans (congrAdd (congrAdd (congrAdd (hd zero (num_lt_of_lt 0 4 (by omega)))
      (hd one (num_lt_of_lt 1 4 (by omega)))) (hd two (num_lt_of_lt 2 4 (by omega))))
      (hd three (num_lt_of_lt 3 4 (by omega))))
  have hexp : Γ ⊢[PRAAx] substitutedExponent A (succ four) four ≐
      d5 zero j + num 5 * d5 one j + num 25 * d5 two j + (num 5 * num 25) * d5 three j := by
    unfold substitutedExponent
    have s0 : Γ ⊢[PRAAx] ap2 (sumF exponentBody) one (pairT (succ four) A) ≐
        entry A zero * pw (succ four) zero :=
      ((sum_succ exponentBody zero (pairT (succ four) A)).eqTrans
        (congrAdd (sum_zero exponentBody _) (exponent_body_at A (succ four) zero))).eqTrans
        (zero_add _)
    have s4 := (sum_succ exponentBody three (pairT (succ four) A)).eqTrans
      (congrAdd ((sum_succ exponentBody two (pairT (succ four) A)).eqTrans
        (congrAdd ((sum_succ exponentBody one (pairT (succ four) A)).eqTrans
          (congrAdd s0 (exponent_body_at A (succ four) one)))
          (exponent_body_at A (succ four) two)))
        (exponent_body_at A (succ four) three))
    have ht0 : Γ ⊢[PRAAx] entry A zero * pw (succ four) zero ≐ d5 zero j :=
      (congrMul (hd zero (num_lt_of_lt 0 4 (by omega))) (pw_zero _)).eqTrans (Common.mul_one_right _)
    have ht1 : Γ ⊢[PRAAx] entry A one * pw (succ four) one ≐ num 5 * d5 one j :=
      (congrMul (hd one (num_lt_of_lt 1 4 (by omega))) ((pw_one _).eqTrans h5s)).eqTrans (mul_comm _ _)
    have ht2 : Γ ⊢[PRAAx] entry A two * pw (succ four) two ≐ num 25 * d5 two j :=
      (congrMul (hd two (num_lt_of_lt 2 4 (by omega)))
        ((congrAp2 powF (.eqRefl two) h5s).eqTrans pow5_two)).eqTrans (mul_comm _ _)
    have ht3 : Γ ⊢[PRAAx] entry A three * pw (succ four) three ≐ (num 5 * num 25) * d5 three j :=
      (congrMul (hd three (num_lt_of_lt 3 4 (by omega)))
        ((congrAp2 powF (.eqRefl three) h5s).eqTrans pow5_three)).eqTrans (mul_comm _ _)
    exact s4.eqTrans (congrAdd (congrAdd (congrAdd ht0 ht1) ht2) ht3)
  refine .andI (.impI ?_) (.impI ?_)
  · have hb : (word four four j four :: Γ) ⊢[PRAAx] lt j (pw (num 5) four) :=
      lt_congr (.eqRefl j) (congrAp2 powF (.eqRefl four) h5s.wk)
        (word_bound four four j four Prf.hyp0 (le_refl four))
    exact .andI hb (hdeg.wk.eqSymm.eqTrans Prf.hyp0.andE₂)
  · exact .andI (hexp.wk.eqTrans (four_site_base5_reconstruct j Prf.hyp0.andE₁))
      (hdeg.wk.eqTrans Prf.hyp0.andE₂)

private theorem concrete_word_of_digits (j a0 a1 a2 a3 : PTm n)
    (h0 : Γ ⊢[PRAAx] lt a0 (num 5)) (h1 : Γ ⊢[PRAAx] lt a1 (num 5))
    (h2 : Γ ⊢[PRAAx] lt a2 (num 5)) (h3 : Γ ⊢[PRAAx] lt a3 (num 5))
    (hj : Γ ⊢[PRAAx] a0 + num 5 * a1 + num 25 * a2 + (num 5 * num 25) * a3 ≐ j)
    (hs : Γ ⊢[PRAAx] a0 + a1 + a2 + a3 ≐ four) :
    Γ ⊢[PRAAx] word four four j four ⋏
      d5 zero j ≐ a0 ⋏ d5 one j ≐ a1 ⋏ d5 two j ≐ a2 ⋏ d5 three j ≐ a3 := by
  have hd := base5_digits_eval a0 a1 a2 a3 h0 h1 h2 h3
  have d0 := hd.andE₁
  have d1 := hd.andE₂.andE₁
  have d2 := hd.andE₂.andE₂.andE₁
  have d3 := hd.andE₂.andE₂.andE₂.andE₁
  have hjlt := hd.andE₂.andE₂.andE₂.andE₂
  have d0 := (d5_congr zero hj.eqSymm).eqTrans d0
  have d1 := (d5_congr one hj.eqSymm).eqTrans d1
  have d2 := (d5_congr two hj.eqSymm).eqTrans d2
  have d3 := (d5_congr three hj.eqSymm).eqTrans d3
  have hjlt' : Γ ⊢[PRAAx] lt j (pw (num 5) four) := lt_congr hj (.eqRefl _) hjlt
  have hsum : Γ ⊢[PRAAx] d5 zero j + d5 one j + d5 two j + d5 three j ≐ four :=
    (congrAdd (congrAdd (congrAdd d0 d1) d2) d3).eqTrans hs
  have hw := (four_site_word_iff_digits j).andE₂.impE (.andI hjlt' hsum)
  exact .andI hw (.andI d0 (.andI d1 (.andI d2 d3)))

/-- All four routed words `{8, 76, 140, 400}` are valid degree-4 words with exact packed
addresses `{2508, 2576, 2640, 2900}`. -/
theorem four_site_routed_words_valid :
    Γ ⊢[PRAAx]
      (word four four (num 8 : PTm n) four ⋏ wordIndex four four (num 8) four ≐ c2508) ⋏
      (word four four (num 76 : PTm n) four ⋏ wordIndex four four (num 76) four ≐ c2576) ⋏
      (word four four (c140 : PTm n) four ⋏ wordIndex four four c140 four ≐ c2640) ⋏
      (word four four (c400 : PTm n) four ⋏ wordIndex four four c400 four ≐ c2900) := by
  have hB : Γ ⊢[PRAAx] wordBlock four four ≐ num 25 * num 25 := by
    unfold wordBlock
    exact (congrAp2 powF (.eqRefl four) num5_pos.eqSymm).eqTrans
      (pow5_four.eqTrans (by apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] (num 5 : PTm n) * (num 5 * num 25) ≐ num 25 * num 25))
  have w8 := four_site_word_3100_address (n := n) (Γ := Γ)
  have w76 := concrete_word_of_digits (Γ := Γ) (num 76 : PTm n) one zero three zero
    (num_lt_of_lt 1 5 (by omega)) (num_lt_of_lt 0 5 (by omega))
    (num_lt_of_lt 3 5 (by omega)) (num_lt_of_lt 0 5 (by omega))
    (by apply deriveNat; ipra_simps; norm_num) (by apply deriveNat; ipra_simps; norm_num)
  have w140 := concrete_word_of_digits (Γ := Γ) (c140 : PTm n) zero three zero one
    (num_lt_of_lt 0 5 (by omega)) (num_lt_of_lt 3 5 (by omega))
    (num_lt_of_lt 0 5 (by omega)) (num_lt_of_lt 1 5 (by omega))
    (by unfold c140; apply deriveNat; ipra_simps; norm_num) (by apply deriveNat; ipra_simps; norm_num)
  have w400 := concrete_word_of_digits (Γ := Γ) (c400 : PTm n) zero zero one three
    (num_lt_of_lt 0 5 (by omega)) (num_lt_of_lt 0 5 (by omega))
    (num_lt_of_lt 1 5 (by omega)) (num_lt_of_lt 3 5 (by omega))
    (by unfold c400; apply deriveNat; ipra_simps; norm_num) (by apply deriveNat; ipra_simps; norm_num)
  have idx76 : Γ ⊢[PRAAx] wordIndex four four (num 76 : PTm n) four ≐ c2576 := by
    unfold wordIndex c2576
    exact (congrAdd (congrMul hB (.eqRefl four)) (.eqRefl _)).eqTrans (by apply deriveNat; ipra_simps; norm_num)
  have idx140 : Γ ⊢[PRAAx] wordIndex four four (c140 : PTm n) four ≐ c2640 := by
    unfold wordIndex c140 c2640
    exact (congrAdd (congrMul hB (.eqRefl four)) (.eqRefl _)).eqTrans (by apply deriveNat; ipra_simps; norm_num)
  have idx400 : Γ ⊢[PRAAx] wordIndex four four (c400 : PTm n) four ≐ c2900 := by
    unfold wordIndex c400 c2900
    exact (congrAdd (congrMul hB (.eqRefl four)) (.eqRefl _)).eqTrans (by apply deriveNat; ipra_simps; norm_num)
  exact .andI w8 (.andI (.andI w76.andE₁ idx76) (.andI (.andI w140.andE₁ idx140) (.andI w400.andE₁ idx400)))

/-- All three balanced nonrouted words `{60, 156, 252}` are valid degree-4 words with multinomial
coefficients `{6, 24, 6}` (all divisible by `3`) and `5 ∣ S`. -/
theorem four_site_balanced_words_valid :
    Γ ⊢[PRAAx]
      (word four four (num 60 : PTm n) four ⋏
        fourSiteMultinomial (num 60) ≐ num 6 ⋏ dvd (num 5) (fourSiteWeightSum (num 60))) ⋏
      (word four four (c156 : PTm n) four ⋏
        fourSiteMultinomial c156 ≐ num 24 ⋏ dvd (num 5) (fourSiteWeightSum c156)) ⋏
      (word four four (c252 : PTm n) four ⋏
        fourSiteMultinomial c252 ≐ num 6 ⋏ dvd (num 5) (fourSiteWeightSum c252)) := by
  have w60 := concrete_word_of_digits (Γ := Γ) (num 60 : PTm n) zero two two zero
    (num_lt_of_lt 0 5 (by omega)) (num_lt_of_lt 2 5 (by omega))
    (num_lt_of_lt 2 5 (by omega)) (num_lt_of_lt 0 5 (by omega))
    (by apply deriveNat; ipra_simps; norm_num) (by apply deriveNat; ipra_simps; norm_num)
  have w156 := concrete_word_of_digits (Γ := Γ) (c156 : PTm n) one one one one
    (num_lt_of_lt 1 5 (by omega)) (num_lt_of_lt 1 5 (by omega))
    (num_lt_of_lt 1 5 (by omega)) (num_lt_of_lt 1 5 (by omega))
    (by unfold c156; apply deriveNat; ipra_simps; norm_num) (by apply deriveNat; ipra_simps; norm_num)
  have w252 := concrete_word_of_digits (Γ := Γ) (c252 : PTm n) two zero zero two
    (num_lt_of_lt 2 5 (by omega)) (num_lt_of_lt 0 5 (by omega))
    (num_lt_of_lt 0 5 (by omega)) (num_lt_of_lt 2 5 (by omega))
    (by unfold c252; apply deriveNat; ipra_simps; norm_num) (by apply deriveNat; ipra_simps; norm_num)
  have hf0 : Γ ⊢[PRAAx] fact (zero : PTm n) ≐ one := fact_zero zero
  have hf1 : Γ ⊢[PRAAx] fact (one : PTm n) ≐ one :=
    (fact_succ zero zero).eqTrans ((congrMul hf0 (.eqRefl one)).eqTrans (one_mul one))
  have hf2 : Γ ⊢[PRAAx] fact (two : PTm n) ≐ two :=
    (fact_succ one zero).eqTrans ((congrMul hf1 (.eqRefl two)).eqTrans (one_mul two))
  have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
  have mul_of {u a0 a1 a2 a3 : PTm n}
      (hu : Γ ⊢[PRAAx] word four four u four ⋏ d5 zero u ≐ a0 ⋏ d5 one u ≐ a1 ⋏
        d5 two u ≐ a2 ⋏ d5 three u ≐ a3) :
      Γ ⊢[PRAAx] fact (d5 zero u) * fact (d5 one u) * fact (d5 two u) * fact (d5 three u) ≐
        fact a0 * fact a1 * fact a2 * fact a3 :=
    congrMul (congrMul (congrMul (congrAp2 factF hu.andE₂.andE₁ (.eqRefl zero))
      (congrAp2 factF hu.andE₂.andE₂.andE₁ (.eqRefl zero)))
      (congrAp2 factF hu.andE₂.andE₂.andE₂.andE₁ (.eqRefl zero)))
      (congrAp2 factF hu.andE₂.andE₂.andE₂.andE₂ (.eqRefl zero))
  have hm60 : Γ ⊢[PRAAx] fourSiteMultinomial (num 60 : PTm n) ≐ num 6 := by
    unfold fourSiteMultinomial
    have hden : Γ ⊢[PRAAx]
        fact (d5 zero (num 60 : PTm n)) * fact (d5 one (num 60)) *
          fact (d5 two (num 60)) * fact (d5 three (num 60)) ≐ four :=
      (mul_of w60).eqTrans ((congrMul (congrMul (congrMul hf0 hf2) hf2) hf0).eqTrans
        (by apply deriveNat; ipra_simps; norm_num))
    exact (congrAp2 quoF (.eqRefl (num 24)) hden).eqTrans
      (div_mod_unique_at (Common.succ_pos three)
        (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 24 : PTm n) ≐ four * num 6 + zero)
        (num_lt_of_lt 0 4 (by omega))).andE₁
  have hm156 : Γ ⊢[PRAAx] fourSiteMultinomial (c156 : PTm n) ≐ num 24 := by
    unfold fourSiteMultinomial
    have hden : Γ ⊢[PRAAx]
        fact (d5 zero (c156 : PTm n)) * fact (d5 one c156) *
          fact (d5 two c156) * fact (d5 three c156) ≐ one :=
      (mul_of w156).eqTrans ((congrMul (congrMul (congrMul hf1 hf1) hf1) hf1).eqTrans
        (by apply deriveNat; ipra_simps; norm_num))
    exact (congrAp2 quoF (.eqRefl (num 24)) hden).eqTrans (quo_one_eq (num 24))
  have hm252 : Γ ⊢[PRAAx] fourSiteMultinomial (c252 : PTm n) ≐ num 6 := by
    unfold fourSiteMultinomial
    have hden : Γ ⊢[PRAAx]
        fact (d5 zero (c252 : PTm n)) * fact (d5 one c252) *
          fact (d5 two c252) * fact (d5 three c252) ≐ four :=
      (mul_of w252).eqTrans ((congrMul (congrMul (congrMul hf2 hf0) hf0) hf2).eqTrans
        (by apply deriveNat; ipra_simps; norm_num))
    exact (congrAp2 quoF (.eqRefl (num 24)) hden).eqTrans
      (div_mod_unique_at (Common.succ_pos three)
        (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 24 : PTm n) ≐ four * num 6 + zero)
        (num_lt_of_lt 0 4 (by omega))).andE₁
  have sum_of {u a0 a1 a2 a3 q : PTm n}
      (hu : Γ ⊢[PRAAx] word four four u four ⋏ d5 zero u ≐ a0 ⋏ d5 one u ≐ a1 ⋏
        d5 two u ≐ a2 ⋏ d5 three u ≐ a3)
      (heq : Γ ⊢[PRAAx] one * a0 + two * a1 + three * a2 + four * a3 ≐ num 5 * q + zero) :
      Γ ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum u) :=
    dvd_congr ((weight_sum_congr_digits hu.andE₂.andE₁ hu.andE₂.andE₂.andE₁
      hu.andE₂.andE₂.andE₂.andE₁ hu.andE₂.andE₂.andE₂.andE₂).eqTrans heq).eqSymm
      (div_mod_unique_at h5p (.eqRefl _) (num_lt_of_lt 0 5 (by omega))).andE₂
  have hs60 := sum_of w60 (q := two) (by apply deriveNat; ipra_simps; norm_num)
  have hs156 := sum_of w156 (q := two) (by apply deriveNat; ipra_simps; norm_num)
  have hs252 := sum_of w252 (q := two) (by apply deriveNat; ipra_simps; norm_num)
  exact .andI (.andI w60.andE₁ (.andI hm60 hs60))
    (.andI (.andI w156.andE₁ (.andI hm156 hs156)) (.andI w252.andE₁ (.andI hm252 hs252)))

private theorem routed_eval_facts :
    Γ ⊢[PRAAx]
      (fourSiteMultinomial (num 8 : PTm n) ≐ four ⋏ dvd (num 5) (fourSiteWeightSum (num 8 : PTm n))) ⋏
      (fourSiteMultinomial (num 76 : PTm n) ≐ four ⋏ dvd (num 5) (fourSiteWeightSum (num 76 : PTm n))) ⋏
      (fourSiteMultinomial (c140 : PTm n) ≐ four ⋏ dvd (num 5) (fourSiteWeightSum c140)) ⋏
      (fourSiteMultinomial (c400 : PTm n) ≐ four ⋏ dvd (num 5) (fourSiteWeightSum c400)) := by
  have w8 := concrete_word_of_digits (Γ := Γ) (num 8 : PTm n) three one zero zero
    (num_lt_of_lt 3 5 (by omega)) (num_lt_of_lt 1 5 (by omega))
    (num_lt_of_lt 0 5 (by omega)) (num_lt_of_lt 0 5 (by omega))
    (by apply deriveNat; ipra_simps; norm_num) (by apply deriveNat; ipra_simps; norm_num)
  have w76 := concrete_word_of_digits (Γ := Γ) (num 76 : PTm n) one zero three zero
    (num_lt_of_lt 1 5 (by omega)) (num_lt_of_lt 0 5 (by omega))
    (num_lt_of_lt 3 5 (by omega)) (num_lt_of_lt 0 5 (by omega))
    (by apply deriveNat; ipra_simps; norm_num) (by apply deriveNat; ipra_simps; norm_num)
  have w140 := concrete_word_of_digits (Γ := Γ) (c140 : PTm n) zero three zero one
    (num_lt_of_lt 0 5 (by omega)) (num_lt_of_lt 3 5 (by omega))
    (num_lt_of_lt 0 5 (by omega)) (num_lt_of_lt 1 5 (by omega))
    (by unfold c140; apply deriveNat; ipra_simps; norm_num) (by apply deriveNat; ipra_simps; norm_num)
  have w400 := concrete_word_of_digits (Γ := Γ) (c400 : PTm n) zero zero one three
    (num_lt_of_lt 0 5 (by omega)) (num_lt_of_lt 0 5 (by omega))
    (num_lt_of_lt 1 5 (by omega)) (num_lt_of_lt 3 5 (by omega))
    (by unfold c400; apply deriveNat; ipra_simps; norm_num) (by apply deriveNat; ipra_simps; norm_num)
  have hf0 : Γ ⊢[PRAAx] fact (zero : PTm n) ≐ one := fact_zero zero
  have hf1 : Γ ⊢[PRAAx] fact (one : PTm n) ≐ one :=
    (fact_succ zero zero).eqTrans ((congrMul hf0 (.eqRefl one)).eqTrans (one_mul one))
  have hf2 : Γ ⊢[PRAAx] fact (two : PTm n) ≐ two :=
    (fact_succ one zero).eqTrans ((congrMul hf1 (.eqRefl two)).eqTrans (one_mul two))
  have hf3 : Γ ⊢[PRAAx] fact (three : PTm n) ≐ num 6 :=
    (fact_succ two zero).eqTrans ((congrMul hf2 (.eqRefl three)).eqTrans (by apply deriveNat; ipra_simps; norm_num))
  have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
  have m_of {u a0 a1 a2 a3 : PTm n}
      (hu : Γ ⊢[PRAAx] word four four u four ⋏ d5 zero u ≐ a0 ⋏ d5 one u ≐ a1 ⋏ d5 two u ≐ a2 ⋏ d5 three u ≐ a3)
      (hden : Γ ⊢[PRAAx] fact a0 * fact a1 * fact a2 * fact a3 ≐ num 6) :
      Γ ⊢[PRAAx] fourSiteMultinomial u ≐ four := by
    unfold fourSiteMultinomial
    have hd : Γ ⊢[PRAAx] fact (d5 zero u) * fact (d5 one u) * fact (d5 two u) * fact (d5 three u) ≐ num 6 :=
      (congrMul (congrMul (congrMul (congrAp2 factF hu.andE₂.andE₁ (.eqRefl zero))
        (congrAp2 factF hu.andE₂.andE₂.andE₁ (.eqRefl zero)))
        (congrAp2 factF hu.andE₂.andE₂.andE₂.andE₁ (.eqRefl zero)))
        (congrAp2 factF hu.andE₂.andE₂.andE₂.andE₂ (.eqRefl zero))).eqTrans hden
    exact (congrAp2 quoF (.eqRefl (num 24)) hd).eqTrans
      (div_mod_unique_at (Common.succ_pos (num 5))
        (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 24 : PTm n) ≐ num 6 * four + zero)
        (num_lt_of_lt 0 6 (by omega))).andE₁
  have s_of {u a0 a1 a2 a3 q : PTm n}
      (hu : Γ ⊢[PRAAx] word four four u four ⋏ d5 zero u ≐ a0 ⋏ d5 one u ≐ a1 ⋏ d5 two u ≐ a2 ⋏ d5 three u ≐ a3)
      (hsum : Γ ⊢[PRAAx] one * a0 + two * a1 + three * a2 + four * a3 ≐ num 5 * q + zero) :
      Γ ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum u) :=
    dvd_congr ((weight_sum_congr_digits hu.andE₂.andE₁ hu.andE₂.andE₂.andE₁
      hu.andE₂.andE₂.andE₂.andE₁ hu.andE₂.andE₂.andE₂.andE₂).eqTrans hsum).eqSymm
      (div_mod_unique_at h5p (.eqRefl _) (num_lt_of_lt 0 5 (by omega))).andE₂
  have d8 : Γ ⊢[PRAAx] fact (three : PTm n) * fact one * fact zero * fact zero ≐ num 6 :=
    (congrMul (congrMul (congrMul hf3 hf1) hf0) hf0).eqTrans (by apply deriveNat; ipra_simps; norm_num)
  have d76 : Γ ⊢[PRAAx] fact (one : PTm n) * fact zero * fact three * fact zero ≐ num 6 :=
    (congrMul (congrMul (congrMul hf1 hf0) hf3) hf0).eqTrans (by apply deriveNat; ipra_simps; norm_num)
  have d140 : Γ ⊢[PRAAx] fact (zero : PTm n) * fact three * fact zero * fact one ≐ num 6 :=
    (congrMul (congrMul (congrMul hf0 hf3) hf0) hf1).eqTrans (by apply deriveNat; ipra_simps; norm_num)
  have d400 : Γ ⊢[PRAAx] fact (zero : PTm n) * fact zero * fact one * fact three ≐ num 6 :=
    (congrMul (congrMul (congrMul hf0 hf0) hf1) hf3).eqTrans (by apply deriveNat; ipra_simps; norm_num)
  refine .andI (.andI (m_of w8 d8) (s_of w8 (q := one) (by apply deriveNat; ipra_simps; norm_num))) ?_
  refine .andI (.andI (m_of w76 d76) (s_of w76 (q := two) (by apply deriveNat; ipra_simps; norm_num))) ?_
  refine .andI (.andI (m_of w140 d140) (s_of w140 (q := two) (by apply deriveNat; ipra_simps; norm_num))) ?_
  exact .andI (m_of w400 d400) (s_of w400 (q := three) (by apply deriveNat; ipra_simps; norm_num))

private theorem ge3_of_sum4 {x a b c : PTm n}
    (hs : Γ ⊢[PRAAx] x + a + b + c ≐ four) (hx : Γ ⊢[PRAAx] le three x) :
    Γ ⊢[PRAAx]
      (x ≐ four ⋏ a ≐ zero ⋏ b ≐ zero ⋏ c ≐ zero) ⋎
      (x ≐ three ⋏ a ≐ one ⋏ b ≐ zero ⋏ c ≐ zero) ⋎
      (x ≐ three ⋏ a ≐ zero ⋏ b ≐ one ⋏ c ≐ zero) ⋎
      (x ≐ three ⋏ a ≐ zero ⋏ b ≐ zero ⋏ c ≐ one) := by
  have hx4 : Γ ⊢[PRAAx] le x four :=
    le_congr (.eqRefl x) hs
      (le_trans (le_add_right x a) (le_trans (le_add_right (x + a) b) (le_add_right (x + a + b) c)))
  refine .orE (lt_or_eq_of_le hx4) ?_ ?_
  · have hx3 : (lt x four :: Γ) ⊢[PRAAx] x ≐ three :=
      le_antisymm (Common.le_of_lt_succ Prf.hyp0) hx.wk
    have hsum1 : (lt x four :: Γ) ⊢[PRAAx] a + b + c ≐ one := by
      refine withEq hx3 fun hx' => withEq hs.wk fun hs' => ?_
      apply deriveNat; ipra_simps; linear_combination hs' - hx'
    refine .orE (sum_three_eq_one hsum1) ?_ (.orE Prf.hyp0 ?_ ?_)
    · exact .orI₂ (.orI₁ (.andI hx3.wk Prf.hyp0))
    · exact .orI₂ (.orI₂ (.orI₁ (.andI hx3.wk.wk Prf.hyp0)))
    · exact .orI₂ (.orI₂ (.orI₂ (.andI hx3.wk.wk Prf.hyp0)))
  · have habc0 : ((x ≐ four) :: Γ) ⊢[PRAAx] a + b + c ≐ zero := by
      refine withEq Prf.hyp0 fun hx' => withEq hs.wk fun hs' => ?_
      apply deriveNat; ipra_simps; linear_combination hs' - hx'
    have ha0 : ((x ≐ four) :: Γ) ⊢[PRAAx] a ≐ zero :=
      le_antisymm (le_congr (.eqRefl a) habc0 (le_trans (le_add_right a b) (le_add_right _ c))) (zero_le a)
    have hb0 : ((x ≐ four) :: Γ) ⊢[PRAAx] b ≐ zero :=
      le_antisymm (le_congr (.eqRefl b) habc0 (le_trans (le_add_left b a) (le_add_right _ c))) (zero_le b)
    have hc0 : ((x ≐ four) :: Γ) ⊢[PRAAx] c ≐ zero :=
      le_antisymm (le_congr (.eqRefl c) habc0 (le_add_left c (a + b))) (zero_le c)
    exact .orI₁ (.andI Prf.hyp0 (.andI ha0 (.andI hb0 hc0)))

private theorem not_dvd5_of_mul_add (q r : PTm n) (hr1 : Γ ⊢[PRAAx] le one r)
    (hr5 : Γ ⊢[PRAAx] lt r (num 5)) :
    Γ ⊢[PRAAx] neg (dvd (num 5) (num 5 * q + r)) := by
  have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
  have hrem := (div_mod_unique_at h5p (.eqRefl (num 5 * q + r)) hr5).andE₂
  exact .impI (succ_ne_zero ((Common.pos_of_one_le hr1.wk).eqSymm.eqTrans (hrem.wk.eqSymm.eqTrans Prf.hyp0)))

private theorem not_dvd5_digits (a0 a1 a2 a3 q r : PTm n) {j : PTm n}
    (ha : Γ ⊢[PRAAx] d5 zero j ≐ a0 ⋏ d5 one j ≐ a1 ⋏ d5 two j ≐ a2 ⋏ d5 three j ≐ a3)
    (hdvd : Γ ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum j))
    (hr1 : Γ ⊢[PRAAx] le one r) (hr5 : Γ ⊢[PRAAx] lt r (num 5))
    (heq : Γ ⊢[PRAAx] one * a0 + two * a1 + three * a2 + four * a3 ≐ num 5 * q + r) :
    Γ ⊢[PRAAx] fourSiteRouted j ⋎ fourSiteBalanced j :=
  .botE _ ((not_dvd5_of_mul_add q r hr1 hr5).impE
    (dvd_congr ((weight_sum_congr_digits ha.andE₁ ha.andE₂.andE₁
      ha.andE₂.andE₂.andE₁ ha.andE₂.andE₂.andE₂).eqTrans heq) hdvd))

private theorem reconstruct_word_eq (a0 a1 a2 a3 tgt : PTm n) {j : PTm n}
    (hrec : Γ ⊢[PRAAx] d5 zero j + num 5 * d5 one j + num 25 * d5 two j + (num 5 * num 25) * d5 three j ≐ j)
    (ha : Γ ⊢[PRAAx] d5 zero j ≐ a0 ⋏ d5 one j ≐ a1 ⋏ d5 two j ≐ a2 ⋏ d5 three j ≐ a3)
    (heq : Γ ⊢[PRAAx] a0 + num 5 * a1 + num 25 * a2 + (num 5 * num 25) * a3 ≐ tgt) :
    Γ ⊢[PRAAx] j ≐ tgt :=
  hrec.eqSymm.eqTrans ((congrAdd (congrAdd (congrAdd ha.andE₁
    (congrMul (.eqRefl _) ha.andE₂.andE₁))
    (congrMul (.eqRefl _) ha.andE₂.andE₂.andE₁))
    (congrMul (.eqRefl _) ha.andE₂.andE₂.andE₂)).eqTrans heq)

private theorem div5_ge3_slot0 {j : PTm n}
    (hsum : Γ ⊢[PRAAx] d5 zero j + d5 one j + d5 two j + d5 three j ≐ four)
    (hrec : Γ ⊢[PRAAx] d5 zero j + num 5 * d5 one j + num 25 * d5 two j + (num 5 * num 25) * d5 three j ≐ j)
    (hd0 : Γ ⊢[PRAAx] le three (d5 zero j)) (hdvd : Γ ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum j)) :
    Γ ⊢[PRAAx] fourSiteRouted j ⋎ fourSiteBalanced j := by
  have hcas := ge3_of_sum4 hsum hd0
  refine .orE hcas ?_ (.orE Prf.hyp0 ?_ (.orE Prf.hyp0 ?_ ?_))
  · exact not_dvd5_digits four zero zero zero zero four Prf.hyp0 hdvd.wk
      (OrderTactics.one_le_num (k := 4) (by omega)) (num_lt_of_lt 4 5 (by omega))
      (by apply deriveNat; ipra_simps; norm_num)
  · exact .orI₁ (.orI₁ (reconstruct_word_eq three one zero zero (num 8) hrec.wk.wk Prf.hyp0
      (by apply deriveNat; ipra_simps; norm_num)))
  · exact not_dvd5_digits three zero one zero one one Prf.hyp0 hdvd.wk.wk.wk
      (le_refl one) (num_lt_of_lt 1 5 (by omega)) (by apply deriveNat; ipra_simps; norm_num)
  · exact not_dvd5_digits three zero zero one one two Prf.hyp0 hdvd.wk.wk.wk
      (OrderTactics.one_le_num (k := 2) (by omega)) (num_lt_of_lt 2 5 (by omega))
      (by apply deriveNat; ipra_simps; norm_num)

private theorem div5_ge3_slot1 {j : PTm n}
    (hsum : Γ ⊢[PRAAx] d5 zero j + d5 one j + d5 two j + d5 three j ≐ four)
    (hrec : Γ ⊢[PRAAx] d5 zero j + num 5 * d5 one j + num 25 * d5 two j + (num 5 * num 25) * d5 three j ≐ j)
    (hd1 : Γ ⊢[PRAAx] le three (d5 one j)) (hdvd : Γ ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum j)) :
    Γ ⊢[PRAAx] fourSiteRouted j ⋎ fourSiteBalanced j := by
  have hsum' : Γ ⊢[PRAAx] d5 one j + d5 zero j + d5 two j + d5 three j ≐ four :=
    (by ipra_ring : Γ ⊢[PRAAx] d5 one j + d5 zero j + d5 two j + d5 three j ≐
      d5 zero j + d5 one j + d5 two j + d5 three j).eqTrans hsum
  have hcas := ge3_of_sum4 hsum' hd1
  let perm {Δ : List (Fm PTm n)} {a b c d : PTm n}
      (h : Δ ⊢[PRAAx] d5 one j ≐ b ⋏ d5 zero j ≐ a ⋏ d5 two j ≐ c ⋏ d5 three j ≐ d) :
      Δ ⊢[PRAAx] d5 zero j ≐ a ⋏ d5 one j ≐ b ⋏ d5 two j ≐ c ⋏ d5 three j ≐ d :=
    .andI h.andE₂.andE₁ (.andI h.andE₁ (.andI h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂))
  refine .orE hcas ?_ (.orE Prf.hyp0 ?_ (.orE Prf.hyp0 ?_ ?_))
  · exact not_dvd5_digits zero four zero zero one three (perm Prf.hyp0) hdvd.wk
      (OrderTactics.one_le_num (k := 3) (by omega)) (num_lt_of_lt 3 5 (by omega))
      (by apply deriveNat; ipra_simps; norm_num)
  · exact not_dvd5_digits one three zero zero one two (perm Prf.hyp0) hdvd.wk.wk
      (OrderTactics.one_le_num (k := 2) (by omega)) (num_lt_of_lt 2 5 (by omega))
      (by apply deriveNat; ipra_simps; norm_num)
  · exact not_dvd5_digits zero three one zero one four (perm Prf.hyp0) hdvd.wk.wk.wk
      (OrderTactics.one_le_num (k := 4) (by omega)) (num_lt_of_lt 4 5 (by omega))
      (by apply deriveNat; ipra_simps; norm_num)
  · exact .orI₁ (.orI₂ (.orI₂ (.orI₁
      (reconstruct_word_eq zero three zero one c140 hrec.wk.wk.wk (perm Prf.hyp0)
        (by unfold c140; apply deriveNat; ipra_simps; norm_num)))))

private theorem div5_ge3_slot2 {j : PTm n}
    (hsum : Γ ⊢[PRAAx] d5 zero j + d5 one j + d5 two j + d5 three j ≐ four)
    (hrec : Γ ⊢[PRAAx] d5 zero j + num 5 * d5 one j + num 25 * d5 two j + (num 5 * num 25) * d5 three j ≐ j)
    (hd2 : Γ ⊢[PRAAx] le three (d5 two j)) (hdvd : Γ ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum j)) :
    Γ ⊢[PRAAx] fourSiteRouted j ⋎ fourSiteBalanced j := by
  have hsum' : Γ ⊢[PRAAx] d5 two j + d5 zero j + d5 one j + d5 three j ≐ four :=
    (by ipra_ring : Γ ⊢[PRAAx] d5 two j + d5 zero j + d5 one j + d5 three j ≐
      d5 zero j + d5 one j + d5 two j + d5 three j).eqTrans hsum
  have hcas := ge3_of_sum4 hsum' hd2
  let perm {Δ : List (Fm PTm n)} {a b c d : PTm n}
      (h : Δ ⊢[PRAAx] d5 two j ≐ c ⋏ d5 zero j ≐ a ⋏ d5 one j ≐ b ⋏ d5 three j ≐ d) :
      Δ ⊢[PRAAx] d5 zero j ≐ a ⋏ d5 one j ≐ b ⋏ d5 two j ≐ c ⋏ d5 three j ≐ d :=
    .andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁ (.andI h.andE₁ h.andE₂.andE₂.andE₂))
  refine .orE hcas ?_ (.orE Prf.hyp0 ?_ (.orE Prf.hyp0 ?_ ?_))
  · exact not_dvd5_digits zero zero four zero two two (perm Prf.hyp0) hdvd.wk
      (OrderTactics.one_le_num (k := 2) (by omega)) (num_lt_of_lt 2 5 (by omega))
      (by apply deriveNat; ipra_simps; norm_num)
  · exact .orI₁ (.orI₂ (.orI₁
      (reconstruct_word_eq one zero three zero (num 76) hrec.wk.wk (perm Prf.hyp0)
        (by apply deriveNat; ipra_simps; norm_num))))
  · exact not_dvd5_digits zero one three zero two one (perm Prf.hyp0) hdvd.wk.wk.wk
      (le_refl one) (num_lt_of_lt 1 5 (by omega)) (by apply deriveNat; ipra_simps; norm_num)
  · exact not_dvd5_digits zero zero three one two three (perm Prf.hyp0) hdvd.wk.wk.wk
      (OrderTactics.one_le_num (k := 3) (by omega)) (num_lt_of_lt 3 5 (by omega))
      (by apply deriveNat; ipra_simps; norm_num)

private theorem div5_ge3_slot3 {j : PTm n}
    (hsum : Γ ⊢[PRAAx] d5 zero j + d5 one j + d5 two j + d5 three j ≐ four)
    (hrec : Γ ⊢[PRAAx] d5 zero j + num 5 * d5 one j + num 25 * d5 two j + (num 5 * num 25) * d5 three j ≐ j)
    (hd3 : Γ ⊢[PRAAx] le three (d5 three j)) (hdvd : Γ ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum j)) :
    Γ ⊢[PRAAx] fourSiteRouted j ⋎ fourSiteBalanced j := by
  have hsum' : Γ ⊢[PRAAx] d5 three j + d5 zero j + d5 one j + d5 two j ≐ four :=
    (by ipra_ring : Γ ⊢[PRAAx] d5 three j + d5 zero j + d5 one j + d5 two j ≐
      d5 zero j + d5 one j + d5 two j + d5 three j).eqTrans hsum
  have hcas := ge3_of_sum4 hsum' hd3
  let perm {Δ : List (Fm PTm n)} {a b c d : PTm n}
      (h : Δ ⊢[PRAAx] d5 three j ≐ d ⋏ d5 zero j ≐ a ⋏ d5 one j ≐ b ⋏ d5 two j ≐ c) :
      Δ ⊢[PRAAx] d5 zero j ≐ a ⋏ d5 one j ≐ b ⋏ d5 two j ≐ c ⋏ d5 three j ≐ d :=
    .andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₂ h.andE₁))
  refine .orE hcas ?_ (.orE Prf.hyp0 ?_ (.orE Prf.hyp0 ?_ ?_))
  · exact not_dvd5_digits zero zero zero four three one (perm Prf.hyp0) hdvd.wk
      (le_refl one) (num_lt_of_lt 1 5 (by omega)) (by apply deriveNat; ipra_simps; norm_num)
  · exact not_dvd5_digits one zero zero three two three (perm Prf.hyp0) hdvd.wk.wk
      (OrderTactics.one_le_num (k := 3) (by omega)) (num_lt_of_lt 3 5 (by omega))
      (by apply deriveNat; ipra_simps; norm_num)
  · exact not_dvd5_digits zero one zero three two four (perm Prf.hyp0) hdvd.wk.wk.wk
      (OrderTactics.one_le_num (k := 4) (by omega)) (num_lt_of_lt 4 5 (by omega))
      (by apply deriveNat; ipra_simps; norm_num)
  · exact .orI₁ (.orI₂ (.orI₂ (.orI₂
      (reconstruct_word_eq zero zero one three c400 hrec.wk.wk.wk (perm Prf.hyp0)
        (by unfold c400; apply deriveNat; ipra_simps; norm_num)))))

private theorem div2_half {x : PTm n} (h : Γ ⊢[PRAAx] two * x ≐ four) : Γ ⊢[PRAAx] x ≐ two := by
  have h02 : Γ ⊢[PRAAx] lt zero (two : PTm n) := Common.one_le_two
  have h1 := (div_mod_unique_at (Common.succ_pos one)
    (by ipra_ring : Γ ⊢[PRAAx] two * x ≐ two * x + zero) h02).andE₁
  have h2 := (div_mod_unique_at (Common.succ_pos one)
    (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (four : PTm n) ≐ two * two + zero)
    h02).andE₁
  exact h1.eqSymm.eqTrans ((congrAp2 quoF h (.eqRefl two)).eqTrans h2)

/-- Conceptual classification of all 35 degree-4 words: `5 ∣ S(c)` holds iff `j` is one of the
4 routed words `{8, 76, 140, 400}` or one of the 3 balanced nonrouted words `{60, 156, 252}`. -/
theorem four_site_div5_iff (j : PTm n) (hw : Γ ⊢[PRAAx] word four four j four) :
    Γ ⊢[PRAAx]
      (dvd (num 5) (fourSiteWeightSum j) ⟶ (fourSiteRouted j ⋎ fourSiteBalanced j)) ⋏
      ((fourSiteRouted j ⋎ fourSiteBalanced j) ⟶ dvd (num 5) (fourSiteWeightSum j)) := by
  have hd_pair := (four_site_word_iff_digits j).andE₁.impE hw
  have hsum := hd_pair.andE₂
  have hrec := four_site_base5_reconstruct j hd_pair.andE₁
  refine .andI (.impI ?_) (.impI ?_)
  · refine .orE (lt_or_le (d5 zero j) three) ?_ (div5_ge3_slot0 hsum.wk.wk hrec.wk.wk Prf.hyp0 Prf.hyp1)
    refine .orE (lt_or_le (d5 one j) three) ?_ (div5_ge3_slot1 hsum.wk.wk.wk hrec.wk.wk.wk Prf.hyp0 Prf.hyp1.wk)
    refine .orE (lt_or_le (d5 two j) three) ?_ (div5_ge3_slot2 hsum.wk.wk.wk.wk hrec.wk.wk.wk.wk Prf.hyp0 Prf.hyp1.wk.wk)
    refine .orE (lt_or_le (d5 three j) three) ?_
      (div5_ge3_slot3 hsum.wk.wk.wk.wk.wk hrec.wk.wk.wk.wk.wk Prf.hyp0 Prf.hyp1.wk.wk.wk)
    let Δ := lt (d5 three j) three :: lt (d5 two j) three :: lt (d5 one j) three ::
      lt (d5 zero j) three :: dvd (num 5) (fourSiteWeightSum j) :: Γ
    have hsumD : Δ ⊢[PRAAx] d5 zero j + d5 one j + d5 two j + d5 three j ≐ four := hsum.wk.wk.wk.wk.wk
    have hrecD : Δ ⊢[PRAAx] d5 zero j + num 5 * d5 one j + num 25 * d5 two j +
        (num 5 * num 25) * d5 three j ≐ j := hrec.wk.wk.wk.wk.wk
    have hdvdD : Δ ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum j) := Prf.hyp1.wk.wk.wk
    have hd3 : Δ ⊢[PRAAx] lt (d5 three j) three := Prf.hyp0
    have hd2 : Δ ⊢[PRAAx] lt (d5 two j) three := Prf.hyp1
    have hd1 : Δ ⊢[PRAAx] lt (d5 one j) three := Prf.hyp1.wk
    have hd0 : Δ ⊢[PRAAx] lt (d5 zero j) three := Prf.hyp1.wk.wk
    have h5p : Δ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
      Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
    let k := quo (fourSiteWeightSum j) (num 5)
    have hSk : Δ ⊢[PRAAx] fourSiteWeightSum j ≐ num 5 * k :=
      (div_mod_at h5p).andE₁.eqTrans ((congrAdd (.eqRefl _) hdvdD).eqTrans (add_zero _))
    have hS4 : Δ ⊢[PRAAx] le four (fourSiteWeightSum j) :=
      le_congr hsumD (.eqRefl _) (le_of_eq_add (by
        unfold fourSiteWeightSum
        exact (by ipra_ring : Δ ⊢[PRAAx] one * d5 zero j + two * d5 one j + three * d5 two j + four * d5 three j ≐
          (d5 zero j + d5 one j + d5 two j + d5 three j) + (d5 one j + two * d5 two j + three * d5 three j))))
    have hS16 : Δ ⊢[PRAAx] le (fourSiteWeightSum j) (num 16) := by
      have h16 : Δ ⊢[PRAAx] four * (four : PTm n) ≐ num 16 := by apply deriveNat; ipra_simps; norm_num
      refine le_congr (.eqRefl _) ((congrMul (.eqRefl four) hsumD).eqTrans h16)
        (le_of_eq_add (d := three * d5 zero j + two * d5 one j + d5 two j) ?_)
      unfold fourSiteWeightSum
      ipra_ring
    have hk1 : Δ ⊢[PRAAx] le one k := by
      refine .orE (zero_or_succ k) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
      have h40 : ((k ≐ zero) :: Δ) ⊢[PRAAx] le four zero :=
        le_congr (.eqRefl four) (hSk.wk.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))) hS4.wk
      exact .botE _ (lt_zero_absurd _ (le_trans (Common.one_le_succ three) h40))
    have hk3 : Δ ⊢[PRAAx] le k three := by
      refine .orE (lt_or_le k four) (Common.le_of_lt_succ Prf.hyp0) ?_
      have h20 : (le four k :: Δ) ⊢[PRAAx] le (num 20) (num 16) :=
        le_trans (le_congr (by apply deriveNat; ipra_simps; norm_num :
            (le four k :: Δ) ⊢[PRAAx] num 5 * (four : PTm n) ≐ num 20)
          hSk.wk.eqSymm (mul_le_mul_left (num 5) Prf.hyp0)) hS16.wk
      exact .botE _ (le_lt_absurd _ h20 (num_lt_of_lt 16 20 (by omega)))
    refine .orE (le_three_cases k hk3) ?_ ?_
    · exact .botE _ (lt_zero_absurd _ (le_congr (.eqRefl one) Prf.hyp0 hk1.wk))
    · refine .orE Prf.hyp0 ?_ (.orE Prf.hyp0 ?_ ?_)
      · let Δk1 := ((k ≐ one) :: (k ≐ one ⋎ k ≐ two ⋎ k ≐ three) :: Δ)
        have hdiff1 : Δk1 ⊢[PRAAx] d5 one j + two * d5 two j + three * d5 three j ≐ one := by
          have hS5 : Δk1 ⊢[PRAAx] fourSiteWeightSum j ≐ num 5 :=
            hSk.wk.wk.eqTrans ((congrMul (.eqRefl (num 5)) (Prf.hyp0 : Δk1 ⊢[PRAAx] k ≐ one)).eqTrans
              (Common.mul_one_right (num 5)))
          refine withEq hS5 fun eS => withEq hsumD.wk.wk fun eh => ?_
          unfold fourSiteWeightSum at eS
          apply deriveNat; ipra_simps; linear_combination eS - eh
        have hdiff1' : Δk1 ⊢[PRAAx] d5 one j + (two * d5 two j + three * d5 three j) ≐ one :=
          (add_assoc _ _ _).eqSymm.eqTrans hdiff1
        have h23 : Δk1 ⊢[PRAAx] le (two * d5 two j + three * d5 three j) one :=
          le_congr (.eqRefl _) hdiff1' (le_add_left _ _)
        have hd2z : Δk1 ⊢[PRAAx] d5 two j ≐ zero := by
          refine .orE (zero_or_succ (d5 two j)) Prf.hyp0 ?_
          have h2le1 : ((d5 two j ≐ succ (pred (d5 two j))) :: Δk1) ⊢[PRAAx] le two one :=
            le_trans (le_congr (Common.mul_one_right two) (.eqRefl _)
              (mul_le_mul_left two (Order.zero_lt_of_eq_succ Prf.hyp0)))
              (le_trans (le_add_right _ _) h23.wk)
          exact .botE _ (le_lt_absurd _ h2le1 (num_lt_of_lt 1 2 (by omega)))
        have hd3z : Δk1 ⊢[PRAAx] d5 three j ≐ zero := by
          refine .orE (zero_or_succ (d5 three j)) Prf.hyp0 ?_
          have h3le1 : ((d5 three j ≐ succ (pred (d5 three j))) :: Δk1) ⊢[PRAAx] le three one :=
            le_trans (le_congr (Common.mul_one_right three) (.eqRefl _)
              (mul_le_mul_left three (Order.zero_lt_of_eq_succ Prf.hyp0)))
              (le_trans (le_add_left _ _) h23.wk)
          exact .botE _ (le_lt_absurd _ h3le1 (num_lt_of_lt 1 3 (by omega)))
        have hd03 : Δk1 ⊢[PRAAx] d5 zero j ≐ three := by
          refine withEq hdiff1 fun e1 => withEq hd2z fun e2 => withEq hd3z fun e3 => withEq hsumD.wk.wk fun eh => ?_
          apply deriveNat; ipra_simps; linear_combination eh - e1 + e2 + 2 * e3
        exact .botE _ (le_lt_absurd _ (le_congr (.eqRefl three) hd03.eqSymm (le_refl three)) (hd0.wk.wk : Δk1 ⊢[PRAAx] lt (d5 zero j) three))
      · let Δk2 := ((k ≐ two) :: (k ≐ two ⋎ k ≐ three) :: (k ≐ one ⋎ k ≐ two ⋎ k ≐ three) :: Δ)
        have heuc : Δk2 ⊢[PRAAx] three * d5 three j + d5 two j ≐ three * d5 zero j + d5 one j := by
          have hS10 : Δk2 ⊢[PRAAx] fourSiteWeightSum j ≐ num 10 :=
            hSk.wk.wk.wk.eqTrans ((congrMul (.eqRefl (num 5)) (Prf.hyp0 : Δk2 ⊢[PRAAx] k ≐ two)).eqTrans
              (by apply deriveNat; ipra_simps; norm_num))
          refine add_right_cancel (c := two * d5 zero j + four * d5 one j + num 5 * d5 two j + num 5 * d5 three j) ?_
          refine withEq hS10 fun eS => withEq hsumD.wk.wk.wk fun eh => ?_
          unfold fourSiteWeightSum at eS
          apply deriveNat; ipra_simps; linear_combination 2 * eS - 5 * eh
        have huniq := euclid_unique heuc hd2.wk.wk.wk hd1.wk.wk.wk
        have h2mul : Δk2 ⊢[PRAAx] two * (d5 zero j + d5 one j) ≐ four := by
          refine withEq huniq.andE₁ fun e30 => withEq huniq.andE₂ fun e21 => withEq hsumD.wk.wk.wk fun eh => ?_
          apply deriveNat; ipra_simps; linear_combination eh - e30 - e21
        have h01 : Δk2 ⊢[PRAAx] d5 zero j + d5 one j ≐ two := div2_half h2mul
        refine .orE (sum_two_eq_two h01) ?_ (.orE Prf.hyp0 ?_ ?_)
        · have hj60 : ((d5 zero j ≐ zero ⋏ d5 one j ≐ two) :: Δk2) ⊢[PRAAx] j ≐ num 60 := by
            refine hrecD.wk.wk.wk.wk.eqSymm.eqTrans ?_
            refine (congrAdd (congrAdd (congrAdd Prf.hyp0.andE₁
              (congrMul (.eqRefl _) Prf.hyp0.andE₂))
              (congrMul (.eqRefl _) (huniq.andE₂.wk.eqTrans Prf.hyp0.andE₂)))
              (congrMul (.eqRefl _) (huniq.andE₁.wk.eqTrans Prf.hyp0.andE₁))).eqTrans ?_
            apply deriveNat; ipra_simps; norm_num
          exact .orI₂ (.orI₁ hj60)
        · have hj156 : ((d5 zero j ≐ one ⋏ d5 one j ≐ one) ::
              ((d5 zero j ≐ one ⋏ d5 one j ≐ one) ⋎ (d5 zero j ≐ two ⋏ d5 one j ≐ zero)) :: Δk2) ⊢[PRAAx]
              j ≐ c156 := by
            refine hrecD.wk.wk.wk.wk.wk.eqSymm.eqTrans ?_
            refine (congrAdd (congrAdd (congrAdd Prf.hyp0.andE₁
              (congrMul (.eqRefl _) Prf.hyp0.andE₂))
              (congrMul (.eqRefl _) (huniq.andE₂.wk.wk.eqTrans Prf.hyp0.andE₂)))
              (congrMul (.eqRefl _) (huniq.andE₁.wk.wk.eqTrans Prf.hyp0.andE₁))).eqTrans ?_
            unfold c156; apply deriveNat; ipra_simps; norm_num
          exact .orI₂ (.orI₂ (.orI₁ hj156))
        · have hj252 : ((d5 zero j ≐ two ⋏ d5 one j ≐ zero) ::
              ((d5 zero j ≐ one ⋏ d5 one j ≐ one) ⋎ (d5 zero j ≐ two ⋏ d5 one j ≐ zero)) :: Δk2) ⊢[PRAAx]
              j ≐ c252 := by
            refine hrecD.wk.wk.wk.wk.wk.eqSymm.eqTrans ?_
            refine (congrAdd (congrAdd (congrAdd Prf.hyp0.andE₁
              (congrMul (.eqRefl _) Prf.hyp0.andE₂))
              (congrMul (.eqRefl _) (huniq.andE₂.wk.wk.eqTrans Prf.hyp0.andE₂)))
              (congrMul (.eqRefl _) (huniq.andE₁.wk.wk.eqTrans Prf.hyp0.andE₁))).eqTrans ?_
            unfold c252; apply deriveNat; ipra_simps; norm_num
          exact .orI₂ (.orI₂ (.orI₂ hj252))
      · let Δk3 := ((k ≐ three) :: (k ≐ two ⋎ k ≐ three) :: (k ≐ one ⋎ k ≐ two ⋎ k ≐ three) :: Δ)
        have hdiff1 : Δk3 ⊢[PRAAx] three * d5 zero j + two * d5 one j + d5 two j ≐ one := by
          have hS15 : Δk3 ⊢[PRAAx] fourSiteWeightSum j ≐ num 15 :=
            hSk.wk.wk.wk.eqTrans ((congrMul (.eqRefl (num 5)) (Prf.hyp0 : Δk3 ⊢[PRAAx] k ≐ three)).eqTrans
              (by apply deriveNat; ipra_simps; norm_num))
          refine withEq hS15 fun eS => withEq hsumD.wk.wk.wk fun eh => ?_
          unfold fourSiteWeightSum at eS
          apply deriveNat; ipra_simps; linear_combination 4 * eh - eS
        have hdiff1' : Δk3 ⊢[PRAAx] three * d5 zero j + (two * d5 one j + d5 two j) ≐ one :=
          (add_assoc _ _ _).eqSymm.eqTrans hdiff1
        have hd0z : Δk3 ⊢[PRAAx] d5 zero j ≐ zero := by
          refine .orE (zero_or_succ (d5 zero j)) Prf.hyp0 ?_
          have h3le1 : ((d5 zero j ≐ succ (pred (d5 zero j))) :: Δk3) ⊢[PRAAx] le three one :=
            le_trans (le_congr (Common.mul_one_right three) (.eqRefl _)
              (mul_le_mul_left three (Order.zero_lt_of_eq_succ Prf.hyp0)))
              (le_congr (.eqRefl _) hdiff1.wk (le_trans (le_add_right _ _) (le_add_right _ _)))
          exact .botE _ (le_lt_absurd _ h3le1 (num_lt_of_lt 1 3 (by omega)))
        have hd1z : Δk3 ⊢[PRAAx] d5 one j ≐ zero := by
          refine .orE (zero_or_succ (d5 one j)) Prf.hyp0 ?_
          have h2le1 : ((d5 one j ≐ succ (pred (d5 one j))) :: Δk3) ⊢[PRAAx] le two one :=
            le_trans (le_congr (Common.mul_one_right two) (.eqRefl _)
              (mul_le_mul_left two (Order.zero_lt_of_eq_succ Prf.hyp0)))
              (le_congr (.eqRefl _) hdiff1'.wk (le_trans (le_add_right _ _) (le_add_left _ _)))
          exact .botE _ (le_lt_absurd _ h2le1 (num_lt_of_lt 1 2 (by omega)))
        have hd33 : Δk3 ⊢[PRAAx] d5 three j ≐ three := by
          refine withEq hdiff1 fun e1 => withEq hd0z fun e0 => withEq hd1z fun e2 => withEq hsumD.wk.wk.wk fun eh => ?_
          apply deriveNat; ipra_simps; linear_combination eh - e1 + 2 * e0 + e2
        exact .botE _ (le_lt_absurd _ (le_congr (.eqRefl three) hd33.eqSymm (le_refl three)) (hd3.wk.wk.wk : Δk3 ⊢[PRAAx] lt (d5 three j) three))
  · have hr := routed_eval_facts (n := n) (Γ := ((fourSiteRouted j ⋎ fourSiteBalanced j) :: Γ))
    have hb := four_site_balanced_words_valid (n := n) (Γ := ((fourSiteRouted j ⋎ fourSiteBalanced j) :: Γ))
    refine .orE Prf.hyp0
      (.orE Prf.hyp0
        (dvd_congr (weight_sum_congr Prf.hyp0).eqSymm hr.andE₁.andE₂.wk.wk)
        (.orE Prf.hyp0
          (dvd_congr (weight_sum_congr Prf.hyp0).eqSymm hr.andE₂.andE₁.andE₂.wk.wk.wk)
          (.orE Prf.hyp0
            (dvd_congr (weight_sum_congr Prf.hyp0).eqSymm hr.andE₂.andE₂.andE₁.andE₂.wk.wk.wk.wk)
            (dvd_congr (weight_sum_congr Prf.hyp0).eqSymm hr.andE₂.andE₂.andE₂.andE₂.wk.wk.wk.wk))))
      (.orE Prf.hyp0
        (dvd_congr (weight_sum_congr Prf.hyp0).eqSymm hb.andE₁.andE₂.andE₂.wk.wk)
        (.orE Prf.hyp0
          (dvd_congr (weight_sum_congr Prf.hyp0).eqSymm hb.andE₂.andE₁.andE₂.andE₂.wk.wk.wk)
          (dvd_congr (weight_sum_congr Prf.hyp0).eqSymm hb.andE₂.andE₂.andE₂.andE₂.wk.wk.wk)))

private theorem or3_neg_elim {Δ : List (Fm PTm n)} {A B C : Fm PTm n}
    (ha : Δ ⊢[PRAAx] neg A) (hb : Δ ⊢[PRAAx] neg B) (hc : Δ ⊢[PRAAx] neg C) :
    Δ ⊢[PRAAx] (A ⋎ B ⋎ C) ⟶ Fm.bot :=
  .impI (.orE Prf.hyp0 (ha.wk.wk.impE Prf.hyp0)
    (.orE Prf.hyp0 (hb.wk.wk.wk.impE Prf.hyp0) (hc.wk.wk.wk.impE Prf.hyp0)))

private theorem or4_neg_elim {Δ : List (Fm PTm n)} {A B C D : Fm PTm n}
    (ha : Δ ⊢[PRAAx] neg A) (hb : Δ ⊢[PRAAx] neg B)
    (hc : Δ ⊢[PRAAx] neg C) (hd : Δ ⊢[PRAAx] neg D) :
    Δ ⊢[PRAAx] (A ⋎ B ⋎ C ⋎ D) ⟶ Fm.bot :=
  .impI (.orE Prf.hyp0 (ha.wk.wk.impE Prf.hyp0) ((or3_neg_elim hb.wk.wk hc.wk.wk hd.wk.wk).impE Prf.hyp0))

private theorem split_four_site_cases (j : PTm n) :
    Γ ⊢[PRAAx] fourSiteRouted j ⋎ fourSiteBalanced j ⋎
      (neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j)) := by
  refine .orE (eq_or_ne j (num 8)) (.orI₁ (.orI₁ Prf.hyp0)) ?_
  refine .orE (eq_or_ne j (num 76)) (.orI₁ (.orI₂ (.orI₁ Prf.hyp0))) ?_
  refine .orE (eq_or_ne j c140) (.orI₁ (.orI₂ (.orI₂ (.orI₁ Prf.hyp0)))) ?_
  refine .orE (eq_or_ne j c400) (.orI₁ (.orI₂ (.orI₂ (.orI₂ Prf.hyp0)))) ?_
  refine .orE (eq_or_ne j (num 60)) (.orI₂ (.orI₁ (.orI₁ Prf.hyp0))) ?_
  refine .orE (eq_or_ne j c156) (.orI₂ (.orI₁ (.orI₂ (.orI₁ Prf.hyp0)))) ?_
  refine .orE (eq_or_ne j c252) (.orI₂ (.orI₁ (.orI₂ (.orI₂ Prf.hyp0)))) ?_
  exact .orI₂ (.orI₂ (.andI
    (or4_neg_elim Prf.hyp1.wk.wk.wk.wk.wk Prf.hyp1.wk.wk.wk.wk Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk)
    (or3_neg_elim Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))

private theorem distinct_8_76 : Γ ⊢[PRAAx] neg ((num 8 : PTm n) ≐ num 76) :=
  ne_of_lt_diff (OrderTactics.one_le_num (k := 68) (by omega))
    (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 8 : PTm n) + num 68 ≐ num 76)
private theorem distinct_8_140 : Γ ⊢[PRAAx] neg ((num 8 : PTm n) ≐ c140) :=
  ne_of_lt_diff (OrderTactics.one_le_num (k := 132) (by omega))
    (by unfold c140; apply deriveNat; ipra_simps; norm_num)
private theorem distinct_8_400 : Γ ⊢[PRAAx] neg ((num 8 : PTm n) ≐ c400) :=
  ne_of_lt_diff (OrderTactics.one_le_num (k := 392) (by omega))
    (by unfold c400; apply deriveNat; ipra_simps; norm_num)
private theorem distinct_76_140 : Γ ⊢[PRAAx] neg ((num 76 : PTm n) ≐ c140) :=
  ne_of_lt_diff (OrderTactics.one_le_num (k := 64) (by omega))
    (by unfold c140; apply deriveNat; ipra_simps; norm_num)
private theorem distinct_76_400 : Γ ⊢[PRAAx] neg ((num 76 : PTm n) ≐ c400) :=
  ne_of_lt_diff (OrderTactics.one_le_num (k := 324) (by omega))
    (by unfold c400; apply deriveNat; ipra_simps; norm_num)
private theorem distinct_140_400 : Γ ⊢[PRAAx] neg ((c140 : PTm n) ≐ c400) :=
  ne_of_lt_diff (OrderTactics.one_le_num (k := 260) (by omega))
    (by unfold c140 c400; apply deriveNat; ipra_simps; norm_num)
private theorem distinct_60_156 : Γ ⊢[PRAAx] neg ((num 60 : PTm n) ≐ c156) :=
  ne_of_lt_diff (OrderTactics.one_le_num (k := 96) (by omega))
    (by unfold c156; apply deriveNat; ipra_simps; norm_num)
private theorem distinct_60_252 : Γ ⊢[PRAAx] neg ((num 60 : PTm n) ≐ c252) :=
  ne_of_lt_diff (OrderTactics.one_le_num (k := 192) (by omega))
    (by unfold c252; apply deriveNat; ipra_simps; norm_num)
private theorem distinct_156_252 : Γ ⊢[PRAAx] neg ((c156 : PTm n) ≐ c252) :=
  ne_of_lt_diff (OrderTactics.one_le_num (k := 96) (by omega))
    (by unfold c156 c252; apply deriveNat; ipra_simps; norm_num)

private theorem routed_not_balanced {j : PTm n} (hr : Γ ⊢[PRAAx] fourSiteRouted j) :
    Γ ⊢[PRAAx] neg (fourSiteBalanced j) := by
  refine .impI ?_
  have d8_60 : Γ ⊢[PRAAx] neg ((num 8 : PTm n) ≐ num 60) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 52) (by omega)) (by apply deriveNat; ipra_simps; norm_num)
  have d8_156 : Γ ⊢[PRAAx] neg ((num 8 : PTm n) ≐ c156) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 148) (by omega)) (by unfold c156; apply deriveNat; ipra_simps; norm_num)
  have d8_252 : Γ ⊢[PRAAx] neg ((num 8 : PTm n) ≐ c252) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 244) (by omega)) (by unfold c252; apply deriveNat; ipra_simps; norm_num)
  have d60_76 : Γ ⊢[PRAAx] neg ((num 60 : PTm n) ≐ num 76) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 16) (by omega)) (by apply deriveNat; ipra_simps; norm_num)
  have d76_156 : Γ ⊢[PRAAx] neg ((num 76 : PTm n) ≐ c156) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 80) (by omega)) (by unfold c156; apply deriveNat; ipra_simps; norm_num)
  have d76_252 : Γ ⊢[PRAAx] neg ((num 76 : PTm n) ≐ c252) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 176) (by omega)) (by unfold c252; apply deriveNat; ipra_simps; norm_num)
  have d60_140 : Γ ⊢[PRAAx] neg ((num 60 : PTm n) ≐ c140) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 80) (by omega)) (by unfold c140; apply deriveNat; ipra_simps; norm_num)
  have d140_156 : Γ ⊢[PRAAx] neg ((c140 : PTm n) ≐ c156) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 16) (by omega)) (by unfold c140 c156; apply deriveNat; ipra_simps; norm_num)
  have d140_252 : Γ ⊢[PRAAx] neg ((c140 : PTm n) ≐ c252) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 112) (by omega)) (by unfold c140 c252; apply deriveNat; ipra_simps; norm_num)
  have d60_400 : Γ ⊢[PRAAx] neg ((num 60 : PTm n) ≐ c400) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 340) (by omega)) (by unfold c400; apply deriveNat; ipra_simps; norm_num)
  have d156_400 : Γ ⊢[PRAAx] neg ((c156 : PTm n) ≐ c400) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 244) (by omega)) (by unfold c156 c400; apply deriveNat; ipra_simps; norm_num)
  have d252_400 : Γ ⊢[PRAAx] neg ((c252 : PTm n) ≐ c400) :=
    ne_of_lt_diff (OrderTactics.one_le_num (k := 148) (by omega)) (by unfold c252 c400; apply deriveNat; ipra_simps; norm_num)
  have hb (Δ : List (Fm PTm n)) (h8 : Δ ⊢[PRAAx] j ≐ num 8) (hbal : Δ ⊢[PRAAx] fourSiteBalanced j)
      (hd8_60 : Δ ⊢[PRAAx] neg ((num 8 : PTm n) ≐ num 60))
      (hd8_156 : Δ ⊢[PRAAx] neg ((num 8 : PTm n) ≐ c156))
      (hd8_252 : Δ ⊢[PRAAx] neg ((num 8 : PTm n) ≐ c252)) : Δ ⊢[PRAAx] Fm.bot :=
    .orE hbal (hd8_60.wk.impE (h8.wk.eqSymm.eqTrans Prf.hyp0))
      (.orE Prf.hyp0 (hd8_156.wk.wk.impE (h8.wk.wk.eqSymm.eqTrans Prf.hyp0))
        (hd8_252.wk.wk.impE (h8.wk.wk.eqSymm.eqTrans Prf.hyp0)))
  have h76 (Δ : List (Fm PTm n)) (h : Δ ⊢[PRAAx] j ≐ num 76) (hbal : Δ ⊢[PRAAx] fourSiteBalanced j)
      (hd60 : Δ ⊢[PRAAx] neg ((num 60 : PTm n) ≐ num 76))
      (hd156 : Δ ⊢[PRAAx] neg ((num 76 : PTm n) ≐ c156))
      (hd252 : Δ ⊢[PRAAx] neg ((num 76 : PTm n) ≐ c252)) : Δ ⊢[PRAAx] Fm.bot :=
    .orE hbal (hd60.wk.impE (Prf.hyp0.eqSymm.eqTrans h.wk))
      (.orE Prf.hyp0 (hd156.wk.wk.impE (h.wk.wk.eqSymm.eqTrans Prf.hyp0))
        (hd252.wk.wk.impE (h.wk.wk.eqSymm.eqTrans Prf.hyp0)))
  have h140 (Δ : List (Fm PTm n)) (h : Δ ⊢[PRAAx] j ≐ c140) (hbal : Δ ⊢[PRAAx] fourSiteBalanced j)
      (hd60 : Δ ⊢[PRAAx] neg ((num 60 : PTm n) ≐ c140))
      (hd156 : Δ ⊢[PRAAx] neg ((c140 : PTm n) ≐ c156))
      (hd252 : Δ ⊢[PRAAx] neg ((c140 : PTm n) ≐ c252)) : Δ ⊢[PRAAx] Fm.bot :=
    .orE hbal (hd60.wk.impE (Prf.hyp0.eqSymm.eqTrans h.wk))
      (.orE Prf.hyp0 (hd156.wk.wk.impE (h.wk.wk.eqSymm.eqTrans Prf.hyp0))
        (hd252.wk.wk.impE (h.wk.wk.eqSymm.eqTrans Prf.hyp0)))
  have h400 (Δ : List (Fm PTm n)) (h : Δ ⊢[PRAAx] j ≐ c400) (hbal : Δ ⊢[PRAAx] fourSiteBalanced j)
      (hd60 : Δ ⊢[PRAAx] neg ((num 60 : PTm n) ≐ c400))
      (hd156 : Δ ⊢[PRAAx] neg ((c156 : PTm n) ≐ c400))
      (hd252 : Δ ⊢[PRAAx] neg ((c252 : PTm n) ≐ c400)) : Δ ⊢[PRAAx] Fm.bot :=
    .orE hbal (hd60.wk.impE (Prf.hyp0.eqSymm.eqTrans h.wk))
      (.orE Prf.hyp0 (hd156.wk.wk.impE (Prf.hyp0.eqSymm.eqTrans h.wk.wk))
        (hd252.wk.wk.impE (Prf.hyp0.eqSymm.eqTrans h.wk.wk)))
  refine .orE hr.wk
    (hb _ Prf.hyp0 Prf.hyp1 d8_60.wk.wk d8_156.wk.wk d8_252.wk.wk)
    (.orE Prf.hyp0
      (h76 _ Prf.hyp0 Prf.hyp1.wk d60_76.wk.wk.wk d76_156.wk.wk.wk d76_252.wk.wk.wk)
      (.orE Prf.hyp0
        (h140 _ Prf.hyp0 Prf.hyp1.wk.wk d60_140.wk.wk.wk.wk d140_156.wk.wk.wk.wk d140_252.wk.wk.wk.wk)
        (h400 _ Prf.hyp0 Prf.hyp1.wk.wk d60_400.wk.wk.wk.wk d156_400.wk.wk.wk.wk d252_400.wk.wk.wk.wk)))

private theorem fourSiteEdge_cases (j : PTm n) :
    Γ ⊢[PRAAx]
      (fourSiteRouted j ⟶ fourSiteEdge j ≐ one) ⋏
      (neg (fourSiteRouted j) ⟶ fourSiteEdge j ≐ zero) := by
  refine .andI (.impI ?_) (.impI ?_)
  · unfold fourSiteEdge
    have ne_of_eq {Δ : List (Fm PTm n)} {a b : PTm n}
        (hja : Δ ⊢[PRAAx] j ≐ a) (hne : Δ ⊢[PRAAx] neg (b ≐ a)) :
        Δ ⊢[PRAAx] neg (j ≐ b) :=
      .impI (hne.wk.impE (Prf.hyp0.eqSymm.eqTrans hja.wk))
    refine .orE Prf.hyp0
      (select_one _ _ _ (eqb_of_eq Prf.hyp0))
      (.orE Prf.hyp0
        ((select_zero _ _ _ (eqb_of_ne (ne_of_eq Prf.hyp0 distinct_8_76.wk.wk.wk))).eqTrans
          (select_one _ _ _ (eqb_of_eq Prf.hyp0)))
        (.orE Prf.hyp0
          ((select_zero _ _ _ (eqb_of_ne (ne_of_eq Prf.hyp0 distinct_8_140.wk.wk.wk.wk))).eqTrans
            ((select_zero _ _ _ (eqb_of_ne (ne_of_eq Prf.hyp0 distinct_76_140.wk.wk.wk.wk))).eqTrans
              (select_one _ _ _ (eqb_of_eq Prf.hyp0))))
          ((select_zero _ _ _ (eqb_of_ne (ne_of_eq Prf.hyp0 distinct_8_400.wk.wk.wk.wk))).eqTrans
            ((select_zero _ _ _ (eqb_of_ne (ne_of_eq Prf.hyp0 distinct_76_400.wk.wk.wk.wk))).eqTrans
              ((select_zero _ _ _ (eqb_of_ne (ne_of_eq Prf.hyp0 distinct_140_400.wk.wk.wk.wk))).eqTrans
                (select_one _ _ _ (eqb_of_eq Prf.hyp0)))))))
  · unfold fourSiteEdge
    have hn8 : (neg (fourSiteRouted j) :: Γ) ⊢[PRAAx] neg (j ≐ num 8) :=
      .impI (Prf.hyp1.impE (.orI₁ Prf.hyp0))
    have hn76 : (neg (fourSiteRouted j) :: Γ) ⊢[PRAAx] neg (j ≐ num 76) :=
      .impI (Prf.hyp1.impE (.orI₂ (.orI₁ Prf.hyp0)))
    have hn140 : (neg (fourSiteRouted j) :: Γ) ⊢[PRAAx] neg (j ≐ c140) :=
      .impI (Prf.hyp1.impE (.orI₂ (.orI₂ (.orI₁ Prf.hyp0))))
    have hn400 : (neg (fourSiteRouted j) :: Γ) ⊢[PRAAx] neg (j ≐ c400) :=
      .impI (Prf.hyp1.impE (.orI₂ (.orI₂ (.orI₂ Prf.hyp0))))
    exact (select_zero _ _ _ (eqb_of_ne hn8)).eqTrans
      ((select_zero _ _ _ (eqb_of_ne hn76)).eqTrans
        ((select_zero _ _ _ (eqb_of_ne hn140)).eqTrans (select_zero _ _ _ (eqb_of_ne hn400))))

private theorem fourSitePrefactor_eval (j : PTm n) :
    Γ ⊢[PRAAx]
      ((j ≐ num 60) ⋎ (j ≐ c252) ⟶ fourSitePrefactor j ≐ unitWeight (natCode two) (num 7)) ⋏
      (j ≐ c156 ⟶ fourSitePrefactor j ≐ unitWeight (natCode four) (num 7)) ⋏
      (neg (fourSiteBalanced j) ⟶ fourSitePrefactor j ≐ natCode zero) := by
  refine .andI (.impI ?_) (.andI (.impI ?_) (.impI ?_))
  · unfold fourSitePrefactor
    refine .orE Prf.hyp0 (select_one _ _ _ (eqb_of_eq Prf.hyp0)) ?_
    exact (select_zero _ _ _ (eqb_of_ne (.impI
      (distinct_60_252.wk.wk.wk.impE (Prf.hyp0.eqSymm.eqTrans Prf.hyp1))))).eqTrans
      (select_one _ _ _ (eqb_of_eq Prf.hyp0))
  · unfold fourSitePrefactor
    exact (select_zero _ _ _ (eqb_of_ne (.impI
        (distinct_60_156.wk.wk.impE (Prf.hyp0.eqSymm.eqTrans Prf.hyp1))))).eqTrans
      ((select_zero _ _ _ (eqb_of_ne (.impI
        (distinct_156_252.wk.wk.impE (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))))).eqTrans
        (select_one _ _ _ (eqb_of_eq Prf.hyp0)))
  · unfold fourSitePrefactor
    have hn60 : (neg (fourSiteBalanced j) :: Γ) ⊢[PRAAx] neg (j ≐ num 60) :=
      .impI (Prf.hyp1.impE (.orI₁ Prf.hyp0))
    have hn156 : (neg (fourSiteBalanced j) :: Γ) ⊢[PRAAx] neg (j ≐ c156) :=
      .impI (Prf.hyp1.impE (.orI₂ (.orI₁ Prf.hyp0)))
    have hn252 : (neg (fourSiteBalanced j) :: Γ) ⊢[PRAAx] neg (j ≐ c252) :=
      .impI (Prf.hyp1.impE (.orI₂ (.orI₂ Prf.hyp0)))
    exact (select_zero _ _ _ (eqb_of_ne hn60)).eqTrans
      ((select_zero _ _ _ (eqb_of_ne hn252)).eqTrans (select_zero _ _ _ (eqb_of_ne hn156)))

private theorem fourSiteError_target_eval (j : PTm n) :
    Γ ⊢[PRAAx]
      (fourSiteRouted j ⟶
        fourSiteError j ≐ unitWeight (natCode (num 7)) (num 100) ⋏
        fourSiteTarget j ≐ negative (unitWeight (natCode one) (num 75))) ⋏
      ((j ≐ num 60) ⋎ (j ≐ c252) ⟶
        fourSiteError j ≐ negative (unitWeight (natCode one) (num 50)) ⋏
        fourSiteTarget j ≐ unitWeight (natCode (num 93)) (num 35 * num 10)) ⋏
      (j ≐ c156 ⟶
        fourSiteError j ≐ negative (unitWeight (natCode two) (num 25)) ⋏
        fourSiteTarget j ≐ unitWeight (natCode (num 86)) (num 35 * num 5)) ⋏
      (neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j) ⟶
        fourSiteError j ≐ natCode zero ⋏ fourSiteTarget j ≐ natCode zero) := by
  have he := fourSiteEdge_cases (Γ := Γ) j
  refine .andI (.impI ?_) (.andI (.impI ?_) (.andI (.impI ?_) (.impI ?_)))
  · have h1 := he.andE₁.wk.impE Prf.hyp0
    refine .andI ?_ ?_
    · unfold fourSiteError; exact select_one _ _ _ h1
    · unfold fourSiteTarget; exact select_one _ _ _ h1
  · have hnr : ((j ≐ num 60 ⋎ j ≐ c252) :: Γ) ⊢[PRAAx] neg (fourSiteRouted j) := by
      refine .impI ?_
      have hb : (fourSiteRouted j :: (j ≐ num 60 ⋎ j ≐ c252) :: Γ) ⊢[PRAAx] fourSiteBalanced j :=
        .orE Prf.hyp1 (.orI₁ Prf.hyp0) (.orI₂ (.orI₂ Prf.hyp0))
      exact (routed_not_balanced (Prf.hyp0 : _ ⊢[PRAAx] fourSiteRouted j)).impE hb
    have h0 := he.andE₂.wk.impE hnr
    refine .orE Prf.hyp0 ?_ ?_
    · have h1e : ((j ≐ num 60) :: (j ≐ num 60 ⋎ j ≐ c252) :: Γ) ⊢[PRAAx] fourSiteError j ≐ negative (unitWeight (natCode one) (num 50)) := by
        unfold fourSiteError
        exact (select_zero _ _ _ h0.wk).eqTrans (select_one _ _ _ (eqb_of_eq Prf.hyp0))
      have h1t : ((j ≐ num 60) :: (j ≐ num 60 ⋎ j ≐ c252) :: Γ) ⊢[PRAAx] fourSiteTarget j ≐ unitWeight (natCode (num 93)) (num 35 * num 10) := by
        unfold fourSiteTarget
        exact (select_zero _ _ _ h0.wk).eqTrans (select_one _ _ _ (eqb_of_eq Prf.hyp0))
      exact .andI h1e h1t
    · have h2e : ((j ≐ c252) :: (j ≐ num 60 ⋎ j ≐ c252) :: Γ) ⊢[PRAAx] fourSiteError j ≐ negative (unitWeight (natCode one) (num 50)) := by
        unfold fourSiteError
        exact (select_zero _ _ _ h0.wk).eqTrans
          ((select_zero _ _ _ (eqb_of_ne (.impI (distinct_60_252.wk.wk.wk.impE (Prf.hyp0.eqSymm.eqTrans Prf.hyp1))))).eqTrans
            (select_one _ _ _ (eqb_of_eq Prf.hyp0)))
      have h2t : ((j ≐ c252) :: (j ≐ num 60 ⋎ j ≐ c252) :: Γ) ⊢[PRAAx] fourSiteTarget j ≐ unitWeight (natCode (num 93)) (num 35 * num 10) := by
        unfold fourSiteTarget
        exact (select_zero _ _ _ h0.wk).eqTrans
          ((select_zero _ _ _ (eqb_of_ne (.impI (distinct_60_252.wk.wk.wk.impE (Prf.hyp0.eqSymm.eqTrans Prf.hyp1))))).eqTrans
            (select_one _ _ _ (eqb_of_eq Prf.hyp0)))
      exact .andI h2e h2t
  · have hnr : ((j ≐ c156) :: Γ) ⊢[PRAAx] neg (fourSiteRouted j) := by
      refine .impI ?_
      exact (routed_not_balanced (Prf.hyp0 : _ ⊢[PRAAx] fourSiteRouted j)).impE (.orI₂ (.orI₁ Prf.hyp1))
    have h0 := he.andE₂.wk.impE hnr
    have he156 : ((j ≐ c156) :: Γ) ⊢[PRAAx] fourSiteError j ≐ negative (unitWeight (natCode two) (num 25)) := by
      unfold fourSiteError
      exact (select_zero _ _ _ h0).eqTrans
        ((select_zero _ _ _ (eqb_of_ne (.impI (distinct_60_156.wk.wk.impE (Prf.hyp0.eqSymm.eqTrans Prf.hyp1))))).eqTrans
          ((select_zero _ _ _ (eqb_of_ne (.impI (distinct_156_252.wk.wk.impE (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))))).eqTrans
            (select_one _ _ _ (eqb_of_eq Prf.hyp0))))
    have ht156 : ((j ≐ c156) :: Γ) ⊢[PRAAx] fourSiteTarget j ≐ unitWeight (natCode (num 86)) (num 35 * num 5) := by
      unfold fourSiteTarget
      exact (select_zero _ _ _ h0).eqTrans
        ((select_zero _ _ _ (eqb_of_ne (.impI (distinct_60_156.wk.wk.impE (Prf.hyp0.eqSymm.eqTrans Prf.hyp1))))).eqTrans
          ((select_zero _ _ _ (eqb_of_ne (.impI (distinct_156_252.wk.wk.impE (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))))).eqTrans
            (select_one _ _ _ (eqb_of_eq Prf.hyp0))))
    exact .andI he156 ht156
  · let Δnr := ((neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j)) :: Γ)
    have h0 : Δnr ⊢[PRAAx] fourSiteEdge j ≐ zero := he.andE₂.wk.impE Prf.hyp0.andE₁
    have hn60 : Δnr ⊢[PRAAx] neg (j ≐ num 60) := .impI (Prf.hyp0.wk.andE₂.impE (.orI₁ Prf.hyp0))
    have hn156 : ((neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j)) :: Γ) ⊢[PRAAx] neg (j ≐ c156) := .impI (Prf.hyp0.wk.andE₂.impE (.orI₂ (.orI₁ Prf.hyp0)))
    have hn252 : ((neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j)) :: Γ) ⊢[PRAAx] neg (j ≐ c252) := .impI (Prf.hyp0.wk.andE₂.impE (.orI₂ (.orI₂ Prf.hyp0)))
    have hez : ((neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j)) :: Γ) ⊢[PRAAx] fourSiteError j ≐ natCode zero := by
      unfold fourSiteError
      exact (select_zero _ _ _ h0).eqTrans
        ((select_zero _ _ _ (eqb_of_ne hn60)).eqTrans
          ((select_zero _ _ _ (eqb_of_ne hn252)).eqTrans (select_zero _ _ _ (eqb_of_ne hn156))))
    have htz : ((neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j)) :: Γ) ⊢[PRAAx] fourSiteTarget j ≐ natCode zero := by
      unfold fourSiteTarget
      exact (select_zero _ _ _ h0).eqTrans
        ((select_zero _ _ _ (eqb_of_ne hn60)).eqTrans
          ((select_zero _ _ _ (eqb_of_ne hn252)).eqTrans (select_zero _ _ _ (eqb_of_ne hn156))))
    exact .andI hez htz

/-- Uniform mod-3 multinomial congruence across ALL 35 degree-4 words:
`3 ∣ (M(j)·[5 ∣ S(j)] + 2·edge(j))`. -/
theorem four_site_multinomial_mod3 (j : PTm n) (hw : Γ ⊢[PRAAx] word four four j four) :
    Γ ⊢[PRAAx] dvd three
      (select (eqb (rem (fourSiteWeightSum j) (num 5)) zero) zero (fourSiteMultinomial j) +
        two * fourSiteEdge j) := by
  have he := fourSiteEdge_cases (Γ := Γ) j
  have hdiv5 := four_site_div5_iff j hw
  refine .orE (split_four_site_cases j) ?_ (.orE Prf.hyp0 ?_ ?_)
  · have hed : (fourSiteRouted j :: Γ) ⊢[PRAAx] fourSiteEdge j ≐ one := he.andE₁.wk.impE Prf.hyp0
    have hs5 : (fourSiteRouted j :: Γ) ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum j) := hdiv5.andE₂.wk.impE (.orI₁ Prf.hyp0)
    have hr := routed_eval_facts (n := n) (Γ := (fourSiteRouted j :: Γ))
    have hm4 : (fourSiteRouted j :: Γ) ⊢[PRAAx] fourSiteMultinomial j ≐ four :=
      .orE Prf.hyp0 ((multinomial_congr Prf.hyp0).eqTrans hr.andE₁.andE₁.wk)
        (.orE Prf.hyp0 ((multinomial_congr Prf.hyp0).eqTrans hr.andE₂.andE₁.andE₁.wk.wk)
          (.orE Prf.hyp0 ((multinomial_congr Prf.hyp0).eqTrans hr.andE₂.andE₂.andE₁.andE₁.wk.wk.wk)
            ((multinomial_congr Prf.hyp0).eqTrans hr.andE₂.andE₂.andE₂.andE₁.wk.wk.wk)))
    have hnum6 : (fourSiteRouted j :: Γ) ⊢[PRAAx]
        select (eqb (rem (fourSiteWeightSum j) (num 5)) zero) zero (fourSiteMultinomial j) +
          two * fourSiteEdge j ≐ three * two + zero := by
      refine (congrAdd ((select_one _ _ _ (eqb_of_eq hs5)).eqTrans hm4) (congrMul (.eqRefl two) hed)).eqTrans ?_
      apply deriveNat; ipra_simps; norm_num
    exact dvd_congr hnum6.eqSymm (div_mod_unique_at (Common.succ_pos two) (.eqRefl _)
      (num_lt_of_lt 0 3 (by omega))).andE₂
  · let Δb := (fourSiteBalanced j :: (fourSiteBalanced j ⋎ (neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j))) :: Γ)
    have hed : Δb ⊢[PRAAx] fourSiteEdge j ≐ zero := by
      refine he.andE₂.wk.wk.impE (.impI ?_)
      exact (routed_not_balanced (Prf.hyp0 : (fourSiteRouted j :: Δb) ⊢[PRAAx] fourSiteRouted j)).impE Prf.hyp1
    have hs5 : Δb ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum j) := hdiv5.andE₂.wk.wk.impE (.orI₂ Prf.hyp0)
    have hb := four_site_balanced_words_valid (n := n) (Γ := Δb)
    have hsel : Δb ⊢[PRAAx] select (eqb (rem (fourSiteWeightSum j) (num 5)) zero) zero (fourSiteMultinomial j) ≐ fourSiteMultinomial j := select_one _ zero (fourSiteMultinomial j) (eqb_of_eq hs5)
    refine .orE Prf.hyp0 ?_ (.orE Prf.hyp0 ?_ ?_)
    · have hm6 : ((j ≐ num 60) :: Δb) ⊢[PRAAx] fourSiteMultinomial j ≐ num 6 :=
        (multinomial_congr Prf.hyp0).eqTrans hb.andE₁.andE₂.andE₁.wk
      have hnum6 : ((j ≐ num 60) :: Δb) ⊢[PRAAx]
          select (eqb (rem (fourSiteWeightSum j) (num 5)) zero) zero (fourSiteMultinomial j) +
            two * fourSiteEdge j ≐ three * two + zero := by
        refine (congrAdd (hsel.wk.eqTrans hm6) (congrMul (.eqRefl two) hed.wk)).eqTrans ?_
        apply deriveNat; ipra_simps; norm_num
      exact dvd_congr hnum6.eqSymm (div_mod_unique_at (Common.succ_pos two) (.eqRefl _)
        (num_lt_of_lt 0 3 (by omega))).andE₂
    · have hm24 : ((j ≐ c156) :: (j ≐ c156 ⋎ j ≐ c252) :: Δb) ⊢[PRAAx] fourSiteMultinomial j ≐ num 24 :=
        (multinomial_congr Prf.hyp0).eqTrans hb.andE₂.andE₁.andE₂.andE₁.wk.wk
      have hnum24 : ((j ≐ c156) :: (j ≐ c156 ⋎ j ≐ c252) :: Δb) ⊢[PRAAx]
          select (eqb (rem (fourSiteWeightSum j) (num 5)) zero) zero (fourSiteMultinomial j) +
            two * fourSiteEdge j ≐ three * num 8 + zero := by
        refine (congrAdd (hsel.wk.wk.eqTrans hm24) (congrMul (.eqRefl two) hed.wk.wk)).eqTrans ?_
        apply deriveNat; ipra_simps; norm_num
      exact dvd_congr hnum24.eqSymm (div_mod_unique_at (Common.succ_pos two) (.eqRefl _)
        (num_lt_of_lt 0 3 (by omega))).andE₂
    · have hm6 : ((j ≐ c252) :: (j ≐ c156 ⋎ j ≐ c252) :: Δb) ⊢[PRAAx] fourSiteMultinomial j ≐ num 6 :=
        (multinomial_congr Prf.hyp0).eqTrans hb.andE₂.andE₂.andE₂.andE₁.wk.wk
      have hnum6 : ((j ≐ c252) :: (j ≐ c156 ⋎ j ≐ c252) :: Δb) ⊢[PRAAx]
          select (eqb (rem (fourSiteWeightSum j) (num 5)) zero) zero (fourSiteMultinomial j) +
            two * fourSiteEdge j ≐ three * two + zero := by
        refine (congrAdd (hsel.wk.wk.eqTrans hm6) (congrMul (.eqRefl two) hed.wk.wk)).eqTrans ?_
        apply deriveNat; ipra_simps; norm_num
      exact dvd_congr hnum6.eqSymm (div_mod_unique_at (Common.succ_pos two) (.eqRefl _)
        (num_lt_of_lt 0 3 (by omega))).andE₂
  · let Δn := ((neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j)) ::
        (fourSiteBalanced j ⋎ (neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j))) :: Γ)
    have hed : Δn ⊢[PRAAx] fourSiteEdge j ≐ zero := he.andE₂.wk.wk.impE Prf.hyp0.andE₁
    have hns5 : Δn ⊢[PRAAx] neg (dvd (num 5) (fourSiteWeightSum j)) :=
      .impI (.orE (hdiv5.andE₁.wk.wk.wk.impE Prf.hyp0)
        (Prf.hyp1.wk.andE₁.impE Prf.hyp0) (Prf.hyp1.wk.andE₂.impE Prf.hyp0))
    have hz : Δn ⊢[PRAAx]
        select (eqb (rem (fourSiteWeightSum j) (num 5)) zero) zero (fourSiteMultinomial j) +
          two * fourSiteEdge j ≐ zero :=
      (congrAdd (select_zero _ _ _ (eqb_of_ne hns5)) (congrMul (.eqRefl two) hed)).eqTrans
        ((congrAdd (.eqRefl zero) (mul_zero two)).eqTrans (zero_add zero))
    exact dvd_congr hz.eqSymm (rem_zero three)

private theorem unitWeight_nat_integral (a d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hnd : Γ ⊢[PRAAx] neg (dvd three d)) :
    Γ ⊢[PRAAx] integral three (unitWeight (natCode a) d) :=
  integral_multiply three (natCode a) _ prime_three (nat_integral three a prime_three)
    (integral_normalize three d (ZT.ofNat one) prime_three hd hnd)

private theorem not_dvd3_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ three * b + one ⋎ a ≐ three * b + two) :
    Γ ⊢[PRAAx] neg (dvd three a) := by
  refine .impI (.orE h.wk ?_ ?_)
  · have hr : ((a ≐ three * b + one) :: dvd three a :: Γ) ⊢[PRAAx] rem a three ≐ one :=
      (div_mod_unique_at (Common.succ_pos two) Prf.hyp0 (num_lt_of_lt 1 3 (by omega))).andE₂
    exact succ_ne_zero (hr.eqSymm.eqTrans Prf.hyp1)
  · have hr : ((a ≐ three * b + two) :: dvd three a :: Γ) ⊢[PRAAx] rem a three ≐ two :=
      (div_mod_unique_at (Common.succ_pos two) Prf.hyp0 (num_lt_of_lt 2 3 (by omega))).andE₂
    exact succ_ne_zero (hr.eqSymm.eqTrans Prf.hyp1)

private theorem routed_target_residue :
    let q := pw (three : PTm n) (num 8)
    let x := multiply (natCode q) (negative (unitWeight (natCode one) (num 75)))
    Γ ⊢[PRAAx] integral three x ⋏ scalarResidue three (num 8) x ≐ c4374 := by
  intro q x
  let x' := multiply (natCode (pw (three : PTm n) four))
    (multiply (natCode (pw three three)) (negative (unitWeight (natCode one) (num 25))))
  have h75 : Γ ⊢[PRAAx] le one (num 75 : PTm n) := OrderTactics.one_le_num (k := 75) (by omega)
  have h25 : Γ ⊢[PRAAx] le one (num 25 : PTm n) := OrderTactics.one_le_num (k := 25) (by omega)
  have h3_7 : Γ ⊢[PRAAx] pw (three : PTm n) (num 7) ≐ pw three four * pw three three :=
    (congrAp2 powF (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 7 : PTm n) ≐ four + three)
      (.eqRefl three)).eqTrans (pw_add three four three)
  have h3_8 : Γ ⊢[PRAAx] q ≐ pw (three : PTm n) (num 7) * three :=
    (congrAp2 powF (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ num 7 + one)
      (.eqRefl three)).eqTrans ((pw_add three (num 7) one).eqTrans (congrMul (.eqRefl _) (pw_one three)))
  have h75_eq : Γ ⊢[PRAAx] (num 75 : PTm n) ≐ three * num 25 := by apply deriveNat; ipra_simps; norm_num
  have hx_eq : Γ ⊢[PRAAx] x ≐ x' := by
    have heq1 : Γ ⊢[PRAAx] multiply x (natCode (num 75)) ≐ multiply x' (natCode (num 75)) := by
      have hL : Γ ⊢[PRAAx] multiply x (natCode (num 75)) ≐
          negative (natCode (pw (three : PTm n) (num 7) * three)) := by
        dsimp only [x]
        refine (multiply_associative _ _ _).eqTrans ?_
        refine (multiply_congr (.eqRefl _)
          ((multiply_negative_left _ _).eqTrans (negative_congr (unitWeight_mul_nat one (num 75) h75)))).eqTrans ?_
        exact (multiply_negative _ _).eqTrans
          (negative_congr ((natCode_multiply q one).eqTrans (natCode_congr
            ((Common.mul_one_right q).eqTrans h3_8))))
      have hR : Γ ⊢[PRAAx] multiply x' (natCode (num 75)) ≐
          negative (natCode (pw (three : PTm n) (num 7) * three)) := by
        dsimp only [x']
        have hperm : Γ ⊢[PRAAx]
            multiply (multiply (natCode (pw (three : PTm n) four))
              (multiply (natCode (pw three three)) (negative (unitWeight (natCode one) (num 25)))))
              (natCode (num 75)) ≐
            multiply (multiply (natCode (pw (three : PTm n) (num 7))) (natCode three))
              (multiply (negative (unitWeight (natCode one) (num 25))) (natCode (num 25))) := by
          have h1 : Γ ⊢[PRAAx]
              multiply (natCode (pw (three : PTm n) four)) (natCode (pw three three)) ≐
              natCode (pw three (num 7)) :=
            (natCode_multiply _ _).eqTrans (natCode_congr h3_7.eqSymm)
          have h2 : Γ ⊢[PRAAx] natCode (num 75 : PTm n) ≐ multiply (natCode three) (natCode (num 25)) :=
            (natCode_congr h75_eq).eqTrans (natCode_multiply three (num 25)).eqSymm
          refine (multiply_congr (multiply_associative _ _ _).eqSymm h2).eqTrans ?_
          refine (multiply_congr (multiply_congr h1 (.eqRefl _)) (.eqRefl _)).eqTrans ?_
          exact (multiply_associative _ _ _).eqTrans
            ((multiply_congr (.eqRefl _) ((multiply_associative _ _ _).eqSymm.eqTrans
              ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans
                (multiply_associative _ _ _)))).eqTrans (multiply_associative _ _ _).eqSymm)
        have h25c : Γ ⊢[PRAAx] multiply (negative (unitWeight (natCode one) (num 25))) (natCode (num 25)) ≐
            negative (natCode one) :=
          (multiply_negative_left _ _).eqTrans (negative_congr (unitWeight_mul_nat one (num 25) h25))
        refine hperm.eqTrans ((multiply_congr (natCode_multiply (pw three (num 7)) three) h25c).eqTrans ?_)
        exact (multiply_negative _ _).eqTrans
          (negative_congr ((natCode_multiply (pw three (num 7) * three) one).eqTrans
            (natCode_congr (Common.mul_one_right _))))
      exact hL.eqTrans hR.eqSymm
    exact mul_natCode_cancel' (num 75) x x' h75 (multiply_guard _ _) (multiply_guard _ _) heq1
  have hc := four_site_packed_1836_check (n := n) (Γ := Γ)
  have hint : Γ ⊢[PRAAx] integral three x := by
    ipra_rw [hx_eq] using [subst_integral]
    exact integral_multiply three _ _ prime_three (nat_integral three _ prime_three) hc.andE₁
  have hprod := scalar_residue_product three (num 8) (natCode (pw three four))
    (multiply (natCode (pw three three)) (negative (unitWeight (natCode one) (num 25))))
    prime_three (nat_integral three _ prime_three) hc.andE₁
  have posq : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_pw (Common.succ_pos two) (num 8)
  have hlt81 : Γ ⊢[PRAAx] lt (pw (three : PTm n) four) q :=
    lt_congr ((congrAp2 powF four_eq_num4_self three_eq_num3).eqTrans (pw_numeral 3 4)).eqSymm
      four_site_3_pow_8.eqSymm
      (lt_of_lt_of_le (num_lt_of_lt 81 82 (by omega))
        (le_congr (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 82 : PTm n) ≐ num 81 + one).eqSymm
          (.eqRefl _) (le_of_eq_add (by apply deriveNat; ipra_simps; norm_num :
            Γ ⊢[PRAAx] (num 81 + one : PTm n) + (num 64 * num 100 + num 79) ≐ num 81 * num 81).eqSymm)))
  have hsr_p : Γ ⊢[PRAAx] scalarResidue three (num 8) (natCode (pw three four)) ≐ pw three four :=
    (scalar_residue_nat_rem three (num 8) (pw three four) prime_three).eqTrans
      (Division.div_mod_of_lt posq hlt81).andE₂
  have hres : Γ ⊢[PRAAx] scalarResidue three (num 8) x ≐ c4374 := by
    have h1 : Γ ⊢[PRAAx] rem (scalarResidue three (num 8) x') q ≐ c4374 :=
      hprod.eqSymm.eqTrans ((rem_mul_congr_both posq
        (congrAp2 remF hsr_p (.eqRefl q))
        (congrAp2 remF hc.andE₂.andE₁ (.eqRefl q))).eqTrans hc.andE₂.andE₂.andE₁)
    have h2 : Γ ⊢[PRAAx] rem (scalarResidue three (num 8) x') q ≐ scalarResidue three (num 8) x' :=
      (Division.div_mod_of_lt posq (scalar_residue_lt three (num 8) x' prime_three)).andE₂
    exact (by ipra_rw [hx_eq] using [subst_scalarResidue] :
      Γ ⊢[PRAAx] scalarResidue three (num 8) x ≐ scalarResidue three (num 8) x').eqTrans
      (h2.eqSymm.eqTrans h1)
  exact .andI hint hres
where
  four_eq_num4_self : Γ ⊢[PRAAx] (four : PTm n) ≐ num 4 := by apply deriveNat; ipra_simps; norm_num

private theorem routed_rational_identities :
    Γ ⊢[PRAAx]
      (multiply (natCode (num 12)) (unitWeight (natCode (num 7)) (num 100)) ≐
        add (natCode one) (negative (unitWeight (natCode four) (num 25)))) ⋏
      (negative (unitWeight (natCode one) (num 75)) ≐
        add (natCode zero) (add (negative (unitWeight (natCode one) (num 12)))
          (unitWeight (natCode (num 7)) (num 100)))) := by
  have h25_1 : Γ ⊢[PRAAx] le one (num 25 : PTm n) := OrderTactics.one_le_num (k := 25) (by omega)
  have h100_1 : Γ ⊢[PRAAx] le one (num 100 : PTm n) := OrderTactics.one_le_num (k := 100) (by omega)
  have h12_1 : Γ ⊢[PRAAx] le one (num 12 : PTm n) := OrderTactics.one_le_num (k := 12) (by omega)
  have h75_1 : Γ ⊢[PRAAx] le one (num 75 : PTm n) := OrderTactics.one_le_num (k := 75) (by omega)
  have h300_1 : Γ ⊢[PRAAx] le one (num 30 * num 10 : PTm n) :=
    Common.one_le_mul _ _ (OrderTactics.one_le_num (k := 30) (by omega)) (OrderTactics.one_le_num (k := 10) (by omega))
  have h4_1 : Γ ⊢[PRAAx] le one (four : PTm n) := OrderTactics.one_le_num (k := 4) (by omega)
  have hL : Γ ⊢[PRAAx] multiply (natCode (num 12)) (unitWeight (natCode (num 7)) (num 100)) ≐
      unitWeight (natCode (num 21)) (num 25) := by
    refine mul_natCode_cancel' (num 25) _ _ h25_1 (multiply_guard _ _) (multiply_guard _ _) ?_
    have h100 : Γ ⊢[PRAAx] (num 100 : PTm n) ≐ num 25 * four := by apply deriveNat; ipra_simps; norm_num
    have hw1 : Γ ⊢[PRAAx] multiply (unitWeight (natCode (num 7)) (num 100)) (natCode (num 25)) ≐
        unitWeight (natCode (num 7)) four := by
      refine mul_natCode_cancel' four _ _ h4_1 (multiply_guard _ _) (multiply_guard _ _) ?_
      exact (multiply_associative _ _ _).eqTrans
        ((multiply_congr (.eqRefl _) ((natCode_multiply (num 25) four).eqTrans (natCode_congr h100.eqSymm))).eqTrans
          ((unitWeight_mul_nat (num 7) (num 100) h100_1).eqTrans
            (unitWeight_mul_nat (num 7) four h4_1).eqSymm))
    have h12 : Γ ⊢[PRAAx] (num 12 : PTm n) ≐ four * three := by apply deriveNat; ipra_simps; norm_num
    have hl : Γ ⊢[PRAAx] multiply (multiply (natCode (num 12)) (unitWeight (natCode (num 7)) (num 100)))
        (natCode (num 25)) ≐ natCode (num 21) :=
      (multiply_associative _ _ _).eqTrans ((multiply_congr (.eqRefl _) hw1).eqTrans
        ((multiply_congr (natCode_congr h12) (.eqRefl _)).eqTrans
          ((unitWeight_mul_k_right (num 7) four three h4_1).eqTrans
            (natCode_congr (by apply deriveNat; ipra_simps; norm_num)))))
    exact hl.eqTrans (unitWeight_mul_nat (num 21) (num 25) h25_1).eqSymm
  have heq1 : Γ ⊢[PRAAx] multiply (natCode (num 12)) (unitWeight (natCode (num 7)) (num 100)) ≐
      add (natCode one) (negative (unitWeight (natCode four) (num 25))) :=
    hL.eqTrans (mul_sub_eq_of_cleared (unitWeight (natCode (num 21)) (num 25))
      (natCode one) (unitWeight (natCode four) (num 25)) (num 25) (num 21) (num 25) four h25_1
      (multiply_guard _ _) (unitWeight_mul_nat (num 21) (num 25) h25_1)
      ((natCode_multiply one (num 25)).eqTrans (natCode_congr (one_mul _)))
      (unitWeight_mul_nat four (num 25) h25_1) (by apply deriveNat; ipra_simps; norm_num)).eqSymm
  have heq2 : Γ ⊢[PRAAx] negative (unitWeight (natCode one) (num 75)) ≐
      add (natCode zero) (add (negative (unitWeight (natCode one) (num 12)))
        (unitWeight (natCode (num 7)) (num 100))) := by
    let u75 := unitWeight (natCode one) (num 75 : PTm n)
    let u7 := unitWeight (natCode (num 7)) (num 100 : PTm n)
    let u12 := unitWeight (natCode one) (num 12 : PTm n)
    have c1 : Γ ⊢[PRAAx] (num 30 * num 10 : PTm n) ≐ num 75 * four := by apply deriveNat; ipra_simps; norm_num
    have c2 : Γ ⊢[PRAAx] (num 30 * num 10 : PTm n) ≐ num 100 * three := by apply deriveNat; ipra_simps; norm_num
    have c3 : Γ ⊢[PRAAx] (num 30 * num 10 : PTm n) ≐ num 12 * num 25 := by apply deriveNat; ipra_simps; norm_num
    have c4 : Γ ⊢[PRAAx] (num 7 : PTm n) * three ≐ num 21 := by apply deriveNat; ipra_simps; norm_num
    have c5 : Γ ⊢[PRAAx] (four : PTm n) + num 21 ≐ num 25 := by apply deriveNat; ipra_simps; norm_num
    have h75c : Γ ⊢[PRAAx] multiply u75 (natCode (num 30 * num 10)) ≐ natCode four :=
      (multiply_congr (.eqRefl u75) (natCode_congr c1)).eqTrans
        ((unitWeight_mul_k one (num 75) four h75_1).eqTrans (natCode_congr (one_mul four)))
    have h7c : Γ ⊢[PRAAx] multiply u7 (natCode (num 30 * num 10)) ≐ natCode (num 21) :=
      (multiply_congr (.eqRefl u7) (natCode_congr c2)).eqTrans
        ((unitWeight_mul_k (num 7) (num 100) three h100_1).eqTrans (natCode_congr c4))
    have h12c : Γ ⊢[PRAAx] multiply u12 (natCode (num 30 * num 10)) ≐ natCode (num 25) :=
      (multiply_congr (.eqRefl u12) (natCode_congr c3)).eqTrans
        ((unitWeight_mul_k one (num 12) (num 25) h12_1).eqTrans (natCode_congr (one_mul (num 25))))
    have hsub := (mul_sub_neg_eq_of_cleared u75 u7 u12 (num 30 * num 10) four (num 21) (num 25)
      h300_1 h75c h7c h12c c5).eqSymm
    have hcomm : Γ ⊢[PRAAx] add u7 (negative u12) ≐ add (negative u12) u7 :=
      add_commutative (Γ := Γ) u7 (negative u12)
    have hz : Γ ⊢[PRAAx] add (negative u12) u7 ≐ add (natCode zero) (add (negative u12) u7) :=
      (add_zero_left_wf (Γ := Γ) (add (negative u12) u7) (add_guard (negative u12) u7)).eqSymm
    exact hsub.eqTrans (hcomm.eqTrans hz)
  exact .andI heq1 heq2

private theorem bal60_rational_identities :
    Γ ⊢[PRAAx]
      (multiply (natCode (num 12)) (negative (unitWeight (natCode one) (num 50))) ≐
        add (natCode zero) (negative (unitWeight (natCode (num 6)) (num 25)))) ⋏
      (unitWeight (natCode (num 93)) (num 35 * num 10) ≐
        add (unitWeight (natCode two) (num 7))
          (add (natCode zero) (negative (unitWeight (natCode one) (num 50))))) := by
  have h25_1 : Γ ⊢[PRAAx] le one (num 25 : PTm n) := OrderTactics.one_le_num (k := 25) (by omega)
  have h50_1 : Γ ⊢[PRAAx] le one (num 50 : PTm n) := OrderTactics.one_le_num (k := 50) (by omega)
  have h7_1 : Γ ⊢[PRAAx] le one (num 7 : PTm n) := OrderTactics.one_le_num (k := 7) (by omega)
  have h350_1 : Γ ⊢[PRAAx] le one (num 35 * num 10 : PTm n) :=
    Common.one_le_mul _ _ (OrderTactics.one_le_num (k := 35) (by omega)) (OrderTactics.one_le_num (k := 10) (by omega))
  have heq1 : Γ ⊢[PRAAx] multiply (natCode (num 12)) (negative (unitWeight (natCode one) (num 50))) ≐
      add (natCode zero) (negative (unitWeight (natCode (num 6)) (num 25))) := by
    have hz := (add_zero_left_wf (Γ := Γ) (negative (unitWeight (natCode (num 6)) (num 25)))
      (negative_guard (unitWeight (natCode (num 6)) (num 25)))).eqSymm
    refine Prf.eqTrans ?_ hz
    refine mul_natCode_cancel' (num 25) _ _ h25_1 (multiply_guard _ _) (negative_guard _) ?_
    have h50 : Γ ⊢[PRAAx] (num 50 : PTm n) ≐ num 25 * two := by apply deriveNat; ipra_simps; norm_num
    have hw1 : Γ ⊢[PRAAx] multiply (unitWeight (natCode one) (num 50)) (natCode (num 25)) ≐
        unitWeight (natCode one) two := by
      refine mul_natCode_cancel' two _ _ Common.one_le_two (multiply_guard _ _) (multiply_guard _ _) ?_
      exact (multiply_associative _ _ _).eqTrans
        ((multiply_congr (.eqRefl _) ((natCode_multiply (num 25) two).eqTrans (natCode_congr h50.eqSymm))).eqTrans
          ((unitWeight_mul_nat one (num 50) h50_1).eqTrans
            (unitWeight_mul_nat one two Common.one_le_two).eqSymm))
    have hnw : Γ ⊢[PRAAx] multiply (negative (unitWeight (natCode one) (num 50))) (natCode (num 25)) ≐
        negative (unitWeight (natCode one) two) :=
      (multiply_negative_left _ _).eqTrans (negative_congr hw1)
    have h12 : Γ ⊢[PRAAx] (num 12 : PTm n) ≐ two * num 6 := by apply deriveNat; ipra_simps; norm_num
    have hl : Γ ⊢[PRAAx] multiply (multiply (natCode (num 12))
        (negative (unitWeight (natCode one) (num 50)))) (natCode (num 25)) ≐
        negative (natCode (num 6)) :=
      (multiply_associative _ _ _).eqTrans ((multiply_congr (.eqRefl _) hnw).eqTrans
        ((multiply_negative _ _).eqTrans
          (negative_congr ((multiply_congr (natCode_congr h12) (.eqRefl _)).eqTrans
            ((unitWeight_mul_k_right one two (num 6) Common.one_le_two).eqTrans
              (natCode_congr (one_mul (num 6))))))))
    have hr1 : Γ ⊢[PRAAx] multiply (negative (unitWeight (natCode (num 6)) (num 25))) (natCode (num 25)) ≐
        negative (natCode (num 6)) :=
      (multiply_negative_left _ _).eqTrans (negative_congr (unitWeight_mul_nat (num 6) (num 25) h25_1))
    exact hl.eqTrans hr1.eqSymm
  have heq2 : Γ ⊢[PRAAx] unitWeight (natCode (num 93)) (num 35 * num 10) ≐
      add (unitWeight (natCode two) (num 7))
        (add (natCode zero) (negative (unitWeight (natCode one) (num 50)))) := by
    have hz := add_congr (.eqRefl (unitWeight (natCode two) (num 7)))
      (add_zero_left_wf (Γ := Γ) (negative (unitWeight (natCode one) (num 50)))
        (negative_guard (unitWeight (natCode one) (num 50)))).eqSymm
    refine Prf.eqTrans ?_ hz
    exact (mul_sub_eq_of_cleared (unitWeight (natCode (num 93)) (num 35 * num 10))
      (unitWeight (natCode two) (num 7)) (unitWeight (natCode one) (num 50))
      (num 35 * num 10) (num 93) (num 100) (num 7) h350_1 (multiply_guard _ _)
      (unitWeight_mul_nat (num 93) (num 35 * num 10) h350_1)
      ((multiply_congr (.eqRefl _) (natCode_congr (by apply deriveNat; ipra_simps; norm_num :
          Γ ⊢[PRAAx] (num 35 * num 10 : PTm n) ≐ num 7 * num 50))).eqTrans
        ((unitWeight_mul_k two (num 7) (num 50) h7_1).eqTrans
          (natCode_congr (by apply deriveNat; ipra_simps; norm_num))))
      ((multiply_congr (.eqRefl _) (natCode_congr (by apply deriveNat; ipra_simps; norm_num :
          Γ ⊢[PRAAx] (num 35 * num 10 : PTm n) ≐ num 50 * num 7))).eqTrans
        ((unitWeight_mul_k one (num 50) (num 7) h50_1).eqTrans (natCode_congr (one_mul (num 7)))))
      (by apply deriveNat; ipra_simps; norm_num)).eqSymm
  exact .andI heq1 heq2

private theorem bal156_rational_identities :
    Γ ⊢[PRAAx]
      (multiply (natCode (num 12)) (negative (unitWeight (natCode two) (num 25))) ≐
        add (natCode zero) (negative (unitWeight (natCode (num 24)) (num 25)))) ⋏
      (unitWeight (natCode (num 86)) (num 35 * num 5) ≐
        add (unitWeight (natCode four) (num 7))
          (add (natCode zero) (negative (unitWeight (natCode two) (num 25))))) := by
  have h25_1 : Γ ⊢[PRAAx] le one (num 25 : PTm n) := OrderTactics.one_le_num (k := 25) (by omega)
  have h7_1 : Γ ⊢[PRAAx] le one (num 7 : PTm n) := OrderTactics.one_le_num (k := 7) (by omega)
  have h175_1 : Γ ⊢[PRAAx] le one (num 35 * num 5 : PTm n) :=
    Common.one_le_mul _ _ (OrderTactics.one_le_num (k := 35) (by omega)) (OrderTactics.one_le_num (k := 5) (by omega))
  have heq1 : Γ ⊢[PRAAx] multiply (natCode (num 12)) (negative (unitWeight (natCode two) (num 25))) ≐
      add (natCode zero) (negative (unitWeight (natCode (num 24)) (num 25))) := by
    have hz := (add_zero_left_wf (Γ := Γ) (negative (unitWeight (natCode (num 24)) (num 25)))
      (negative_guard (unitWeight (natCode (num 24)) (num 25)))).eqSymm
    refine Prf.eqTrans ?_ hz
    refine mul_natCode_cancel' (num 25) _ _ h25_1 (multiply_guard _ _) (negative_guard _) ?_
    have hl : Γ ⊢[PRAAx] multiply (multiply (natCode (num 12))
        (negative (unitWeight (natCode two) (num 25)))) (natCode (num 25)) ≐
        negative (natCode (num 24)) :=
      (multiply_associative _ _ _).eqTrans
        ((multiply_congr (.eqRefl _) ((multiply_negative_left _ _).eqTrans
          (negative_congr (unitWeight_mul_nat two (num 25) h25_1)))).eqTrans
          ((multiply_negative _ _).eqTrans (negative_congr ((natCode_multiply (num 12) two).eqTrans
            (natCode_congr (by apply deriveNat; ipra_simps; norm_num))))))
    have hr1 : Γ ⊢[PRAAx] multiply (negative (unitWeight (natCode (num 24)) (num 25))) (natCode (num 25)) ≐
        negative (natCode (num 24)) :=
      (multiply_negative_left _ _).eqTrans (negative_congr (unitWeight_mul_nat (num 24) (num 25) h25_1))
    exact hl.eqTrans hr1.eqSymm
  have heq2 : Γ ⊢[PRAAx] unitWeight (natCode (num 86)) (num 35 * num 5) ≐
      add (unitWeight (natCode four) (num 7))
        (add (natCode zero) (negative (unitWeight (natCode two) (num 25)))) := by
    have hz := add_congr (.eqRefl (unitWeight (natCode four) (num 7)))
      (add_zero_left_wf (Γ := Γ) (negative (unitWeight (natCode two) (num 25)))
        (negative_guard (unitWeight (natCode two) (num 25)))).eqSymm
    refine Prf.eqTrans ?_ hz
    exact (mul_sub_eq_of_cleared (unitWeight (natCode (num 86)) (num 35 * num 5))
      (unitWeight (natCode four) (num 7)) (unitWeight (natCode two) (num 25))
      (num 35 * num 5) (num 86) (num 100) (num 14) h175_1 (multiply_guard _ _)
      (unitWeight_mul_nat (num 86) (num 35 * num 5) h175_1)
      ((multiply_congr (.eqRefl _) (natCode_congr (by apply deriveNat; ipra_simps; norm_num :
          Γ ⊢[PRAAx] (num 35 * num 5 : PTm n) ≐ num 7 * num 25))).eqTrans
        ((unitWeight_mul_k four (num 7) (num 25) h7_1).eqTrans
          (natCode_congr (by apply deriveNat; ipra_simps; norm_num))))
      ((multiply_congr (.eqRefl _) (natCode_congr (by apply deriveNat; ipra_simps; norm_num :
          Γ ⊢[PRAAx] (num 35 * num 5 : PTm n) ≐ num 25 * num 7))).eqTrans
        ((unitWeight_mul_k two (num 25) (num 7) h25_1).eqTrans
          (natCode_congr (by apply deriveNat; ipra_simps; norm_num))))
      (by apply deriveNat; ipra_simps; norm_num)).eqSymm
  exact .andI heq1 heq2

/-- Integrality, mod-`3^8` cleared residues, and exact rational identities across ALL 35 degree-4 words. -/
theorem four_site_all35_error_and_target_identities (j : PTm n) (hw : Γ ⊢[PRAAx] word four four j four) :
    let q := pw three (num 8)
    Γ ⊢[PRAAx]
      integral three (fourSiteError j) ⋏
      integral three (multiply (natCode q) (fourSiteTarget j)) ⋏
      (fourSiteRouted j ⟶
        scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j)) ≐ c4374) ⋏
      (neg (fourSiteRouted j) ⟶
        integral three (fourSiteTarget j) ⋏
        scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j)) ≐ zero) ⋏
      multiply (natCode (num 12)) (fourSiteError j) ≐
        add (natCode (fourSiteEdge j)) (negative (fourSiteF4 j)) ⋏
      fourSiteTarget j ≐
        add (fourSitePrefactor j) (add (negative (unitWeight (natCode (fourSiteEdge j)) (num 12))) (fourSiteError j)) := by
  intro q
  have hdv := fourSiteError_target_eval (Γ := Γ) j
  have hp := fourSitePrefactor_eval (Γ := Γ) j
  have he := fourSiteEdge_cases (Γ := Γ) j
  have hr := routed_eval_facts (n := n) (Γ := Γ)
  have hb := four_site_balanced_words_valid (n := n) (Γ := Γ)
  have hdiv5 := four_site_div5_iff j hw
  have h25_1 : Γ ⊢[PRAAx] le one (num 25 : PTm n) := OrderTactics.one_le_num (k := 25) (by omega)
  have h50_1 : Γ ⊢[PRAAx] le one (num 50 : PTm n) := OrderTactics.one_le_num (k := 50) (by omega)
  have h100_1 : Γ ⊢[PRAAx] le one (num 100 : PTm n) := OrderTactics.one_le_num (k := 100) (by omega)
  have h350_1 : Γ ⊢[PRAAx] le one (num 35 * num 10 : PTm n) :=
    Common.one_le_mul _ _ (OrderTactics.one_le_num (k := 35) (by omega)) (OrderTactics.one_le_num (k := 10) (by omega))
  have h175_1 : Γ ⊢[PRAAx] le one (num 35 * num 5 : PTm n) :=
    Common.one_le_mul _ _ (OrderTactics.one_le_num (k := 35) (by omega)) (OrderTactics.one_le_num (k := 5) (by omega))
  have h12_1 : Γ ⊢[PRAAx] le one (num 12 : PTm n) := OrderTactics.one_le_num (k := 12) (by omega)
  have hnd100 : Γ ⊢[PRAAx] neg (dvd three (num 100 : PTm n)) :=
    not_dvd3_of_lt (b := num 33) (.orI₁ (by apply deriveNat; ipra_simps; norm_num))
  have hnd50 : Γ ⊢[PRAAx] neg (dvd three (num 50 : PTm n)) :=
    not_dvd3_of_lt (b := num 16) (.orI₂ (by apply deriveNat; ipra_simps; norm_num))
  have hnd25 : Γ ⊢[PRAAx] neg (dvd three (num 25 : PTm n)) :=
    not_dvd3_of_lt (b := num 8) (.orI₁ (by apply deriveNat; ipra_simps; norm_num))
  have hnd350 : Γ ⊢[PRAAx] neg (dvd three (num 35 * num 10 : PTm n)) :=
    not_dvd3_of_lt (b := num 116) (.orI₂ (by apply deriveNat; ipra_simps; norm_num))
  have hnd175 : Γ ⊢[PRAAx] neg (dvd three (num 35 * num 5 : PTm n)) :=
    not_dvd3_of_lt (b := num 58) (.orI₁ (by apply deriveNat; ipra_simps; norm_num))
  have zero_mod_q {Δ : List (Fm PTm n)} {t : PTm n} (ht : Δ ⊢[PRAAx] integral three t) :
      Δ ⊢[PRAAx] scalarResidue three (num 8) (multiply (natCode q) t) ≐ zero := by
    have posq : Δ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_pw (Common.succ_pos two) (num 8)
    have hprod := scalar_residue_product three (num 8) (natCode q) t prime_three (nat_integral three q prime_three) ht
    have hq0 : Δ ⊢[PRAAx] scalarResidue three (num 8) (natCode q) ≐ zero :=
      (scalar_residue_nat_rem three (num 8) q prime_three).eqTrans
        (div_mod_unique_at posq (by ipra_ring : Δ ⊢[PRAAx] q ≐ q * one + zero)
          (Order.zero_lt_of_eq_succ posq)).andE₂
    have hlt := (Division.div_mod_of_lt posq (scalar_residue_lt three (num 8) (multiply (natCode q) t) prime_three)).andE₂
    have hm0 : Δ ⊢[PRAAx] rem (scalarResidue three (num 8) (natCode q) * scalarResidue three (num 8) t) q ≐ zero :=
      (congrAp2 remF (congrMul hq0 (.eqRefl _)) (.eqRefl q)).eqTrans
        ((congrAp2 remF (zero_mul _) (.eqRefl q)).eqTrans (rem_zero q))
    exact hlt.eqSymm.eqTrans (hprod.eqSymm.eqTrans hm0)
  refine .orE (split_four_site_cases j) ?_ (.orE Prf.hyp0 ?_ ?_)
  · let Δrt := (fourSiteRouted j :: Γ)
    have hrt : Δrt ⊢[PRAAx] fourSiteError j ≐ unitWeight (natCode (num 7)) (num 100) ⋏
        fourSiteTarget j ≐ negative (unitWeight (natCode one) (num 75)) :=
      hdv.andE₁.wk.impE Prf.hyp0
    have hrr := routed_target_residue (n := n) (Γ := Δrt)
    have herr_int : Δrt ⊢[PRAAx] integral three (fourSiteError j) := by
      ipra_rw [hrt.andE₁] using [subst_integral]
      exact unitWeight_nat_integral (num 7) (num 100) h100_1.wk hnd100.wk
    have hmul_int : Δrt ⊢[PRAAx] integral three (multiply (natCode q) (fourSiteTarget j)) := by
      ipra_rw [hrt.andE₂] using [subst_integral]; exact hrr.andE₁
    have hres_rt : Δrt ⊢[PRAAx] fourSiteRouted j ⟶
        scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j)) ≐ c4374 := by
      refine .impI ?_; ipra_rw [hrt.andE₂.wk] using [subst_scalarResidue]; exact hrr.andE₂.wk
    have hnr_vac : Δrt ⊢[PRAAx] neg (fourSiteRouted j) ⟶
        integral three (fourSiteTarget j) ⋏
        scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j)) ≐ zero :=
      .impI (.botE _ (Prf.hyp0.impE Prf.hyp1))
    have hF4 : Δrt ⊢[PRAAx] fourSiteF4 j ≐ unitWeight (natCode four) (num 25) := by
      have hs5 : Δrt ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum j) := hdiv5.wk.andE₂.impE (.orI₁ Prf.hyp0)
      have hm4 : Δrt ⊢[PRAAx] fourSiteMultinomial j ≐ four :=
        .orE Prf.hyp0 ((multinomial_congr Prf.hyp0).eqTrans hr.andE₁.andE₁.wk.wk)
          (.orE Prf.hyp0 ((multinomial_congr Prf.hyp0).eqTrans hr.andE₂.andE₁.andE₁.wk.wk.wk)
            (.orE Prf.hyp0 ((multinomial_congr Prf.hyp0).eqTrans hr.andE₂.andE₂.andE₁.andE₁.wk.wk.wk.wk)
              ((multinomial_congr Prf.hyp0).eqTrans hr.andE₂.andE₂.andE₂.andE₁.wk.wk.wk.wk)))
      unfold fourSiteF4
      ipra_rw [(select_one _ zero (fourSiteMultinomial j) (eqb_of_eq hs5)).eqTrans hm4] using [subst_unitWeight, subst_natCode]
    have hed1 : Δrt ⊢[PRAAx] fourSiteEdge j ≐ one := he.andE₁.wk.impE Prf.hyp0
    have hpre0 : Δrt ⊢[PRAAx] fourSitePrefactor j ≐ natCode zero :=
      hp.andE₂.andE₂.wk.impE (routed_not_balanced Prf.hyp0)
    have hrids := routed_rational_identities (n := n) (Γ := Δrt)
    have heq1 : Δrt ⊢[PRAAx] multiply (natCode (num 12)) (fourSiteError j) ≐
        add (natCode (fourSiteEdge j)) (negative (fourSiteF4 j)) :=
      (multiply_congr (.eqRefl _) hrt.andE₁).eqTrans
        (hrids.andE₁.eqTrans (add_congr (natCode_congr hed1) (negative_congr hF4)).eqSymm)
    have heq2 : Δrt ⊢[PRAAx] fourSiteTarget j ≐
        add (fourSitePrefactor j) (add (negative (unitWeight (natCode (fourSiteEdge j)) (num 12))) (fourSiteError j)) :=
      hrt.andE₂.eqTrans (hrids.andE₂.eqTrans
        (add_congr hpre0 (add_congr (negative_congr (multiply_congr (natCode_congr hed1) (.eqRefl _))) hrt.andE₁)).eqSymm)
    exact .andI herr_int (.andI hmul_int (.andI hres_rt (.andI hnr_vac (.andI heq1 heq2))))
  · let Δnb := (fourSiteBalanced j :: (fourSiteBalanced j ⋎ (neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j))) :: Γ)
    have hnr : Δnb ⊢[PRAAx] neg (fourSiteRouted j) :=
      .impI ((routed_not_balanced (Prf.hyp0 : (fourSiteRouted j :: Δnb) ⊢[PRAAx] fourSiteRouted j)).impE Prf.hyp1)
    have hed0 : Δnb ⊢[PRAAx] fourSiteEdge j ≐ zero := he.andE₂.wk.wk.impE hnr
    have hs5 : Δnb ⊢[PRAAx] dvd (num 5) (fourSiteWeightSum j) := hdiv5.wk.wk.andE₂.impE (.orI₂ Prf.hyp0)
    have hpre_zero : Δnb ⊢[PRAAx] negative (unitWeight (natCode (fourSiteEdge j)) (num 12)) ≐ natCode zero := by
      ipra_rw [hed0]
      exact (negative_congr (unitWeight_zero_num (num 12) h12_1.wk.wk)).eqTrans neg_natCode_zero
    have hsplit : Δnb ⊢[PRAAx] ((j ≐ num 60 ⋎ j ≐ c252) ⋎ j ≐ c156) :=
      .orE Prf.hyp0 (.orI₁ (.orI₁ Prf.hyp0))
        (.orE Prf.hyp0 (.orI₂ Prf.hyp0) (.orI₁ (.orI₂ Prf.hyp0)))
    refine .orE hsplit ?_ ?_
    · let Δb1 := (((j ≐ num 60) ⋎ (j ≐ c252)) :: Δnb)
      have hbt : Δb1 ⊢[PRAAx] fourSiteError j ≐ negative (unitWeight (natCode one) (num 50)) ⋏
          fourSiteTarget j ≐ unitWeight (natCode (num 93)) (num 35 * num 10) :=
        hdv.andE₂.andE₁.wk.wk.wk.impE Prf.hyp0
      have hpr : Δb1 ⊢[PRAAx] fourSitePrefactor j ≐ unitWeight (natCode two) (num 7) :=
        hp.andE₁.wk.wk.wk.impE Prf.hyp0
      have herr_int : Δb1 ⊢[PRAAx] integral three (fourSiteError j) := by
        ipra_rw [hbt.andE₁] using [subst_integral]
        exact integral_negative three _ prime_three
          (unitWeight_nat_integral one (num 50) h50_1.wk.wk.wk hnd50.wk.wk.wk)
      have ht_int : Δb1 ⊢[PRAAx] integral three (fourSiteTarget j) := by
        ipra_rw [hbt.andE₂] using [subst_integral]
        exact unitWeight_nat_integral (num 93) (num 35 * num 10) h350_1.wk.wk.wk hnd350.wk.wk.wk
      have hmul_int : Δb1 ⊢[PRAAx] integral three (multiply (natCode q) (fourSiteTarget j)) :=
        integral_multiply three _ _ prime_three (nat_integral three q prime_three) ht_int
      have hm6 : Δb1 ⊢[PRAAx] fourSiteMultinomial j ≐ num 6 :=
        .orE Prf.hyp0 ((multinomial_congr Prf.hyp0).eqTrans hb.andE₁.andE₂.andE₁.wk.wk.wk.wk)
          ((multinomial_congr Prf.hyp0).eqTrans hb.andE₂.andE₂.andE₂.andE₁.wk.wk.wk.wk)
      have hF4 : Δb1 ⊢[PRAAx] fourSiteF4 j ≐ unitWeight (natCode (num 6)) (num 25) := by
        unfold fourSiteF4
        ipra_rw [(select_one _ zero (fourSiteMultinomial j) (eqb_of_eq hs5.wk)).eqTrans hm6] using [subst_unitWeight, subst_natCode]
      have hb60 := bal60_rational_identities (n := n) (Γ := Δb1)
      have heq1 : Δb1 ⊢[PRAAx] multiply (natCode (num 12)) (fourSiteError j) ≐
          add (natCode (fourSiteEdge j)) (negative (fourSiteF4 j)) :=
        (multiply_congr (.eqRefl _) hbt.andE₁).eqTrans
          (hb60.andE₁.eqTrans (add_congr (natCode_congr hed0.wk) (negative_congr hF4)).eqSymm)
      have heq2 : Δb1 ⊢[PRAAx] fourSiteTarget j ≐
          add (fourSitePrefactor j) (add (negative (unitWeight (natCode (fourSiteEdge j)) (num 12))) (fourSiteError j)) :=
        hbt.andE₂.eqTrans (hb60.andE₂.eqTrans
          (add_congr hpr (add_congr hpre_zero.wk hbt.andE₁)).eqSymm)
      exact .andI herr_int (.andI hmul_int
        (.andI (.impI (.botE _ (hnr.wk.wk.impE Prf.hyp0)))
          (.andI (.impI (.andI ht_int.wk (zero_mod_q ht_int.wk))) (.andI heq1 heq2))))
    · let Δb2 := ((j ≐ c156) :: Δnb)
      have hbt : Δb2 ⊢[PRAAx] fourSiteError j ≐ negative (unitWeight (natCode two) (num 25)) ⋏
          fourSiteTarget j ≐ unitWeight (natCode (num 86)) (num 35 * num 5) :=
        hdv.andE₂.andE₂.andE₁.wk.wk.wk.impE Prf.hyp0
      have hpr : Δb2 ⊢[PRAAx] fourSitePrefactor j ≐ unitWeight (natCode four) (num 7) :=
        hp.andE₂.andE₁.wk.wk.wk.impE Prf.hyp0
      have herr_int : Δb2 ⊢[PRAAx] integral three (fourSiteError j) := by
        ipra_rw [hbt.andE₁] using [subst_integral]
        exact integral_negative three _ prime_three
          (unitWeight_nat_integral two (num 25) h25_1.wk.wk.wk hnd25.wk.wk.wk)
      have ht_int : Δb2 ⊢[PRAAx] integral three (fourSiteTarget j) := by
        ipra_rw [hbt.andE₂] using [subst_integral]
        exact unitWeight_nat_integral (num 86) (num 35 * num 5) h175_1.wk.wk.wk hnd175.wk.wk.wk
      have hmul_int : Δb2 ⊢[PRAAx] integral three (multiply (natCode q) (fourSiteTarget j)) :=
        integral_multiply three _ _ prime_three (nat_integral three q prime_three) ht_int
      have hm24 : Δb2 ⊢[PRAAx] fourSiteMultinomial j ≐ num 24 :=
        (multinomial_congr Prf.hyp0).eqTrans hb.andE₂.andE₁.andE₂.andE₁.wk.wk.wk
      have hF4 : Δb2 ⊢[PRAAx] fourSiteF4 j ≐ unitWeight (natCode (num 24)) (num 25) := by
        unfold fourSiteF4
        ipra_rw [(select_one _ zero (fourSiteMultinomial j) (eqb_of_eq hs5.wk)).eqTrans hm24] using [subst_unitWeight, subst_natCode]
      have hb156 := bal156_rational_identities (n := n) (Γ := Δb2)
      have heq1 : Δb2 ⊢[PRAAx] multiply (natCode (num 12)) (fourSiteError j) ≐
          add (natCode (fourSiteEdge j)) (negative (fourSiteF4 j)) :=
        (multiply_congr (.eqRefl _) hbt.andE₁).eqTrans
          (hb156.andE₁.eqTrans (add_congr (natCode_congr hed0.wk) (negative_congr hF4)).eqSymm)
      have heq2 : Δb2 ⊢[PRAAx] fourSiteTarget j ≐
          add (fourSitePrefactor j) (add (negative (unitWeight (natCode (fourSiteEdge j)) (num 12))) (fourSiteError j)) :=
        hbt.andE₂.eqTrans (hb156.andE₂.eqTrans
          (add_congr hpr (add_congr hpre_zero.wk hbt.andE₁)).eqSymm)
      exact .andI herr_int (.andI hmul_int
        (.andI (.impI (.botE _ (hnr.wk.wk.impE Prf.hyp0)))
          (.andI (.impI (.andI ht_int.wk (zero_mod_q ht_int.wk))) (.andI heq1 heq2))))
  · let Δnr2 := ((neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j)) ::
        (fourSiteBalanced j ⋎ (neg (fourSiteRouted j) ⋏ neg (fourSiteBalanced j))) :: Γ)
    have hbt : Δnr2 ⊢[PRAAx] fourSiteError j ≐ natCode zero ⋏ fourSiteTarget j ≐ natCode zero :=
      hdv.andE₂.andE₂.andE₂.wk.wk.impE Prf.hyp0
    have hpr : Δnr2 ⊢[PRAAx] fourSitePrefactor j ≐ natCode zero :=
      hp.andE₂.andE₂.wk.wk.impE Prf.hyp0.andE₂
    have hed0 : Δnr2 ⊢[PRAAx] fourSiteEdge j ≐ zero := he.andE₂.wk.wk.impE Prf.hyp0.andE₁
    have hns5 : Δnr2 ⊢[PRAAx] neg (dvd (num 5) (fourSiteWeightSum j)) :=
      .impI (.orE (hdiv5.wk.wk.wk.andE₁.impE Prf.hyp0)
        (Prf.hyp1.wk.andE₁.impE Prf.hyp0) (Prf.hyp1.wk.andE₂.impE Prf.hyp0))
    have hF40 : Δnr2 ⊢[PRAAx] fourSiteF4 j ≐ natCode zero := by
      unfold fourSiteF4
      ipra_rw [select_zero _ zero (fourSiteMultinomial j) (eqb_of_ne hns5)] using [subst_unitWeight, subst_natCode]
      exact unitWeight_zero_num (num 25) h25_1.wk.wk
    have herr_int : Δnr2 ⊢[PRAAx] integral three (fourSiteError j) := by
      ipra_rw [hbt.andE₁] using [subst_integral]; exact nat_integral three zero prime_three
    have ht_int : Δnr2 ⊢[PRAAx] integral three (fourSiteTarget j) := by
      ipra_rw [hbt.andE₂] using [subst_integral]; exact nat_integral three zero prime_three
    have hmul_int : Δnr2 ⊢[PRAAx] integral three (multiply (natCode q) (fourSiteTarget j)) :=
      integral_multiply three _ _ prime_three (nat_integral three q prime_three) ht_int
    have heq1 : Δnr2 ⊢[PRAAx] multiply (natCode (num 12)) (fourSiteError j) ≐
        add (natCode (fourSiteEdge j)) (negative (fourSiteF4 j)) := by
      have h0 := (multiply_congr (.eqRefl (natCode (num 12))) hbt.andE₁).eqTrans (multiply_zero_right _)
      have h1 := (add_congr (.eqRefl (natCode zero)) neg_natCode_zero).eqTrans
        (add_zero_left_wf (Γ := Δnr2) (natCode zero) (normalize_well_formed _ _ (le_refl one)))
      exact h0.eqTrans (h1.eqSymm.eqTrans (add_congr (natCode_congr hed0) (negative_congr hF40)).eqSymm)
    have heq2 : Δnr2 ⊢[PRAAx] fourSiteTarget j ≐
        add (fourSitePrefactor j) (add (negative (unitWeight (natCode (fourSiteEdge j)) (num 12))) (fourSiteError j)) := by
      have hz12 : Δnr2 ⊢[PRAAx] negative (unitWeight (natCode (fourSiteEdge j)) (num 12)) ≐ natCode zero :=
        (negative_congr ((multiply_congr (natCode_congr hed0) (.eqRefl _)).eqTrans
          (unitWeight_zero_num (num 12) h12_1.wk.wk))).eqTrans neg_natCode_zero
      have hadd0 : Δnr2 ⊢[PRAAx] add (natCode zero) (natCode zero) ≐ natCode zero :=
        add_zero_left_wf (Γ := Δnr2) (natCode zero) (normalize_well_formed _ _ (le_refl one))
      have hrhs : Δnr2 ⊢[PRAAx] add (fourSitePrefactor j)
          (add (negative (unitWeight (natCode (fourSiteEdge j)) (num 12))) (fourSiteError j)) ≐ natCode zero :=
        (add_congr hpr ((add_congr hz12 hbt.andE₁).eqTrans hadd0)).eqTrans hadd0
      exact hbt.andE₂.eqTrans hrhs.eqSymm
    exact .andI herr_int (.andI hmul_int
      (.andI (.impI (.botE _ (Prf.hyp1.andE₁.impE Prf.hyp0)))
        (.andI (.impI (.andI ht_int.wk (zero_mod_q ht_int.wk))) (.andI heq1 heq2))))

end FourSiteWordClassification

/-! ## Section 3: Uniform `normalizedRead` Across All 35 Degree-4 Words and All 32 Coordinates -/

section FourSiteAll35NormalizedRead

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem routed_c_rem_c4374 (w_c a_c : PTm n)
    (hw_zero : Γ ⊢[PRAAx] rem w_c (pw three (num 8)) ≐ zero)
    (ha_routed : Γ ⊢[PRAAx] rem a_c (pw three (num 8)) ≐
      rem (pred (pw three (num 8)) * c2362) (pw three (num 8))) :
    let q := pw (three : PTm n) (num 8)
    Γ ⊢[PRAAx]
      rem (pw three four * (weight three (four + four) four zero * w_c +
        weight three (four + four) four one * a_c)) q ≐ c4374 := by
  intro q
  have h44 : Γ ⊢[PRAAx] (four : PTm n) + four ≐ num 8 := by apply deriveNat; ipra_simps; norm_num
  have hq_eq : Γ ⊢[PRAAx] pw (three : PTm n) (four + four) ≐ q := congrAp2 powF h44 (.eqRefl three)
  have posq : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_pw (Common.succ_pos two) (num 8)
  have pow3_4 : Γ ⊢[PRAAx] pw (three : PTm n) four ≐ num 81 :=
    (congrAp2 powF (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (four : PTm n) ≐ num 4)
      three_eq_num3).eqTrans (pw_numeral 3 4)
  have pow3_3 : Γ ⊢[PRAAx] pw (three : PTm n) three ≐ num 27 :=
    (congrAp2 powF three_eq_num3 three_eq_num3).eqTrans (pw_numeral 3 3)
  have h3_8_lt : Γ ⊢[PRAAx] lt (num 81 : PTm n) (num 81 * num 81) :=
    lt_of_lt_of_le (num_lt_of_lt 81 82 (by omega))
      (le_of_eq_add (by apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] (num 82 : PTm n) + (num 64 * num 100 + num 79) ≐ num 81 * num 81).eqSymm)
  have hw0 : Γ ⊢[PRAAx] weight three (four + four) four zero ≐ pw three four :=
    (weight_zero three (four + four) four prime_three).eqTrans
      ((congrAp2 remF (.eqRefl _) hq_eq).eqTrans
        (Division.div_mod_of_lt posq (lt_congr pow3_4.eqSymm four_site_3_pow_8.eqSymm h3_8_lt)).andE₂)
  have hw1 : Γ ⊢[PRAAx] weight three (four + four) four one ≐ pw three three :=
    (weight_one three (four + four) three prime_three).eqTrans
      ((congrAp2 remF (.eqRefl _) hq_eq).eqTrans
        (Division.div_mod_of_lt posq (lt_congr pow3_3.eqSymm four_site_3_pow_8.eqSymm
          (lt_of_lt_of_le (num_lt_of_lt 27 81 (by omega)) (le_of_lt h3_8_lt)))).andE₂)
  have h1836_lt : Γ ⊢[PRAAx] lt (c1836 : PTm n) q :=
    lt_congr (.eqRefl _) four_site_3_pow_8.eqSymm
      (le_of_eq_add (by unfold c1836; apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] succ (c1836 : PTm n) + (num 47 * num 100 + num 24) ≐ num 81 * num 81).eqSymm)
  have hw_part : Γ ⊢[PRAAx] rem (weight three (four + four) four zero * w_c) q ≐ rem zero q :=
    ((congrAp2 remF (congrMul hw0 (.eqRefl w_c)) (.eqRefl q)).eqTrans
      (rem_mul_congr_both posq (.eqRefl _)
        (hw_zero.eqTrans (Division.div_mod_of_lt posq (Common.one_le_of_pos posq)).andE₂.eqSymm))).eqTrans
      (congrAp2 remF (mul_zero _) (.eqRefl q))
  have hc := four_site_packed_1836_check (n := n) (Γ := Γ)
  have hz25 : Γ ⊢[PRAAx] scalarResidue three (num 8)
      (multiply (natCode (pw three three)) (negative (unitWeight (natCode one) (num 25)))) ≐
      rem (pw three three * (pred q * c2362)) q := by
    have h25_1 : Γ ⊢[PRAAx] le one (num 25 : PTm n) := OrderTactics.one_le_num (k := 25) (by omega)
    have hnd25 : Γ ⊢[PRAAx] neg (dvd (three : PTm n) (num 25)) :=
      not_dvd3_of_lt (b := num 8) (.orI₁ (by apply deriveNat; ipra_simps; norm_num))
    exact (prime_scaled_neg_unit_denom_residue three (num 8) three one (num 25) c2362
      prime_three h25_1 hnd25 four_site_inv25_mod_6561).andE₂.eqTrans
      (congrAp2 remF (congrMul (.eqRefl _) (congrMul (.eqRefl _) (Common.mul_one_right c2362))) (.eqRefl q))
  have h1836_eq : Γ ⊢[PRAAx] rem (pw three three * (pred q * c2362)) q ≐ c1836 :=
    hz25.eqSymm.eqTrans hc.andE₂.andE₁
  have ha_part : Γ ⊢[PRAAx] rem (weight three (four + four) four one * a_c) q ≐ rem c1836 q :=
    ((congrAp2 remF (congrMul hw1 (.eqRefl a_c)) (.eqRefl q)).eqTrans
      (rem_mul_congr_both posq (.eqRefl _) ha_routed)).eqTrans
      (h1836_eq.eqTrans (Division.div_mod_of_lt posq h1836_lt).andE₂.eqSymm)
  have hinner : Γ ⊢[PRAAx] rem (weight three (four + four) four zero * w_c +
      weight three (four + four) four one * a_c) q ≐ rem c1836 q :=
    (rem_add_congr posq hw_part ha_part).eqTrans (congrAp2 remF (zero_add c1836) (.eqRefl q))
  exact (rem_mul_congr_both posq (.eqRefl _) hinner).eqTrans hc.andE₂.andE₂.andE₁

private theorem nonrouted_c_rem_zero (w_c a_c : PTm n)
    (hinteg : Γ ⊢[PRAAx] dvd (pw three four) (pw three four * w_c + pw three three * a_c)) :
    let q := pw (three : PTm n) (num 8)
    Γ ⊢[PRAAx]
      rem (pw three four * (weight three (four + four) four zero * w_c +
        weight three (four + four) four one * a_c)) q ≐ zero := by
  intro q
  have h44 : Γ ⊢[PRAAx] (four : PTm n) + four ≐ num 8 := by apply deriveNat; ipra_simps; norm_num
  have hq_eq : Γ ⊢[PRAAx] pw (three : PTm n) (four + four) ≐ q := congrAp2 powF h44 (.eqRefl three)
  have posq : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_pw (Common.succ_pos two) (num 8)
  have pow3_4 : Γ ⊢[PRAAx] pw (three : PTm n) four ≐ num 81 :=
    (congrAp2 powF (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (four : PTm n) ≐ num 4)
      three_eq_num3).eqTrans (pw_numeral 3 4)
  have pow3_3 : Γ ⊢[PRAAx] pw (three : PTm n) three ≐ num 27 :=
    (congrAp2 powF three_eq_num3 three_eq_num3).eqTrans (pw_numeral 3 3)
  have h3_8_lt : Γ ⊢[PRAAx] lt (num 81 : PTm n) (num 81 * num 81) :=
    lt_of_lt_of_le (num_lt_of_lt 81 82 (by omega))
      (le_of_eq_add (by apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] (num 82 : PTm n) + (num 64 * num 100 + num 79) ≐ num 81 * num 81).eqSymm)
  have hw0 : Γ ⊢[PRAAx] weight three (four + four) four zero ≐ pw three four :=
    (weight_zero three (four + four) four prime_three).eqTrans
      ((congrAp2 remF (.eqRefl _) hq_eq).eqTrans
        (Division.div_mod_of_lt posq (lt_congr pow3_4.eqSymm four_site_3_pow_8.eqSymm h3_8_lt)).andE₂)
  have hw1 : Γ ⊢[PRAAx] weight three (four + four) four one ≐ pw three three :=
    (weight_one three (four + four) three prime_three).eqTrans
      ((congrAp2 remF (.eqRefl _) hq_eq).eqTrans
        (Division.div_mod_of_lt posq (lt_congr pow3_3.eqSymm four_site_3_pow_8.eqSymm
          (lt_of_lt_of_le (num_lt_of_lt 27 81 (by omega)) (le_of_lt h3_8_lt)))).andE₂)
  have hsum_mod : Γ ⊢[PRAAx] rem (weight three (four + four) four zero * w_c +
      weight three (four + four) four one * a_c) q ≐ rem (pw three four * w_c + pw three three * a_c) q :=
    congrAp2 remF (congrAdd (congrMul hw0 (.eqRefl w_c)) (congrMul hw1 (.eqRefl a_c))) (.eqRefl q)
  have hfac := eq_of_dvd' (Common.pos_pw (Common.succ_pos two) four) hinteg
  have hq_mul : Γ ⊢[PRAAx] pw three four * (pw three four * w_c + pw three three * a_c) ≐
      q * quo (pw three four * w_c + pw three three * a_c) (pw three four) :=
    (congrMul (.eqRefl _) hfac).eqTrans
      ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul ((pw_add three four four).eqSymm.eqTrans hq_eq) (.eqRefl _)))
  exact (rem_mul_congr_both posq (.eqRefl _) hsum_mod).eqTrans
    (dvd_congr hq_mul.eqSymm (dvd_mul' posq _ (dvd_self' posq)))

/-- Uniform `WordRead.normalizedRead` realization in the four-site tower `Φ₅(Y)^8 - 3 U₀` at
`p = 3, k = 8, D = 8, d = 4, L = 4, F = 32` for **every** valid degree-4 word `j` (all 35 words)
and **every** coordinate `l`. -/
theorem four_site_all35_normalized_read_p3_H5 [Coefficients] [ModularCoefficients] [MonicCoefficients]
    [CoordinateCoefficients]
    (R S X U V W_d A a w_c a_c m j l : PTm n)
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
    (hrouted : Γ ⊢[PRAAx] fourSiteRouted j ⟶
      rem w_c (pw three (num 8)) ≐ zero ⋏
      rem a_c (pw three (num 8)) ≐ rem (pred (pw three (num 8)) * c2362) (pw three (num 8)))
    (hnonrouted : Γ ⊢[PRAAx] neg (fourSiteRouted j) ⟶
      dvd (pw three four) (pw three four * w_c + pw three three * a_c)) :
    let q := pw three (num 8)
    let N := wordLength four four
    let W_jet := jetAdd q (num 32) N (jetUnit q (num 32) R S N) W_d
    let E_jet := jetExponential three (num 8) (num 32) R S X four N A m
    let Y := jetMul q (num 32) R S N W_jet E_jet
    Γ ⊢[PRAAx]
      integral three (multiply (natCode q) (fourSiteTarget j)) ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y j l ≐
        entry (clearedScalar three four (num 32) R S (fourSiteTarget j)) l ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y j zero ≐
        select (fourSiteEdge j) zero c4374 := by
  intro q N W_jet E_jet Y
  have h44 : Γ ⊢[PRAAx] (four : PTm n) + four ≐ num 8 := by apply deriveNat; ipra_simps; norm_num
  have hq_eq : Γ ⊢[PRAAx] pw (three : PTm n) (four + four) ≐ q := congrAp2 powF h44 (.eqRefl three)
  have hR' : Γ ⊢[PRAAx] lt R (pw (pw three (four + four)) (num 32)) :=
    lt_congr (.eqRefl R) (congrAp2 powF (.eqRefl _) hq_eq.eqSymm) hR
  have root' : Γ ⊢[PRAAx] coeffPower (pw three (four + four)) (num 32) R S X (num 8) ≐
      coeffScale (pw three (four + four)) (num 32) three U := by
    ipra_rw [hq_eq] using [subst_coeffPower, subst_coeffScale]; exact root
  have inv' : Γ ⊢[PRAAx] coeffMul (pw three (four + four)) (num 32) R S U V ≐
      coeffUnit (pw three (four + four)) (num 32) R S := by
    ipra_rw [hq_eq] using [subst_coeffMul, subst_coeffUnit]; exact inv
  have hWd' : Γ ⊢[PRAAx] jetVanish (pw three (four + four)) (num 32) N W_d
      (wordBlock four four * four) := by
    ipra_rw [hq_eq] using [subst_jetVanish]; exact hWd
  have hA' : Γ ⊢[PRAAx] jetVanish (pw three (four + four)) (num 32) N A a := by
    ipra_rw [hq_eq] using [subst_jetVanish]; exact hA
  have hw_entry' : Γ ⊢[PRAAx] entry W_d (wordIndex four four j four) ≐
      coeffScale (pw three (four + four)) (num 32) w_c
        (coeffPower (pw three (four + four)) (num 32) R S X four) := by
    ipra_rw [hq_eq] using [subst_coeffScale, subst_coeffPower]; exact hw_entry
  have ha_entry' : Γ ⊢[PRAAx] entry A (wordIndex four four j four) ≐
      coeffScale (pw three (four + four)) (num 32) a_c
        (coeffUnit (pw three (four + four)) (num 32) R S) := by
    ipra_rw [hq_eq] using [subst_coeffScale, subst_coeffUnit]; exact ha_entry
  have h1 := first_block_normalized_read_scalar three (num 8) four four (num 32) R S X U V W_d A a
    w_c a_c m j l prime_three (Common.one_le_succ three) (by ipra_ring)
    (OrderTactics.one_le_num (k := 8) (by omega)) (OrderTactics.one_le_num (k := 32) (by omega))
    hm hR' root' inv' hw hWd' hA' ha_block ha_two hw_entry' ha_entry'
  have h0' := first_block_normalized_read_scalar three (num 8) four four (num 32) R S X U V W_d A a
    w_c a_c m j zero prime_three (Common.one_le_succ three) (by ipra_ring)
    (OrderTactics.one_le_num (k := 8) (by omega)) (OrderTactics.one_le_num (k := 32) (by omega))
    hm hR' root' inv' hw hWd' hA' ha_block ha_two hw_entry' ha_entry'
  have hY_eq : Γ ⊢[PRAAx] jetMul (pw three (four + four)) (num 32) R S N
      (jetAdd (pw three (four + four)) (num 32) N (jetUnit (pw three (four + four)) (num 32) R S N) W_d)
      (jetExponential three (four + four) (num 32) R S X four N A m) ≐ Y := by
    ipra_rw [hq_eq, h44] using [subst_jetMul, subst_jetAdd, subst_jetUnit, subst_jetExponential]
  let q' := pw (three : PTm n) (four + four)
  let c := pw three four * (weight three (four + four) four zero * w_c +
    weight three (four + four) four one * a_c)
  have hread_l : Γ ⊢[PRAAx]
      WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y j l ≐
      entry (coeffScale q' (num 32) c (coeffUnit q' (num 32) R S)) l :=
    (WordRead.normalized_read_congr three (num 8) four four (num 32) R S X V _ Y j l hY_eq).eqSymm.eqTrans
      h1.andE₁
  have hread_0 : Γ ⊢[PRAAx]
      WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y j zero ≐ rem c q' :=
    (WordRead.normalized_read_congr three (num 8) four four (num 32) R S X V _ Y j zero hY_eq).eqSymm.eqTrans
      h0'.andE₂
  have posq : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_pw (Common.succ_pos two) (num 8)
  have posq' : Γ ⊢[PRAAx] q' ≐ succ (pred q') := Common.pos_pw (Common.succ_pos two) (four + four)
  have hq1' : Γ ⊢[PRAAx] le one q' := Common.one_le_of_pos posq'
  have hid := four_site_all35_error_and_target_identities j hw
  have he := fourSiteEdge_cases (Γ := Γ) j
  have hc4374_lt : Γ ⊢[PRAAx] lt (c4374 : PTm n) q := by
    have hl : Γ ⊢[PRAAx] (c4374 : PTm n) ≐ (two * num 27) * num 81 :=
      (congrMul (.eqRefl two) four_site_3_pow_7).eqTrans (mul_assoc _ _ _).eqSymm
    have h54 : Γ ⊢[PRAAx] lt ((two : PTm n) * num 27) (num 81) :=
      lt_congr (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (two : PTm n) * num 27 ≐ num 54).eqSymm
        (.eqRefl _) (num_lt_of_lt 54 81 (by omega))
    exact lt_congr hl.eqSymm four_site_3_pow_8.eqSymm
      (Order.mul_lt_mul_right (OrderTactics.one_le_num (k := 81) (by omega)) h54)
  have hrt_or_nr : Γ ⊢[PRAAx] fourSiteRouted j ⋎ neg (fourSiteRouted j) :=
    .orE (split_four_site_cases j) (.orI₁ Prf.hyp0)
      (.orE Prf.hyp0 (.orI₂ (routed_not_balanced' Prf.hyp0)) (.orI₂ Prf.hyp0.andE₁))
  refine .andI hid.andE₂.andE₁ (.orE hrt_or_nr ?_ ?_)
  · let Δrt := (fourSiteRouted j :: Γ)
    have hrc : Δrt ⊢[PRAAx] rem w_c (pw three (num 8)) ≐ zero ⋏
        rem a_c (pw three (num 8)) ≐ rem (pred (pw three (num 8)) * c2362) (pw three (num 8)) :=
      hrouted.wk.impE Prf.hyp0
    have hcrem : Δrt ⊢[PRAAx] rem c q ≐ c4374 := routed_c_rem_c4374 w_c a_c hrc.andE₁ hrc.andE₂
    have hsr : Δrt ⊢[PRAAx]
        scalarResidue three (four + four) (multiply (natCode q') (fourSiteTarget j)) ≐ c4374 := by
      have ht : Δrt ⊢[PRAAx]
          scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j)) ≐ c4374 :=
        hid.wk.andE₂.andE₂.andE₁.impE Prf.hyp0
      have heq_sr : Δrt ⊢[PRAAx]
          scalarResidue three (four + four) (multiply (natCode q') (fourSiteTarget j)) ≐
          scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j)) := by
        ipra_rw [h44.wk, hq_eq.wk] using [subst_scalarResidue, subst_natCode]
      exact heq_sr.eqTrans ht
    have hsc_rem : Δrt ⊢[PRAAx]
        rem c q' ≐ rem (scalarResidue three (four + four) (multiply (natCode q') (fourSiteTarget j))) q' :=
      ((congrAp2 remF (.eqRefl c) hq_eq.wk).eqTrans hcrem).eqTrans
        (((Division.div_mod_of_lt posq.wk hc4374_lt.wk).andE₂.eqSymm).eqTrans
          (congrAp2 remF hsr.eqSymm hq_eq.wk.eqSymm))
    have hvec := coeff_scale_residue q' (num 32) c
      (scalarResidue three (four + four) (multiply (natCode q') (fourSiteTarget j)))
      (coeffUnit q' (num 32) R S) hq1'.wk hsc_rem
    have hed1 : Δrt ⊢[PRAAx] fourSiteEdge j ≐ one := he.wk.andE₁.impE Prf.hyp0
    exact .andI (hread_l.wk.eqTrans (entry_congr hvec (.eqRefl l)))
      (hread_0.wk.eqTrans ((congrAp2 remF (.eqRefl c) hq_eq.wk).eqTrans
        (hcrem.eqTrans (select_one _ _ _ hed1).eqSymm)))
  · let Δnr := (neg (fourSiteRouted j) :: Γ)
    have hnr : Δnr ⊢[PRAAx] dvd (pw three four) (pw three four * w_c + pw three three * a_c) :=
      hnonrouted.wk.impE Prf.hyp0
    have hcrem : Δnr ⊢[PRAAx] rem c q ≐ zero := nonrouted_c_rem_zero w_c a_c hnr
    have hsr : Δnr ⊢[PRAAx]
        scalarResidue three (four + four) (multiply (natCode q') (fourSiteTarget j)) ≐ zero := by
      have ht : Δnr ⊢[PRAAx]
          scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j)) ≐ zero :=
        (hid.wk.andE₂.andE₂.andE₂.andE₁.impE Prf.hyp0).andE₂
      have heq_sr : Δnr ⊢[PRAAx]
          scalarResidue three (four + four) (multiply (natCode q') (fourSiteTarget j)) ≐
          scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j)) := by
        ipra_rw [h44.wk, hq_eq.wk] using [subst_scalarResidue, subst_natCode]
      exact heq_sr.eqTrans ht
    have hsc_rem : Δnr ⊢[PRAAx]
        rem c q' ≐ rem (scalarResidue three (four + four) (multiply (natCode q') (fourSiteTarget j))) q' :=
      ((congrAp2 remF (.eqRefl c) hq_eq.wk).eqTrans hcrem).eqTrans
        ((rem_zero q').eqSymm.eqTrans (congrAp2 remF hsr.eqSymm (.eqRefl q')))
    have hvec := coeff_scale_residue q' (num 32) c
      (scalarResidue three (four + four) (multiply (natCode q') (fourSiteTarget j)))
      (coeffUnit q' (num 32) R S) hq1'.wk hsc_rem
    have hed0 : Δnr ⊢[PRAAx] fourSiteEdge j ≐ zero := he.wk.andE₂.impE Prf.hyp0
    exact .andI (hread_l.wk.eqTrans (entry_congr hvec (.eqRefl l)))
      (hread_0.wk.eqTrans ((congrAp2 remF (.eqRefl c) hq_eq.wk).eqTrans
        (hcrem.eqTrans (select_zero _ _ _ hed0).eqSymm)))
where
  routed_not_balanced' {Δ : List (Fm PTm n)} {j : PTm n} (hb : Δ ⊢[PRAAx] fourSiteBalanced j) :
      Δ ⊢[PRAAx] neg (fourSiteRouted j) :=
    .impI ((routed_not_balanced Prf.hyp0).impE hb.wk)

end FourSiteAll35NormalizedRead

#print axioms subst_c140
#print axioms subst_c156
#print axioms subst_c252
#print axioms subst_c400
#print axioms subst_c2576
#print axioms subst_c2640
#print axioms subst_c2900
#print axioms cube_rem_three
#print axioms subst_fourCyclePartner
#print axioms four_cycle_partner_1_2
#print axioms four_cycle_partner_2_1
#print axioms scalar_four_cell_body_at
#print axioms subst_scalarFourCell
#print axioms scalar_four_cell_symm
#print axioms scalar_no_four_cycle
#print axioms subst_d5
#print axioms subst_fourSiteWeightSum
#print axioms subst_fourSiteMultinomial
#print axioms subst_fourSiteEdge
#print axioms subst_fourSitePrefactor
#print axioms subst_fourSiteF4
#print axioms subst_fourSiteError
#print axioms subst_fourSiteTarget
#print axioms four_site_base5_reconstruct
#print axioms four_site_word_iff_digits
#print axioms four_site_routed_words_valid
#print axioms four_site_balanced_words_valid
#print axioms four_site_div5_iff
#print axioms four_site_multinomial_mod3
#print axioms four_site_all35_error_and_target_identities
#print axioms four_site_all35_normalized_read_p3_H5

end LeanProofs.IPRA.Algebra.FiniteSeries

