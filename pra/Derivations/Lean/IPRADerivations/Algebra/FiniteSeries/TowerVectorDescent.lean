import IPRADerivations.Algebra.FiniteAlgebra.VectorValuationDescent
import IPRADerivations.Algebra.FiniteSeries.RootPowerBlocks
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.TowerSourceOriginalPacket
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeight
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrecisionGain
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalFractions
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianDescentClockArithmetic

/-!
# Vector descent in prime-power finite series (`Proposition lm:prop:descent`)

Formalizes `rh_carry.tex` §2.2 outside `GRH/` using direct natural scaling:

- Descent exponents `H_i = (D - 1) d + (p + 1) i`, `k_i = ⌈H_i / D⌉`, and
  remainders `r_i = H_i + D - 1 - D k_i` (`descentHeight`, `descentOrder`,
  `descentRemainder`, `descent_exponent_split`, `descent_remainder_lt`,
  `descent_order_ge_double`).
- Root weight congruence `expWeight_i * p^{k_i} ≡ p^d * naturalWeight_i (mod p^{2d})`
  proved directly via `RationalNaturalFractions.scale_fraction` and
  `PrecisionGain.allowance_precision` (`exp_ratio_balance`, `descent_root_weight`).
- Block splitting `X^{D-1+H_i} = p^{k_i} U^{k_i} X^{r_i}` and ordered-term scalar
  factor reduction (`descent_root_power_split`, `descent_term_factor`).
- Assembly of vector cleared descent, `X^{D-1}`/`X V` valuation descent (`k ↦ k - 1`),
  and lossless integral dot factorization (`tower_vector_descent_cleared`,
  `tower_vector_descent_floor`, `tower_vector_descent_lossless`).
- Concrete `p = 3, D = 8, d = 4` non-scalar regression (`descent_params_p3_D8_d4_i2`,
  `four_site_half_precision_descent_p3_H5`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four prime_three)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add multiply select subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_multiply)
open RationalIntegerNormalization (normalize positive_form subst_normalize)
open RationalNormalForm (wellFormed subst_wellFormed)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalPrimeSumFloor (atLeast)
open RationalPrimeDivisibility (agreesAt residueEquation half_precision_cleared_descent
  residue_equation_of_scaled_congruence allowance_precision sDivisible_congr_exp
  reverse_agreement multiply_natural residues q_agree_embed agree_chain agree_congr
  scalar_residue)
open ExponentialScalar (divisor divisor_positive expRatio subst_expRatio exp_ratio_integral
  weight subst_weight)
open RationalNaturalFractions (scale_fraction)
open GaussianDescentClockArithmetic (ceiling ceiling_lower ceiling_upper subst_ceiling)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (vectorAtLeast clearedTable rationalCoordinate
  rationalProduct rationalScale rationalDot rationalVectorSum weightedVectorSummand
  rational_dot_at vector_valuation_descent vector_valuation_descent_succ
  linear_combination_vector_descent lossless_factor_valuation cleared_vector_twist_descent)
open Coefficients
open ModularCoefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Descent exponent arithmetic (`rh_carry.tex` L42–45) -/

/-- Ordered-term height `H_i = (D - 1) d + (p + 1) i`. -/
def descentHeight (p D d i : PTm n) : PTm n :=
  monus D one * d + succ p * i

/-- Root power block count `k_i = ⌈H_i / D⌉`. -/
def descentOrder (p D d i : PTm n) : PTm n :=
  ceiling (descentHeight p D d i) D

/-- Root remainder exponent `r_i = (H_i + (D - 1)) - D k_i`. -/
def descentRemainder (p D d i : PTm n) : PTm n :=
  monus (descentHeight p D d i + pred D) (D * descentOrder p D d i)

ipra_subst descentHeight
ipra_subst descentOrder [subst_ceiling, subst_descentHeight]
ipra_subst descentRemainder [subst_descentOrder, subst_descentHeight]

/-- Exact additive split `D k_i + r_i = H_i + (D - 1)` when `D ≥ 1`. -/
theorem descent_exponent_split (p D d i : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] D * descentOrder p D d i + descentRemainder p D d i ≐
      descentHeight p D d i + pred D :=
  (eq_add_of_le (ceiling_upper (descentHeight p D d i) D hD)).eqSymm

/-- Strict remainder bound `r_i < D` when `D ≥ 1`. -/
theorem descent_remainder_lt (p D d i : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (descentRemainder p D d i) D := by
  have h1 := descent_exponent_split p D d i hD
  have h2 := ceiling_lower (descentHeight p D d i) D hD
  have h3 := positive_form hD
  have hle_sum : Γ ⊢[PRAAx] le (descentRemainder p D d i + D * descentOrder p D d i)
      (pred D + D * descentOrder p D d i) :=
    le_congr ((add_comm (descentRemainder p D d i) _).eqTrans h1).eqSymm
      (add_comm (D * descentOrder p D d i) (pred D))
      (add_le_add_right (pred D) h2)
  have hpred : Γ ⊢[PRAAx] le (descentRemainder p D d i) (pred D) :=
    le_of_add_le_add_right hle_sum
  exact le_congr (.eqRefl _) h3.eqSymm (Common.succ_le_succ hpred)

/-- Lower bound `2i ≤ k_i` when `2 ≤ p`, `1 ≤ D`, and `2i ≤ d`. -/
theorem descent_order_ge_double (p D d i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] le (i + i) d) :
    Γ ⊢[PRAAx] le (i + i) (descentOrder p D d i) := by
  have hceil := ceiling_lower (descentHeight p D d i) D hD
  have hmon1 : Γ ⊢[PRAAx] le (monus D one * (i + i)) (monus D one * d) :=
    mul_le_mul_left (monus D one) hi
  have hmon2 : Γ ⊢[PRAAx] le (two * i) (succ p * i) :=
    mul_le_mul_right i (le_trans hp (le_succ_self p))
  have hd_eq : Γ ⊢[PRAAx] D ≐ one + monus D one := eq_add_of_le hD
  have hDmul : Γ ⊢[PRAAx] D * (i + i) ≐ monus D one * (i + i) + two * i := by
    have ht1 : Γ ⊢[PRAAx] D * (i + i) ≐ (one + monus D one) * (i + i) :=
      congrMul hd_eq (.eqRefl _)
    refine ht1.eqTrans ?_
    ipra_ring
  have hmain : Γ ⊢[PRAAx] le (D * (i + i)) (D * descentOrder p D d i) :=
    le_trans (le_congr hDmul.eqSymm (.eqRefl _) (Common.add_le_add hmon1 hmon2)) hceil
  ipra_cases (lt_or_le (descentOrder p D d i) (i + i)) as [hlt, hge] with [hD, hmain]
  · let Δ := lt (descentOrder p D d i) (i + i) :: Γ
    have hstep := mul_le_mul_left D hlt
    have hsucc : Δ ⊢[PRAAx] D * succ (descentOrder p D d i) ≐ D * descentOrder p D d i + D :=
      mul_succ D (descentOrder p D d i)
    have hbad : Δ ⊢[PRAAx] le (D * descentOrder p D d i + D) (D * descentOrder p D d i) :=
      le_trans (le_congr hsucc (.eqRefl _) hstep) hmain
    have hone_s : Δ ⊢[PRAAx] D * descentOrder p D d i + one ≐ succ (D * descentOrder p D d i) := by
      have h1 : (one : PTm n) = succ zero := rfl
      rw [h1]
      exact (add_succ _ zero).eqTrans (congrSucc (add_zero _))
    have hlt_bad : Δ ⊢[PRAAx] lt (D * descentOrder p D d i) (D * descentOrder p D d i) :=
      le_trans (le_congr hone_s (.eqRefl _) (add_le_add_left (D * descentOrder p D d i) hD)) hbad
    exact lt_irrefl _ _ hlt_bad
  · exact hge

/-! ## Exponential-to-natural root weight congruence -/

/-- Uncorrected exponential weight `expWeight_i` modulo `p^{2d}` at order `i`. -/
def descentExpWeight (p d i : PTm n) : PTm n :=
  weight p (d + d) d i

/-- Natural weight `naturalWeight_i` modulo `p^d` at order `i`. -/
def descentNaturalWeight (p D d i : PTm n) : PTm n :=
  weight p d (descentOrder p D d i) i

ipra_subst descentExpWeight [subst_weight]
ipra_subst descentNaturalWeight [subst_weight, subst_descentOrder]

/-- Exact rational equality `p^{k_i} * expRatio(p, d, i) = p^d * expRatio(p, k_i, i)`
proved directly from `scale_fraction`. -/
theorem exp_ratio_balance (p D d i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (natCode (pw p (descentOrder p D d i))) (expRatio p d i) ≐
      multiply (natCode (pw p d)) (expRatio p (descentOrder p D d i) i) := by
  have hdiv := divisor_positive p i hp
  have hs1 := (scale_fraction (pw p (descentOrder p D d i)) (pw p d * one) (divisor p i) hdiv).eqSymm
  have hs2 := (scale_fraction (pw p d) (pw p (descentOrder p D d i) * one) (divisor p i) hdiv).eqSymm
  have heq : Γ ⊢[PRAAx] pw p (descentOrder p D d i) * (pw p d * one) ≐
      pw p d * (pw p (descentOrder p D d i) * one) := by
    ipra_ring
  have hnorm : Γ ⊢[PRAAx] normalize (ZT.ofNat (pw p (descentOrder p D d i) * (pw p d * one)))
      (divisor p i) ≐
      normalize (ZT.ofNat (pw p d * (pw p (descentOrder p D d i) * one))) (divisor p i) := by
    ipra_rw [heq] using [subst_normalize, ZT.subst_ofNat]
  exact hs1.eqTrans (hnorm.eqTrans hs2.eqSymm)

/-- Modulo-`p^{2d}` congruence `expWeight_i * p^{k_i} ≡ p^d * naturalWeight_i (mod p^{2d})`
from `rh_carry.tex` L47–48. -/
theorem descent_root_weight (p D d i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] le (i + i) d) :
    Γ ⊢[PRAAx] rem (descentExpWeight p d i * pw p (descentOrder p D d i)) (pw p (d + d)) ≐
      rem (pw p d * descentNaturalWeight p D d i) (pw p (d + d)) := by
  have hk_ge := descent_order_ge_double p D d i hp.andE₁ hD hi
  have hleft := multiply_natural (pw p (descentOrder p D d i)) hp
    (scalar_residue p (d + d) (expRatio p d i) hp (exp_ratio_integral p d i hp hi))
  have hleft' := agree_congr
    ((multiply_commutative _ _).eqTrans (exp_ratio_balance p D d i hp)) (.eqRefl _) hleft
  have hright := scalar_residue p d (expRatio p (descentOrder p D d i) i) hp
    (exp_ratio_integral p (descentOrder p D d i) i hp hk_ge)
  have hhigh := allowance_precision p (d + d) d _ _ hp
    (sDivisible_congr_exp p _ (add_monus d d).eqSymm hright)
  have hhigh' := agree_congr (.eqRefl _) (natCode_multiply _ _) hhigh
  exact residues hp (q_agree_embed hp (agree_chain hp (reverse_agreement hp hleft') hhigh'))

/-! ## Root power block and ordered-term scalar reduction -/

section RootBlocks

variable [Coefficients]

/-- Block decomposition `X^{D - 1 + H_i} = p^{k_i} · X^{r_i} U^{k_i}` (`rh_carry.tex` L45). -/
theorem descent_root_power_split (q F R S p D d i X U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) :
    Γ ⊢[PRAAx] coeffPower q F R S X (pred D + descentHeight p D d i) ≐
      coeffScale q F (pw p (descentOrder p D d i))
        (parameterPart q F R S X U (descentOrder p D d i) (descentRemainder p D d i)) := by
  have hsplit : Γ ⊢[PRAAx] pred D + descentHeight p D d i ≐
      D * descentOrder p D d i + descentRemainder p D d i :=
    (add_comm (pred D) (descentHeight p D d i)).eqTrans (descent_exponent_split p D d i hD).eqSymm
  exact coeff_power_split q F R S p D (pred D + descentHeight p D d i) X U
    (descentOrder p D d i) (descentRemainder p D d i) hq hF hR hsplit root

/-- Ordered-term scalar reduction (`rh_carry.tex` L47–53): scaling `X^{D - 1 + H_i}`
by `descentExpWeight p d i` modulo `q = p^{2d}` equals scaling `X^{r_i} U^{k_i}`
by `p^d · descentNaturalWeight p D d i`. -/
theorem descent_term_factor (F R S p D d i X U : PTm n) [ModularCoefficients]
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d + d)) F))
    (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] le (i + i) d)
    (root : Γ ⊢[PRAAx] coeffPower (pw p (d + d)) F R S X D ≐ coeffScale (pw p (d + d)) F p U) :
    let q := pw p (d + d)
    Γ ⊢[PRAAx] coeffScale q F (descentExpWeight p d i)
        (coeffPower q F R S X (pred D + descentHeight p D d i)) ≐
      coeffScale q F (pw p d * descentNaturalWeight p D d i)
        (parameterPart q F R S X U (descentOrder p D d i) (descentRemainder p D d i)) := by
  intro q
  have hq2 : Γ ⊢[PRAAx] le two q :=
    le_trans hp.andE₁ (le_congr (pw_one p) (.eqRefl _)
      (pw_le_pw_exp (le_trans Common.one_le_two hp.andE₁) (le_trans hd (le_add_right d d))))
  have hq1 : Γ ⊢[PRAAx] le one q := le_trans Common.one_le_two hq2
  have hblk := descent_root_power_split q F R S p D d i X U hq2 hF hR hD root
  have hw := descent_root_weight p D d i hp hD hi
  refine (scalar_right_congr q F (descentExpWeight p d i) hblk).eqTrans ?_
  refine (scale_mul q F (descentExpWeight p d i) (pw p (descentOrder p D d i)) _ hq1).eqTrans ?_
  refine (coeff_scale_rem q F _ _ hq1).eqTrans ?_
  have hrw : Γ ⊢[PRAAx] coeffScale q F
        (rem (descentExpWeight p d i * pw p (descentOrder p D d i)) q)
        (parameterPart q F R S X U (descentOrder p D d i) (descentRemainder p D d i)) ≐
      coeffScale q F (rem (pw p d * descentNaturalWeight p D d i) q)
        (parameterPart q F R S X U (descentOrder p D d i) (descentRemainder p D d i)) := by
    ipra_rw [hw] using [subst_coeffScale]
  exact hrw.eqTrans (coeff_scale_rem q F _ _ hq1).eqSymm

end RootBlocks

/-! ## Proposition `lm:prop:descent` assembly (`rh_carry.tex` L32–61) -/

/-- Cleared congruence descent (`rh_carry.tex` L55–56): if the `X^{D-1}`-multiplied
vector `G' = Xpow · G` satisfies the modulo-`p^{2d}` congruence with natural
right-hand side `Z` and `Z_l ≡ p^d W_l (mod p^{2d})`, then `p^d G'` is `p`-integral
coordinatewise and satisfies `clearedTable p d (pw p d) m G' W`. -/
theorem tower_vector_descent_cleared (p d T m Xpow G Z W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] clearedTable p (d + d) (pw p (d + d)) m
      (rationalProduct T m Xpow G) Z)
    (hrem : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rem (entry (Syn.shift Z) (var 0)) (pw (Syn.shift p) (Syn.shift d + Syn.shift d)) ≐
        rem (pw (Syn.shift p) (Syn.shift d) * entry (Syn.shift W) (var 0))
          (pw (Syn.shift p) (Syn.shift d + Syn.shift d)))) :
    Γ ⊢[PRAAx] coefficients p (rationalScale m (natCode (pw p d)) (rationalProduct T m Xpow G)) m ⋏
      clearedTable p d (pw p d) m (rationalProduct T m Xpow G) W :=
  cleared_vector_twist_descent p d m (rationalProduct T m Xpow G) Z W hp hg hrem

/-- Full vector-descent valuation step (`rh_carry.tex` L37 & L56):
if every weighted coordinate summand `c(i, x) * (T · X^{D-1} · G(i, x))_l` has
valuation `≥ k`, `X V` is `p`-integral, and `(X V) · (X^{D-1} · L(G)) = p · L(G)`
coordinatewise, then `v_p(L(G)_l) ≥ k - 1` for every `l < m`. -/
theorem tower_vector_descent_floor (p : PTm n) (c G : PTm 2) (T m Xpow XV N x : PTm n)
    (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hXV : Γ ⊢[PRAAx] coefficients p XV m)
    (hcoords : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        atLeast (Syn.shift (Syn.shift p)) ⟨Syn.shift (Syn.shift k.pos), Syn.shift (Syn.shift k.neg)⟩
          (multiply (inst2 c (var 0) (Syn.shift (Syn.shift x)))
            (rationalCoordinate (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift m))
              (Syn.shift (Syn.shift Xpow)) (inst2 G (var 0) (Syn.shift (Syn.shift x))) (var 1))))))
    (hrel : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift (rationalProduct T m XV
        (rationalProduct T m Xpow (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x)))))
        (var 0) ≐
        multiply (natCode (Syn.shift p))
          (entry (Syn.shift (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x)))
            (var 0)))) :
    Γ ⊢[PRAAx] vectorAtLeast p (k - ZT.ofNat one) m
      (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x)) :=
  vector_valuation_descent p T m Xpow XV
    (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x)) k hp hXV hrel
    (linear_combination_vector_descent p c G T m Xpow N x k hp hcoords)

/-- Natural-exponent version of `tower_vector_descent_floor`:
`v_p(X^{D-1} · L(G)) ≥ j + 1 ⊢ v_p(L(G)) ≥ j`. -/
theorem tower_vector_descent_floor_succ (p : PTm n) (c G : PTm 2) (T m Xpow XV N x j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hXV : Γ ⊢[PRAAx] coefficients p XV m)
    (hcoords : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        atLeast (Syn.shift (Syn.shift p))
          ⟨Syn.shift (Syn.shift (succ j)), Syn.shift (Syn.shift zero)⟩
          (multiply (inst2 c (var 0) (Syn.shift (Syn.shift x)))
            (rationalCoordinate (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift m))
              (Syn.shift (Syn.shift Xpow)) (inst2 G (var 0) (Syn.shift (Syn.shift x))) (var 1))))))
    (hrel : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift (rationalProduct T m XV
        (rationalProduct T m Xpow (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x)))))
        (var 0) ≐
        multiply (natCode (Syn.shift p))
          (entry (Syn.shift (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x)))
            (var 0)))) :
    Γ ⊢[PRAAx] vectorAtLeast p (ZT.ofNat j) m
      (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x)) :=
  vector_valuation_descent_succ p T m Xpow XV
    (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x)) j hp hXV hrel
    (linear_combination_vector_descent p c G T m Xpow N x (ZT.ofNat (succ j)) hp hcoords)

/-- Lossless output factorization (`rh_carry.tex` L61):
if the scalar output is `rationalDot m M (rationalProduct T m Xpow L_G)` for a
`p`-integral linear functional `M`, then `v_p(X^{D-1} · L(G)) ≥ k` transfers directly
to the scalar output without losing 1 unit of valuation. -/
theorem tower_vector_descent_lossless (p : PTm n) (c G : PTm 2) (T m Xpow M N x : PTm n)
    (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] coefficients p M m)
    (hcoords : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        atLeast (Syn.shift (Syn.shift p)) ⟨Syn.shift (Syn.shift k.pos), Syn.shift (Syn.shift k.neg)⟩
          (multiply (inst2 c (var 0) (Syn.shift (Syn.shift x)))
            (rationalCoordinate (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift m))
              (Syn.shift (Syn.shift Xpow)) (inst2 G (var 0) (Syn.shift (Syn.shift x))) (var 1)))))) :
    Γ ⊢[PRAAx] atLeast p k
      (rationalDot m M
        (rationalProduct T m Xpow (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x)))) :=
  lossless_factor_valuation p m M
    (rationalProduct T m Xpow (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x))) k
    hp hM (linear_combination_vector_descent p c G T m Xpow N x k hp hcoords)

/-! ## Concrete `p = 3, D = 8, d = 4` non-scalar regression (`rh_order.tex` L160–165) -/

/-- Exact `i = 2` parameter check for `p = 3, D = 8, d = 4`:
`H_2 = 7·4 + 4·2 = 36`, `k_2 = ⌈36/8⌉ = 5`, `r_2 = 36 + 7 - 40 = 3`. -/
theorem descent_params_p3_D8_d4_i2 :
    Γ ⊢[PRAAx] descentHeight three (num 8) four two ≐ num 36 ⋏
      descentOrder three (num 8) four two ≐ num 5 ⋏
      descentRemainder three (num 8) four two ≐ three := by
  have h8_split : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ num 7 + one := by
    apply deriveNat; ipra_simps; norm_num
  have hm7 : Γ ⊢[PRAAx] monus (num 8 : PTm n) one ≐ num 7 :=
    (congrMonus h8_split (.eqRefl _)).eqTrans (add_monus (num 7) one)
  have hH : Γ ⊢[PRAAx] descentHeight (three : PTm n) (num 8) four two ≐ num 36 := by
    unfold descentHeight
    refine (congrAdd (congrMul hm7 (.eqRefl _)) (.eqRefl _)).eqTrans ?_
    apply deriveNat
    ipra_simps
    norm_num
  have hp8 : Γ ⊢[PRAAx] pred (num 8 : PTm n) ≐ num 7 :=
    (congrPred (by apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] (num 8 : PTm n) ≐ succ (num 7))).eqTrans (pred_succ (num 7))
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) :=
    OrderTactics.num_le_num (a := 1) (b := 8) (by omega)
  have hsplit := descent_exponent_split (three : PTm n) (num 8) four two h8
  have hlo := ceiling_lower (descentHeight (three : PTm n) (num 8) four two) (num 8) h8
  have hup := ceiling_upper (descentHeight (three : PTm n) (num 8) four two) (num 8) h8
  have h36 : Γ ⊢[PRAAx] le (num 36 : PTm n) (num 8 * descentOrder three (num 8) four two) :=
    le_congr hH (.eqRefl _) hlo
  have h36_7 : Γ ⊢[PRAAx] descentHeight (three : PTm n) (num 8) four two + pred (num 8) ≐ num 43 :=
    (congrAdd hH hp8).eqTrans (by apply deriveNat; ipra_simps; norm_num)
  have h43 : Γ ⊢[PRAAx] le (num 8 * descentOrder three (num 8) four two) (num 43 : PTm n) :=
    le_congr (.eqRefl _) h36_7 hup
  have hk : Γ ⊢[PRAAx] descentOrder (three : PTm n) (num 8) four two ≐ num 5 := by
    have hk_le5 : Γ ⊢[PRAAx] le (descentOrder (three : PTm n) (num 8) four two) (num 5) := by
      ipra_cases (lt_or_le (num 5) (descentOrder (three : PTm n) (num 8) four two)) as [hgt, hle]
        with [h43]
      · have hs : (lt (num 5) (descentOrder three (num 8) four two) :: Γ) ⊢[PRAAx]
            le (num 6 : PTm n) (descentOrder three (num 8) four two) :=
          le_congr (by apply deriveNat; ipra_simps; norm_num) (.eqRefl _) hgt
        have hm := mul_le_mul_left (num 8 : PTm n) hs
        have h48 : (lt (num 5) (descentOrder three (num 8) four two) :: Γ) ⊢[PRAAx]
            num 8 * num 6 ≐ (num 48 : PTm n) := by
          apply deriveNat; ipra_simps; norm_num
        have hbad : (lt (num 5) (descentOrder three (num 8) four two) :: Γ) ⊢[PRAAx]
            le (num 48 : PTm n) (num 43) :=
          le_trans (le_congr h48 (.eqRefl _) hm) h43
        have hlt_bad : (lt (num 5) (descentOrder three (num 8) four two) :: Γ) ⊢[PRAAx]
            lt (num 43 : PTm n) (num 43) :=
          le_trans (OrderTactics.num_le_num (a := 44) (b := 48) (by omega)) hbad
        exact lt_irrefl _ _ hlt_bad
      · exact hle
    have hk_ge5 : Γ ⊢[PRAAx] le (num 5 : PTm n) (descentOrder three (num 8) four two) := by
      ipra_cases (lt_or_le (descentOrder (three : PTm n) (num 8) four two) (num 5)) as [hlt5, hge5]
        with [h36]
      · have hs5 : (lt (descentOrder three (num 8) four two) (num 5) :: Γ) ⊢[PRAAx]
            (num 5 : PTm n) ≐ succ (num 4) := by
          apply deriveNat; ipra_simps; norm_num
        have hle4 : (lt (descentOrder three (num 8) four two) (num 5) :: Γ) ⊢[PRAAx]
            le (descentOrder (three : PTm n) (num 8) four two) (num 4) :=
          Order.le_of_lt_succ (lt_congr (.eqRefl _) hs5 hlt5)
        have hm := mul_le_mul_left (num 8 : PTm n) hle4
        have h32 : (lt (descentOrder three (num 8) four two) (num 5) :: Γ) ⊢[PRAAx]
            num 8 * num 4 ≐ (num 32 : PTm n) := by
          apply deriveNat; ipra_simps; norm_num
        have hbad : (lt (descentOrder three (num 8) four two) (num 5) :: Γ) ⊢[PRAAx]
            le (num 36 : PTm n) (num 32) :=
          le_trans h36 (le_congr (.eqRefl _) h32 hm)
        have hlt_bad : (lt (descentOrder three (num 8) four two) (num 5) :: Γ) ⊢[PRAAx]
            lt (num 32 : PTm n) (num 32) :=
          le_trans (OrderTactics.num_le_num (a := 33) (b := 36) (by omega)) hbad
        exact lt_irrefl _ _ hlt_bad
      · exact hge5
    exact le_antisymm hk_le5 hk_ge5
  have hr : Γ ⊢[PRAAx] descentRemainder (three : PTm n) (num 8) four two ≐ three := by
    apply Q.exact
    apply Groth.ι_injective
    have e1 := natEq hsplit
    have e2 := natEq (congrMul (.eqRefl (num 8 : PTm n)) hk)
    have e3 := natEq (by apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] (num 8 * num 5 : PTm n) ≐ num 40)
    have e4 := natEq h36_7
    have e5 := natEq (by apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] (num 40 + three : PTm n) ≐ num 43)
    simp only [Q.mk_add, map_add] at e1 e4 e5
    linear_combination e1 - e2 - e3 + e4 - e5
  exact .andI hH (.andI hk hr)

private theorem agreesAt_congr_exp {p k k' x y : PTm n} (h : Γ ⊢[PRAAx] k ≐ k')
    (e : Γ ⊢[PRAAx] agreesAt p k x y) : Γ ⊢[PRAAx] agreesAt p k' x y :=
  sDivisible_congr_exp p (add x (RationalArithmetic.negative y)) h e

private theorem pw_three_three : Γ ⊢[PRAAx] pw (three : PTm n) three ≐ num 27 := by
  have p1 : Γ ⊢[PRAAx] pw (three : PTm n) one ≐ three := pw_one three
  have p2 : Γ ⊢[PRAAx] pw (three : PTm n) two ≐ three * three :=
    (pw_succ three one).eqTrans (congrMul p1 (.eqRefl three))
  have p3 : Γ ⊢[PRAAx] pw (three : PTm n) three ≐ three * three * three :=
    (pw_succ three two).eqTrans (congrMul p2 (.eqRefl three))
  exact p3.eqTrans (by apply deriveNat; ipra_simps; norm_num)

private theorem pw_three_four : Γ ⊢[PRAAx] pw (three : PTm n) four ≐ num 81 := by
  have p4 : Γ ⊢[PRAAx] pw (three : PTm n) four ≐ num 27 * three :=
    (pw_succ three three).eqTrans (congrMul pw_three_three (.eqRefl three))
  exact p4.eqTrans (by apply deriveNat; ipra_simps; norm_num)

/-- Concrete non-scalar four-site regression (`p = 3, D = 8, d = 4`, `rh_order.tex`
L160–165): combining `four_site_routed_valuation_exact_p3_H5` (`4374 = 3^4 · 54` on the
4 routed words, `0` on the 31 non-routed words) with `half_precision_cleared_descent`
produces `3`-integrality of `3^4 · g` unconditionally, exact half-precision
`residueEquation 3 4 (3^4 · g) 54` with `3^3 ∥ 54` on routed words, and
`residueEquation 3 4 (3^4 · g) 0` (together with `integral 3 g` whenever `g` is
`wellFormed`) on non-routed words. -/
theorem four_site_half_precision_descent_p3_H5 (j r g : PTm n)
    (hr : Γ ⊢[PRAAx] r ≐ select (fourSiteEdge j) zero c4374)
    (hg : Γ ⊢[PRAAx] agreesAt three (num 8) (multiply (natCode (pw three (num 8))) g) (natCode r)) :
    Γ ⊢[PRAAx]
      integral three (multiply (natCode (pw three four)) g) ⋏
      (fourSiteRouted j ⟶
        residueEquation three four (multiply (natCode (pw three four)) g) (num 54) ⋏
        dvd (pw three three) (num 54) ⋏ neg (dvd (pw three four) (num 54))) ⋏
      (neg (fourSiteRouted j) ⟶
        residueEquation three four (multiply (natCode (pw three four)) g) zero ⋏
        (wellFormed g ⟶ integral three g)) := by
  have hsep := four_site_routed_valuation_exact_p3_H5 j r hr
  have h8 : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ four + four := by apply deriveNat; ipra_simps; norm_num
  have hg4_a : Γ ⊢[PRAAx] agreesAt three (num 8)
      (multiply (natCode (pw three (four + four))) g) (natCode r) :=
    agree_congr (multiply_congr (natCode_congr (congrAp2 powF h8 (.eqRefl three))) (.eqRefl g))
      (.eqRefl _) hg
  have hg4 : Γ ⊢[PRAAx] agreesAt three (four + four)
      (multiply (natCode (pw three (four + four))) g) (natCode r) :=
    agreesAt_congr_exp h8 hg4_a
  have hrouted : Γ ⊢[PRAAx] fourSiteRouted j ⟶
      residueEquation three four (multiply (natCode (pw three four)) g) (num 54) ⋏
      dvd (pw three three) (num 54) ⋏ neg (dvd (pw three four) (num 54)) := by
    refine .impI ?_
    let Δr := fourSiteRouted j :: Γ
    have h4 := hsep.andE₁.wk.impE (Prf.hyp0 : Δr ⊢[PRAAx] _)
    have hr_val : Δr ⊢[PRAAx] r ≐ c4374 := h4.andE₁
    have hc54 : Δr ⊢[PRAAx] c4374 ≐ pw three four * num 54 := by
      have h7 : Δr ⊢[PRAAx] (num 7 : PTm n) ≐ four + three := by
        apply deriveNat; ipra_simps; norm_num
      have hpow7 : Δr ⊢[PRAAx] pw (three : PTm n) (num 7) ≐ pw three four * num 27 :=
        (congrAp2 powF h7 (.eqRefl three)).eqTrans
          ((pw_add three four three).eqTrans (congrMul (.eqRefl _) pw_three_three))
      have h54d : Δr ⊢[PRAAx] (two * num 27 : PTm n) ≐ num 54 := by
        apply deriveNat; ipra_simps; norm_num
      have ht : Δr ⊢[PRAAx] c4374 ≐ pw three four * (two * num 27) := by
        unfold c4374
        refine (congrMul (.eqRefl _) hpow7).eqTrans ?_
        ipra_ring
      exact ht.eqTrans (congrMul (.eqRefl _) h54d)
    have hrem : Δr ⊢[PRAAx] rem r (pw three (four + four)) ≐
        rem (pw three four * num 54) (pw three (four + four)) :=
      congrAp2 remF (hr_val.eqTrans hc54) (.eqRefl _)
    have hdesc := half_precision_cleared_descent three four g r (num 54) prime_three hg4.wk hrem
    have hdvd27 : Δr ⊢[PRAAx] dvd (pw three three) (num 54) := by
      have pos3 : Δr ⊢[PRAAx] pw (three : PTm n) three ≐ succ (pred (pw three three)) :=
        Common.pos_pw (Common.succ_pos two) three
      have h54 : Δr ⊢[PRAAx] (num 54 : PTm n) ≐ pw three three * two :=
        (by apply deriveNat; ipra_simps; norm_num : Δr ⊢[PRAAx] (num 54 : PTm n) ≐ num 27 * two).eqTrans
          (congrMul pw_three_three.eqSymm (.eqRefl _))
      exact dvd_congr h54.eqSymm
        (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_mul' pos3 two
          (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' pos3))
    have hnd81 : Δr ⊢[PRAAx] neg (dvd (pw three four) (num 54)) := by
      refine .impI ?_
      let Δr2 := dvd (pw three four) (num 54) :: Δr
      have pos4 : Δr2 ⊢[PRAAx] pw (three : PTm n) four ≐ succ (pred (pw three four)) :=
        Common.pos_pw (Common.succ_pos two) four
      have hlt : Δr2 ⊢[PRAAx] lt (num 54 : PTm n) (pw three four) :=
        lt_congr (.eqRefl _) pw_three_four.eqSymm
          (OrderTactics.num_le_num (a := 55) (b := 81) (by omega))
      have h54z : Δr2 ⊢[PRAAx] (num 54 : PTm n) ≐ zero :=
        ((Division.div_mod_of_lt pos4 hlt).andE₂).eqSymm.eqTrans Prf.hyp0
      have h54_gt0 : Δr2 ⊢[PRAAx] lt zero (num 54 : PTm n) :=
        OrderTactics.num_le_num (a := 1) (b := 54) (by omega)
      exact lt_irrefl zero _ (le_congr (.eqRefl one) h54z h54_gt0)
    exact .andI hdesc (.andI hdvd27 hnd81)
  have hnon : Γ ⊢[PRAAx] neg (fourSiteRouted j) ⟶
      residueEquation three four (multiply (natCode (pw three four)) g) zero ⋏
      (wellFormed g ⟶ integral three g) := by
    refine .impI ?_
    let Δn := neg (fourSiteRouted j) :: Γ
    have hr0 : Δn ⊢[PRAAx] r ≐ zero := (hsep.andE₂.wk.impE (Prf.hyp0 : Δn ⊢[PRAAx] _)).andE₁
    have hrem4 : Δn ⊢[PRAAx] rem r (pw three (four + four)) ≐
        rem (pw three four * zero) (pw three (four + four)) :=
      congrAp2 remF (hr0.eqTrans (mul_zero (pw (three : PTm n) four)).eqSymm) (.eqRefl _)
    have hdesc := half_precision_cleared_descent three four g r zero prime_three hg4.wk hrem4
    have hwf_int : Δn ⊢[PRAAx] wellFormed g ⟶ integral three g := by
      refine .impI ?_
      have h8z : (wellFormed g :: Δn) ⊢[PRAAx] (num 8 : PTm n) ≐ num 8 + zero :=
        (add_zero (num 8)).eqSymm
      have hg8z := agreesAt_congr_exp h8z hg.wk.wk
      have hrem8 : (wellFormed g :: Δn) ⊢[PRAAx] rem r (pw three (num 8 + zero)) ≐
          rem (pw three (num 8) * zero) (pw three (num 8 + zero)) :=
        congrAp2 remF (hr0.wk.eqTrans (mul_zero (pw (three : PTm n) (num 8))).eqSymm) (.eqRefl _)
      exact (residue_equation_of_scaled_congruence three (num 8) zero g r zero prime_three
        (Prf.hyp0 : (wellFormed g :: Δn) ⊢[PRAAx] _) hg8z hrem8).andE₁
    exact .andI hdesc hwf_int
  have hint_uncond : Γ ⊢[PRAAx] integral three (multiply (natCode (pw three four)) g) := by
    ipra_cases (LogicTactics.qf_em (fourSiteRouted j)
      (by unfold fourSiteRouted; repeat constructor)) as [hyes, hno] with [hrouted, hnon]
    · exact (hrouted.impE hyes).andE₁.andE₁
    · exact (hnon.impE hno).andE₁.andE₁
  exact .andI hint_uncond (.andI hrouted hnon)

#print axioms descent_exponent_split
#print axioms descent_remainder_lt
#print axioms descent_order_ge_double
#print axioms exp_ratio_balance
#print axioms descent_root_weight
#print axioms descent_root_power_split
#print axioms descent_term_factor
#print axioms tower_vector_descent_cleared
#print axioms tower_vector_descent_floor
#print axioms tower_vector_descent_floor_succ
#print axioms tower_vector_descent_lossless
#print axioms descent_params_p3_D8_d4_i2
#print axioms four_site_half_precision_descent_p3_H5

end LeanProofs.IPRA.Algebra.FiniteSeries
