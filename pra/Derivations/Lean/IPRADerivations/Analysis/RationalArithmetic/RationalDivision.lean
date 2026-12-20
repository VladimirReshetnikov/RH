import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! # Canonical rational subtraction, reciprocal, division, and `rationalEq` algebra

General exact rational operations and equational laws for canonical normalized
rational codes (`RationalArithmetic`):
- `subtract a b = add a (negative b)`
- `reciprocal a` normalized from `D·u / |u|²` (for `nonzero a`, `|u|² = succ (pred |u|²)`)
- `divide a b = multiply a (reciprocal b)`
- `positive a` (`u.neg < u.pos`), implying `nonzero a` and yielding `a = s * natCode w * s`
  with `w ≥ 1` and `nonzero s`.
- Equivalence, congruence, zero/one, additive, and division cancellation identities. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalDivision

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_sq)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open RationalAlgebra (add_congr multiply_congr negative_congr add_commutative
  multiply_commutative add_associative multiply_associative multiply_add multiply_negative
  positive_product)
open RationalArgmin (rationalLE rationalEq denominator_positive rationalEq_congr)
open RationalArithmetic (add multiply negative recode represents add_value
  multiply_value negative_value recode_value add_guard multiply_guard negative_guard recode_guard
  product_denominator_positive subst_add subst_multiply subst_negative)
open RationalFiniteSum (canonical_equal)
open RationalGaussianEmbedding (scalarZero scalarOne scalar_recode_equal scalar_recode_zero
  rational_equal_of_scalar_recode rational_cross)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalNormalForm (normalize_well_formed wellFormed)
open RationalPrimeValuation (nonzero value congr_value value_of_representation)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Rational subtraction `a - b`. -/
def subtract (a b : PTm n) : PTm n := add a (negative b)

ipra_subst subtract [subst_add, subst_negative]

/-- Rational reciprocal `1 / a`, normalized with denominator `succ (pred |num a|²)`. -/
def reciprocal (a : PTm n) : PTm n :=
  normalize (ZT.ofNat (denominatorOf a) * numeratorOf a)
    (succ (pred (zabs (numeratorOf a) * zabs (numeratorOf a))))

@[simp] theorem subst_reciprocal {l : ℕ} (σ : Fin n → PTm l) (a : PTm n) :
    Syn.subst σ (reciprocal a) = reciprocal (Syn.subst σ a) := by
  simp only [reciprocal, subst_normalize, ZT.subst_mul, ZT.subst_ofNat, subst_denominatorOf,
    subst_numeratorOf, PTm.subst_succ, PTm.subst_pred, PTm.subst_mul]
  rw [LeanProofs.IPRA.Foundations.GapDecision.subst_zabs]
  simp only [subst_numeratorOf]

/-- Rational division `a / b = a * (1 / b)`. -/
def divide (a b : PTm n) : PTm n := multiply a (reciprocal b)

ipra_subst divide [subst_multiply, subst_reciprocal]

/-- Positivity of a rational code: `u.neg < u.pos`. -/
def positive (a : PTm n) : Fm PTm n := lt (numeratorOf a).neg (numeratorOf a).pos

@[simp] theorem subst_positive {l : ℕ} (σ : Fin n → PTm l) (a : PTm n) :
    (positive a).subst σ = positive (Syn.subst σ a) := by
  simp only [positive, subst_lt, RationalSupMetric.numeratorOf, subst_fstT, subst_sndT]

/-! ## Structural congruence and `rationalEq` algebra -/

theorem subtract_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] subtract a b ≐ subtract a' b' :=
  add_congr ha (negative_congr hb)

theorem reciprocal_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] reciprocal a ≐ reciprocal b := by
  ipra_congr (reciprocal (var 0) : PTm 1) with [h] using [subst_reciprocal]

theorem divide_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] divide a b ≐ divide a' b' :=
  multiply_congr ha (reciprocal_congr hb)

theorem rationalEq_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] rationalEq a b :=
  rationalEq_congr h.eqSymm (.eqRefl b) (.eqRefl (RationalArgmin.left b b))

theorem rationalEq_refl (a : PTm n) : Γ ⊢[PRAAx] rationalEq a a :=
  rationalEq_of_eq (.eqRefl a)

theorem rationalEq_symm {a b : PTm n} (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] rationalEq b a :=
  h.eqSymm

theorem rationalEq_trans {a b c : PTm n} (h₁ : Γ ⊢[PRAAx] rationalEq a b)
    (h₂ : Γ ⊢[PRAAx] rationalEq b c) : Γ ⊢[PRAAx] rationalEq a c :=
  rational_equal_of_scalar_recode a c ((scalar_recode_equal a b h₁).eqTrans (scalar_recode_equal b c h₂))

theorem rationalEq_recode (a : PTm n) : Γ ⊢[PRAAx] rationalEq (recode a) a :=
  rational_equal_of_scalar_recode (recode a) a
    (RationalNormalForm.normalize_fixed_point _ (recode_guard a))

theorem recode_eq_of_rationalEq {a b : PTm n} (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] recode a ≐ recode b :=
  scalar_recode_equal a b h

theorem add_rationalEq_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] rationalEq a a')
    (hb : Γ ⊢[PRAAx] rationalEq b b') : Γ ⊢[PRAAx] add a b ≐ add a' b' := by
  refine canonical_equal _ _ _ _ _ _ (add_guard a b) (add_guard a' b')
    (add_value a b) (add_value a' b')
    (product_denominator_positive a b) (product_denominator_positive a' b') ?_
  apply ZT.derive
  have ea := ZT.toZ_eq (rational_cross a a' ha)
  have eb := ZT.toZ_eq (rational_cross b b' hb)
  simp only [RationalArithmetic.addNumerator, RationalArithmetic.productDenominator,
    ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at ea eb ⊢
  linear_combination 𝔞(denominatorOf b)*𝔞(denominatorOf b')*ea +
    𝔞(denominatorOf a)*𝔞(denominatorOf a')*eb

theorem multiply_rationalEq_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] rationalEq a a')
    (hb : Γ ⊢[PRAAx] rationalEq b b') : Γ ⊢[PRAAx] multiply a b ≐ multiply a' b' := by
  refine canonical_equal _ _ _ _ _ _ (multiply_guard a b) (multiply_guard a' b')
    (multiply_value a b) (multiply_value a' b')
    (product_denominator_positive a b) (product_denominator_positive a' b') ?_
  apply ZT.derive
  have ea := ZT.toZ_eq (rational_cross a a' ha)
  have eb := ZT.toZ_eq (rational_cross b b' hb)
  simp only [RationalArithmetic.productDenominator, ZT.toZ_mul, ZT.toZ_ofNat,
    Q.mk_mul, map_mul] at ea eb ⊢
  linear_combination ZT.toZ Γ (numeratorOf b)*𝔞(denominatorOf b')*ea +
    ZT.toZ Γ (numeratorOf a')*𝔞(denominatorOf a)*eb

theorem negative_rationalEq_congr {a b : PTm n} (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] negative a ≐ negative b := by
  refine canonical_equal _ _ _ _ _ _ (negative_guard a) (negative_guard b)
    (negative_value a) (negative_value b) (denominator_positive a) (denominator_positive b) ?_
  apply ZT.derive
  have e := ZT.toZ_eq (rational_cross a b h)
  simp only [ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat] at e ⊢
  linear_combination -e

theorem subtract_rationalEq_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] rationalEq a a')
    (hb : Γ ⊢[PRAAx] rationalEq b b') : Γ ⊢[PRAAx] subtract a b ≐ subtract a' b' :=
  add_rationalEq_congr ha (rationalEq_of_eq (negative_rationalEq_congr hb))

theorem rationalEq_add_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] rationalEq a a')
    (hb : Γ ⊢[PRAAx] rationalEq b b') : Γ ⊢[PRAAx] rationalEq (add a b) (add a' b') :=
  rationalEq_of_eq (add_rationalEq_congr ha hb)

theorem rationalEq_multiply_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] rationalEq a a')
    (hb : Γ ⊢[PRAAx] rationalEq b b') : Γ ⊢[PRAAx] rationalEq (multiply a b) (multiply a' b') :=
  rationalEq_of_eq (multiply_rationalEq_congr ha hb)

theorem rationalEq_negative_congr {a b : PTm n} (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] rationalEq (negative a) (negative b) :=
  rationalEq_of_eq (negative_rationalEq_congr h)

theorem rationalEq_subtract_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] rationalEq a a')
    (hb : Γ ⊢[PRAAx] rationalEq b b') : Γ ⊢[PRAAx] rationalEq (subtract a b) (subtract a' b') :=
  rationalEq_of_eq (subtract_rationalEq_congr ha hb)

/-! ## Zero, one, and additive identities -/

theorem zabs_eq_zero_of_rationalEq_zero {a : PTm n} (h : Γ ⊢[PRAAx] rationalEq a scalarZero) :
    Γ ⊢[PRAAx] zabs (numeratorOf a) ≐ zero := by
  refine .orE (zero_or_succ (zabs (numeratorOf a))) Prf.hyp0 ?_
  let Δ := (zabs (numeratorOf a) ≐ succ (pred (zabs (numeratorOf a)))) :: Γ
  have nz : Δ ⊢[PRAAx] nonzero a := Order.zero_lt_of_eq_succ Prf.hyp0
  have c := (congr_value two scalarZero a prime_two nz h.wk.eqSymm).andE₁
  have z0 : Δ ⊢[PRAAx] zabs (numeratorOf (scalarZero : PTm n)) ≐ zero := by
    have p := ZT.toZ_eq (RationalGaussianEmbedding.scalar_zero_represents (Γ := Δ) one)
    have e : ZT.toZ Δ (numeratorOf scalarZero) = 0 := by
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_one, map_one] at p
      linear_combination -p
    have sq0 : Δ ⊢[PRAAx]
        zabs (numeratorOf (scalarZero : PTm n)) * zabs (numeratorOf (scalarZero : PTm n)) ≐ zero * zero := by
      apply deriveNat
      rw [zabs_sq, e]
      simp [Q.mk_zero, map_zero]
    exact le_antisymm (Common.le_of_sq_le (le_congr (.eqRefl _) sq0 (le_refl _))) (zero_le _)
  exact lt_irrefl zero _ (le_congr (.eqRefl _) z0 c)

theorem rationalEq_zero_of_zabs_eq_zero {a : PTm n} (h : Γ ⊢[PRAAx] zabs (numeratorOf a) ≐ zero) :
    Γ ⊢[PRAAx] rationalEq a scalarZero := by
  let u := numeratorOf a
  have eqParts : Γ ⊢[PRAAx] u.pos ≐ u.neg := by
    refine .orE (le_total u.pos u.neg) ?_ ?_
    · let Δ := le u.pos u.neg :: Γ
      have hw : Δ ⊢[PRAAx] zabs u ≐ zero := h.wk
      have h2 := natEq (congrMul hw hw)
      have sp := eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le u.pos u.neg)
      have hsq : Δ ⊢[PRAAx] monus u.neg u.pos * monus u.neg u.pos ≐ zero * zero := by
        apply deriveNat
        have h1 := zabs_sq (Γ := Δ) u
        have h3 := natEq sp
        simp only [Q.mk_mul, map_mul, Q.mk_zero, map_zero] at h1 h2
        rw [h2] at h1
        have zu : ZT.toZ Δ u = -(Groth.ι (Q.mk Δ (monus u.neg u.pos))) := by
          simp only [ZT.toZ, Q.mk_add, map_add] at h3 ⊢
          linear_combination -h3
        rw [zu] at h1
        have hs : Groth.ι (Q.mk Δ (monus u.neg u.pos)) *
            Groth.ι (Q.mk Δ (monus u.neg u.pos)) = 0 := by
          linear_combination -h1
        simpa [Q.mk_mul, map_mul, Q.mk_zero, map_zero] using hs
      have dz : Δ ⊢[PRAAx] monus u.neg u.pos ≐ zero :=
        le_antisymm (Common.le_of_sq_le (le_congr (.eqRefl _) hsq (le_refl _))) (zero_le _)
      exact (sp.eqTrans (congrAdd (.eqRefl _) dz)).eqTrans (add_zero _) |>.eqSymm
    · let Δ := le u.neg u.pos :: Γ
      have hw : Δ ⊢[PRAAx] zabs u ≐ zero := h.wk
      have h2 := natEq (congrMul hw hw)
      have sp := eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le u.neg u.pos)
      have hsq : Δ ⊢[PRAAx] monus u.pos u.neg * monus u.pos u.neg ≐ zero * zero := by
        apply deriveNat
        have h1 := zabs_sq (Γ := Δ) u
        have h3 := natEq sp
        simp only [Q.mk_mul, map_mul, Q.mk_zero, map_zero] at h1 h2
        rw [h2] at h1
        have zu : ZT.toZ Δ u = Groth.ι (Q.mk Δ (monus u.pos u.neg)) := by
          simp only [ZT.toZ, Q.mk_add, map_add] at h3 ⊢
          linear_combination h3
        rw [zu] at h1
        have hs : Groth.ι (Q.mk Δ (monus u.pos u.neg)) *
            Groth.ι (Q.mk Δ (monus u.pos u.neg)) = 0 := by
          linear_combination -h1
        simpa [Q.mk_mul, map_mul, Q.mk_zero, map_zero] using hs
      have dz : Δ ⊢[PRAAx] monus u.pos u.neg ≐ zero :=
        le_antisymm (Common.le_of_sq_le (le_congr (.eqRefl _) hsq (le_refl _))) (zero_le _)
      exact (sp.eqTrans (congrAdd (.eqRefl _) dz)).eqTrans (add_zero _)
  have recEq : Γ ⊢[PRAAx] recode a ≐ scalarZero := by
    refine canonical_equal _ _ _ _ _ _ (recode_guard a) (normalize_well_formed _ _ (le_refl one))
      (recode_value a) (RationalGaussianEmbedding.scalar_zero_represents one)
      (denominator_positive a) (le_refl one) ?_
    · apply ZT.derive
      have e : ZT.toZ Γ u = 0 := by
        have hnat := natEq eqParts
        change Groth.ι (Q.mk Γ u.pos) = Groth.ι (Q.mk Γ u.neg) at hnat
        simp only [ZT.toZ]
        linear_combination hnat
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_one, map_one]
      rw [e]
      ring
  exact rational_equal_of_scalar_recode a scalarZero (recEq.eqTrans scalar_recode_zero.eqSymm)

theorem subtract_self (a : PTm n) : Γ ⊢[PRAAx] subtract a a ≐ scalarZero := by
  have hl := represents_add (Γ := Γ) a (negative a) _ _ _ _ (represents_self a) (negative_value a)
  refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (normalize_well_formed _ _ (le_refl one))
    hl (normalize_preserves_value (ZT.ofNat zero) one (le_refl one))
    (positive_product (denominator_positive a) (denominator_positive a)) (le_refl one) ?_
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat,
    Q.mk_mul, map_mul, Q.mk_zero, map_zero, Q.mk_one, map_one]
  ring

theorem add_zero_left (a : PTm n) : Γ ⊢[PRAAx] add scalarZero a ≐ recode a := by
  have hl := represents_add (Γ := Γ) scalarZero a _ _ _ _
    (normalize_preserves_value (ZT.ofNat zero) one (le_refl one)) (represents_self a)
  refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (recode_guard a) hl (recode_value a)
    (positive_product (le_refl one) (denominator_positive a)) (denominator_positive a) ?_
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul, Q.mk_zero, map_zero,
    Q.mk_one, map_one]
  ring

theorem add_zero_right (a : PTm n) : Γ ⊢[PRAAx] add a scalarZero ≐ recode a :=
  (add_commutative a scalarZero).eqTrans (add_zero_left a)

/-- Adding zero preserves the represented rational, even for a noncanonical input code. -/
theorem rationalEq_add_zero_left (a : PTm n) : Γ ⊢[PRAAx] rationalEq (add scalarZero a) a :=
  rationalEq_trans (rationalEq_of_eq (add_zero_left a)) (rationalEq_recode a)

theorem rationalEq_add_zero_right (a : PTm n) : Γ ⊢[PRAAx] rationalEq (add a scalarZero) a :=
  rationalEq_trans (rationalEq_of_eq (add_zero_right a)) (rationalEq_recode a)

theorem rationalEq_add_zero_zero {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a scalarZero) (hb : Γ ⊢[PRAAx] rationalEq b scalarZero) :
    Γ ⊢[PRAAx] rationalEq (add a b) scalarZero :=
  rationalEq_trans (rationalEq_add_congr ha hb) (rationalEq_add_zero_left scalarZero)

theorem subtract_zero_right (a : PTm n) : Γ ⊢[PRAAx] subtract a scalarZero ≐ recode a := by
  have neg0 : Γ ⊢[PRAAx] negative (scalarZero : PTm n) ≐ scalarZero := by
    refine canonical_equal _ _ _ _ _ _ (negative_guard _) (normalize_well_formed _ _ (le_refl one))
      (negative_value scalarZero) (normalize_preserves_value (ZT.ofNat zero) one (le_refl one))
      (denominator_positive scalarZero) (le_refl one) ?_
    have h0 : ZT.toZ Γ (numeratorOf (scalarZero : PTm n)) = 0 := by
      have p := ZT.toZ_eq (RationalGaussianEmbedding.scalar_zero_represents (Γ := Γ) one)
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_one, map_one] at p
      linear_combination -p
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_one, map_one, h0]
    ring
  exact (add_congr (.eqRefl a) neg0).eqTrans (add_zero_right a)

theorem multiply_recode_left (a b : PTm n) : Γ ⊢[PRAAx] multiply (recode a) b ≐ multiply a b :=
  canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _)
    (represents_multiply _ _ _ _ _ _ (recode_value a) (represents_self b)) (multiply_value a b)
    (product_denominator_positive a b) (product_denominator_positive a b) (ZT.derive rfl)

theorem multiply_recode_right (a b : PTm n) : Γ ⊢[PRAAx] multiply a (recode b) ≐ multiply a b :=
  (multiply_commutative a (recode b)).eqTrans
    ((multiply_recode_left b a).eqTrans (multiply_commutative b a))

theorem add_recode_left (a b : PTm n) : Γ ⊢[PRAAx] add (recode a) b ≐ add a b :=
  canonical_equal _ _ _ _ _ _ (add_guard _ _) (add_guard _ _)
    (represents_add _ _ _ _ _ _ (recode_value a) (represents_self b)) (add_value a b)
    (product_denominator_positive a b) (product_denominator_positive a b) (ZT.derive rfl)

theorem add_recode_right (a b : PTm n) : Γ ⊢[PRAAx] add a (recode b) ≐ add a b :=
  (add_commutative a (recode b)).eqTrans ((add_recode_left b a).eqTrans (add_commutative b a))

theorem add_subtract_cancel (a b : PTm n) : Γ ⊢[PRAAx] add (subtract a b) b ≐ recode a :=
  (add_associative a (negative b) b).eqTrans
    ((add_congr (.eqRefl a) ((add_commutative (negative b) b).eqTrans (subtract_self b))).eqTrans
      (add_zero_right a))

theorem add_subtract_cancel_left (a b : PTm n) : Γ ⊢[PRAAx] add a (subtract b a) ≐ recode b :=
  (add_commutative a (subtract b a)).eqTrans (add_subtract_cancel b a)

theorem multiply_zero_left (a : PTm n) : Γ ⊢[PRAAx] multiply scalarZero a ≐ scalarZero := by
  have hl := represents_multiply (Γ := Γ) scalarZero a _ _ _ _
    (normalize_preserves_value (ZT.ofNat zero) one (le_refl one)) (represents_self a)
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (normalize_well_formed _ _ (le_refl one))
    hl (normalize_preserves_value (ZT.ofNat zero) one (le_refl one))
    (positive_product (le_refl one) (denominator_positive a)) (le_refl one) ?_
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_one, map_one]
  ring

theorem multiply_zero_right (a : PTm n) : Γ ⊢[PRAAx] multiply a scalarZero ≐ scalarZero :=
  (multiply_commutative a scalarZero).eqTrans (multiply_zero_left a)

/-- Rational multiplication normalizes its output, so either zero factor gives the zero code. -/
theorem multiply_eq_zero_left {a b : PTm n} (ha : Γ ⊢[PRAAx] rationalEq a scalarZero) :
    Γ ⊢[PRAAx] multiply a b ≐ scalarZero :=
  (multiply_rationalEq_congr ha (rationalEq_refl b)).eqTrans (multiply_zero_left b)

theorem multiply_eq_zero_right {a b : PTm n} (hb : Γ ⊢[PRAAx] rationalEq b scalarZero) :
    Γ ⊢[PRAAx] multiply a b ≐ scalarZero :=
  (multiply_commutative a b).eqTrans (multiply_eq_zero_left hb)

theorem rationalEq_multiply_zero_left {a b : PTm n} (ha : Γ ⊢[PRAAx] rationalEq a scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply a b) scalarZero :=
  rationalEq_of_eq (multiply_eq_zero_left ha)

theorem rationalEq_multiply_zero_right {a b : PTm n} (hb : Γ ⊢[PRAAx] rationalEq b scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply a b) scalarZero :=
  rationalEq_of_eq (multiply_eq_zero_right hb)

theorem multiply_one_left (a : PTm n) : Γ ⊢[PRAAx] multiply scalarOne a ≐ recode a := by
  have hl := represents_multiply (Γ := Γ) scalarOne a _ _ _ _
    (normalize_preserves_value (ZT.ofNat one) one (le_refl one)) (represents_self a)
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (recode_guard a) hl (recode_value a)
    (positive_product (le_refl one) (denominator_positive a)) (denominator_positive a) ?_
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul, Q.mk_one, map_one]
  ring

theorem multiply_one_right (a : PTm n) : Γ ⊢[PRAAx] multiply a scalarOne ≐ recode a :=
  (multiply_commutative a scalarOne).eqTrans (multiply_one_left a)

theorem rationalEq_multiply_one_left (a : PTm n) : Γ ⊢[PRAAx] rationalEq (multiply scalarOne a) a :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_left a)) (rationalEq_recode a)

theorem rationalEq_multiply_one_right (a : PTm n) : Γ ⊢[PRAAx] rationalEq (multiply a scalarOne) a :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_right a)) (rationalEq_recode a)

/-! ## Reciprocal and division identities -/

theorem reciprocal_guard (a : PTm n) : Γ ⊢[PRAAx] wellFormed (reciprocal a) :=
  normalize_well_formed _ _ (Common.one_le_succ _)

theorem reciprocal_represents (a : PTm n) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] represents (reciprocal a) (ZT.ofNat (denominatorOf a) * numeratorOf a)
      (zabs (numeratorOf a) * zabs (numeratorOf a)) := by
  have hpos := Common.pos_of_one_le (positive_product ha ha)
  have norm := normalize_preserves_value (Γ := Γ)
    (ZT.ofNat (denominatorOf a) * numeratorOf a)
    (succ (pred (zabs (numeratorOf a) * zabs (numeratorOf a)))) (Common.one_le_succ _)
  exact GaussianRationalHorner.scalar_congr (.eqRefl _) (ZT.derive rfl) hpos.eqSymm norm

theorem reciprocal_nonzero (a : PTm n) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] nonzero (reciprocal a) := by
  have hz : Γ ⊢[PRAAx] le one (zabs (ZT.ofNat (denominatorOf a) * numeratorOf a)) := by
    have zm := Foundations.GapDecision.zabs_mul (Γ := Γ) (ZT.ofNat (denominatorOf a)) (numeratorOf a)
    have zo := zabs_ofNat (Γ := Γ) (denominatorOf a)
    have e := zm.eqTrans (congrMul zo (.eqRefl _))
    exact le_congr (.eqRefl _) e.eqSymm (positive_product (denominator_positive a) ha)
  exact (value_of_representation two (reciprocal a) _ _ prime_two hz
    (positive_product ha ha) (reciprocal_represents a ha)).andE₁

theorem reciprocal_rationalEq_congr {a b : PTm n} (ha : Γ ⊢[PRAAx] nonzero a)
    (h : Γ ⊢[PRAAx] rationalEq a b) : Γ ⊢[PRAAx] reciprocal a ≐ reciprocal b := by
  have hb := (congr_value two b a prime_two ha h.eqSymm).andE₁
  refine canonical_equal _ _ _ _ _ _ (reciprocal_guard a) (reciprocal_guard b)
    (reciprocal_represents a ha) (reciprocal_represents b hb)
    (positive_product ha ha) (positive_product hb hb) ?_
  apply ZT.derive
  have cross := ZT.toZ_eq (rational_cross a b h)
  have sqA := zabs_sq (Γ := Γ) (numeratorOf a)
  have sqB := zabs_sq (Γ := Γ) (numeratorOf b)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at cross sqA sqB ⊢
  rw [sqA, sqB]
  linear_combination -(ZT.toZ Γ (numeratorOf a) * ZT.toZ Γ (numeratorOf b) * cross)

theorem divide_rationalEq_congr {a a' b b' : PTm n} (hb : Γ ⊢[PRAAx] nonzero b)
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hbeq : Γ ⊢[PRAAx] rationalEq b b') :
    Γ ⊢[PRAAx] divide a b ≐ divide a' b' :=
  multiply_rationalEq_congr ha (rationalEq_of_eq (reciprocal_rationalEq_congr hb hbeq))

theorem multiply_reciprocal_right (a : PTm n) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] multiply a (reciprocal a) ≐ scalarOne := by
  have hr := represents_multiply (Γ := Γ) a (reciprocal a) _ _ _ _
    (represents_self a) (reciprocal_represents a ha)
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (normalize_well_formed _ _ (le_refl one)) hr
    (normalize_preserves_value (ZT.ofNat one) one (le_refl one))
    (positive_product (denominator_positive a) (positive_product ha ha)) (le_refl one) ?_
  apply ZT.derive
  have sqA := zabs_sq (Γ := Γ) (numeratorOf a)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul, Q.mk_one, map_one] at sqA ⊢
  rw [sqA]
  ring

theorem multiply_reciprocal_left (a : PTm n) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] multiply (reciprocal a) a ≐ scalarOne :=
  (multiply_commutative (reciprocal a) a).eqTrans (multiply_reciprocal_right a ha)

theorem divide_self (a : PTm n) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] divide a a ≐ scalarOne :=
  multiply_reciprocal_right a ha

theorem divide_zero_left (a : PTm n) : Γ ⊢[PRAAx] divide scalarZero a ≐ scalarZero :=
  multiply_zero_left (reciprocal a)

theorem multiply_divide_cancel (a b : PTm n) (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] multiply (divide a b) b ≐ recode a :=
  (multiply_associative a (reciprocal b) b).eqTrans
    ((multiply_congr (.eqRefl a) (multiply_reciprocal_left b hb)).eqTrans (multiply_one_right a))

theorem divide_multiply_right (a b c : PTm n) :
    Γ ⊢[PRAAx] divide (multiply a b) c ≐ multiply a (divide b c) :=
  multiply_associative a b (reciprocal c)

theorem mul_divide_mul_cancel (a b c : PTm n) (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] multiply c (multiply (divide a c) (divide b c)) ≐ divide (multiply a b) c := by
  have rc := reciprocal_represents c hc
  have da := represents_multiply (Γ := Γ) a (reciprocal c) _ _ _ _ (represents_self a) rc
  have db := represents_multiply (Γ := Γ) b (reciprocal c) _ _ _ _ (represents_self b) rc
  have dab := represents_multiply (Γ := Γ) (divide a c) (divide b c) _ _ _ _ da db
  have cdab := represents_multiply (Γ := Γ) c (multiply (divide a c) (divide b c)) _ _ _ _
    (represents_self c) dab
  have rhs := represents_multiply (Γ := Γ) (multiply a b) (reciprocal c) _ _ _ _
    (multiply_value a b) rc
  have posC := positive_product hc hc
  have posL := positive_product (denominator_positive c)
    (positive_product (positive_product (denominator_positive a) posC)
      (positive_product (denominator_positive b) posC))
  have posR := positive_product (product_denominator_positive a b) posC
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _) cdab rhs posL posR ?_
  apply ZT.derive
  have sqC := zabs_sq (Γ := Γ) (numeratorOf c)
  simp only [RationalArithmetic.productDenominator, ZT.toZ_mul, ZT.toZ_ofNat,
    Q.mk_mul, map_mul] at sqC ⊢
  rw [sqC]
  ring

/-! ## Positivity and natural-weight square scaling -/

private theorem positive_num_eq {a : PTm n} (h : Γ ⊢[PRAAx] positive a) :
    let u := numeratorOf a
    Γ ⊢[PRAAx] zabs u ≐ succ (monus u.pos (succ u.neg)) ⋏ ZT.eq u (ZT.ofNat (zabs u)) := by
  let u := numeratorOf a
  let d := monus u.pos (succ u.neg)
  have sp := eq_add_of_le h
  have hsq : Γ ⊢[PRAAx] zabs u * zabs u ≐ succ d * succ d := by
    apply deriveNat
    rw [zabs_sq]
    have h1 := natEq sp
    have zu : ZT.toZ Γ u = Groth.ι (Q.mk Γ (succ d)) := by
      simp only [ZT.toZ, Q.mk_add, map_add, Q.mk_succ, map_add, map_one] at h1 ⊢
      linear_combination h1
    rw [zu]
    simp only [Q.mk_mul, map_mul]
  have hz : Γ ⊢[PRAAx] zabs u ≐ succ d := Common.eq_of_sq_eq hsq
  have heq : Γ ⊢[PRAAx] ZT.eq u (ZT.ofNat (zabs u)) := by
    apply ZT.derive
    rw [ZT.toZ_ofNat]
    have h1 := natEq sp
    have h2 := natEq hz
    simp only [ZT.toZ, Q.mk_add, map_add]
    simp only [Q.mk_add, map_add, Q.mk_succ, map_add, map_one] at h1 h2
    linear_combination h1 - h2
  exact .andI hz heq

theorem positive_nonzero {a : PTm n} (h : Γ ⊢[PRAAx] positive a) : Γ ⊢[PRAAx] nonzero a :=
  Order.zero_lt_of_eq_succ (positive_num_eq h).andE₁

theorem positive_represents {a : PTm n} (h : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] represents a (ZT.ofNat (zabs (numeratorOf a))) (denominatorOf a) :=
  GaussianRationalHorner.scalar_congr (.eqRefl a) (positive_num_eq h).andE₂
    (.eqRefl (denominatorOf a)) (represents_self a)

theorem positive_scaled_weight (a : PTm n) (h : Γ ⊢[PRAAx] positive a) :
    let w := zabs (numeratorOf a) * denominatorOf a
    let s := normalize (ZT.ofNat one) (denominatorOf a)
    Γ ⊢[PRAAx] le one w ⋏ nonzero s ⋏ (multiply (multiply s (natCode w)) s ≐ recode a) := by
  intro w s
  have hw : Γ ⊢[PRAAx] le one w := positive_product (positive_nonzero h) (denominator_positive a)
  have repS : Γ ⊢[PRAAx] represents s (ZT.ofNat one) (denominatorOf a) :=
    normalize_preserves_value (ZT.ofNat one) (denominatorOf a) (denominator_positive a)
  have hs : Γ ⊢[PRAAx] nonzero s :=
    (value_of_representation two s (denominatorOf a) (ZT.ofNat one) prime_two
      (le_congr (.eqRefl one) (zabs_ofNat one).eqSymm (le_refl one))
      (denominator_positive a) repS).andE₁
  have repProd := represents_multiply (Γ := Γ) (multiply s (natCode w)) s _ _ _ _
    (represents_multiply s (natCode w) _ _ _ _ repS (natCode_represents w)) repS
  have hEq : Γ ⊢[PRAAx] multiply (multiply s (natCode w)) s ≐ recode a := by
    refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (recode_guard a) repProd (recode_value a)
      (positive_product (positive_product (denominator_positive a) (le_refl one))
        (denominator_positive a))
      (denominator_positive a) ?_
    apply ZT.derive
    have e := ZT.toZ_eq (positive_num_eq h).andE₂
    simp only [w, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul, Q.mk_one, map_one, e]
    ring
  exact .andI hw (.andI hs hEq)

#print axioms subtract_congr
#print axioms reciprocal_congr
#print axioms divide_congr
#print axioms add_rationalEq_congr
#print axioms multiply_rationalEq_congr
#print axioms subtract_rationalEq_congr
#print axioms rationalEq_add_zero_left
#print axioms rationalEq_add_zero_right
#print axioms rationalEq_add_zero_zero
#print axioms multiply_eq_zero_left
#print axioms multiply_eq_zero_right
#print axioms rationalEq_multiply_zero_left
#print axioms rationalEq_multiply_zero_right
#print axioms rationalEq_multiply_one_left
#print axioms rationalEq_multiply_one_right
#print axioms zabs_eq_zero_of_rationalEq_zero
#print axioms rationalEq_zero_of_zabs_eq_zero
#print axioms multiply_reciprocal_right
#print axioms multiply_divide_cancel
#print axioms mul_divide_mul_cancel
#print axioms reciprocal_rationalEq_congr
#print axioms positive_nonzero
#print axioms positive_scaled_weight

end LeanProofs.IPRA.Analysis.RationalDivision
