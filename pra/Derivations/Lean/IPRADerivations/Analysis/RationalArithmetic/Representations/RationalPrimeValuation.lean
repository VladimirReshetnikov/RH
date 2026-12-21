import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductFormula
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding

/-!
# The signed prime valuation of a rational code

Take the difference of the natural valuations of the absolute numerator
and the positive denominator. Cross multiplication makes this signed
exponent independent of the rational representation, and the actual
rational multiplication program adds the exponents of nonzero operands.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm (denominator_positive absolute_scale_right)
open RationalIntegerNormalization (normalize normalize_preserves_value positivePart_congr negativePart_congr)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)
open RationalGaussianEmbedding (scalarOne)
open RationalArithmetic (represents multiply multiply_value)
open RationalArgmin (rationalEq)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_mul zabs_ofNat)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_mul val_unique not_dvd_one val_one)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula (placeFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nonzero (x : PTm n) : Fm PTm n := le one (zabs (numeratorOf x))

def value (p x : PTm n) : ZT n :=
  ⟨val p (zabs (numeratorOf x)), val p (denominatorOf x)⟩

@[simp] theorem subst_nonzero {l : ℕ} (σ : Fin n → PTm l) (x : PTm n) :
    Fm.subst (nonzero x) σ = nonzero (Syn.subst σ x) := by
  simp only [nonzero, subst_le, PTm.subst_succ, PTm.subst_zero, Foundations.GapDecision.subst_zabs, RationalSupMetric.subst_numeratorOf]

@[simp] theorem subst_value {l : ℕ} (σ : Fin n → PTm l) (p x : PTm n) :
    ZT.subst σ (value p x) = value (Syn.subst σ p) (Syn.subst σ x) := by
  change (⟨Syn.subst σ (value p x).pos, Syn.subst σ (value p x).neg⟩ : ZT l) = _
  simp only [value, AnalyticNumberTheory.FactorVector.subst_val,
    Foundations.GapDecision.subst_zabs, RationalSupMetric.subst_numeratorOf, RationalSupMetric.subst_denominatorOf]

theorem nonzero_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] nonzero b := by
  ipra_rw [← h] using [subst_nonzero]
  exact ha

#print axioms nonzero_congr

/-- Substituting equal codes preserves both components of the signed valuation. -/
theorem value_eq_congr {p p' x x' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p')
    (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] ZT.eq (value p x) (value p' x') := by
  ipra_rw [hp, hx] using [subst_value]
  exact ZT.eq_refl _

#print axioms value_eq_congr

private theorem absolute_cross {x D : PTm n} {a : ZT n} (h : Γ ⊢[PRAAx] represents x a D) :
    Γ ⊢[PRAAx] zabs a * denominatorOf x ≐ zabs (numeratorOf x) * D :=
  (absolute_scale_right a _).eqSymm.eqTrans
    ((zabs_congr (ZT.toZ_eq h)).eqTrans (absolute_scale_right _ _))

/-- A positive denominator lets us test nonzeroness on the supplied numerator. -/
theorem nonzero_iff_of_representation {x D : PTm n} {a : ZT n}
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] represents x a D) :
    Γ ⊢[PRAAx] Fm.iff (nonzero x) (le one (zabs a)) := by
  have cross := absolute_cross h
  refine .andI (.impI ?_) (.impI ?_)
  · exact Order.lt_of_mul_lt_mul_right (lt_congr (zero_mul _).eqSymm cross.wk.eqSymm
      (RationalAlgebra.positive_product Prf.hyp0 hD.wk))
  · exact Order.lt_of_mul_lt_mul_right (lt_congr (zero_mul _).eqSymm cross.wk
      (RationalAlgebra.positive_product Prf.hyp0 (denominator_positive x)))

theorem nonzero_iff_of_rationalEq {x y : PTm n} (h : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] Fm.iff (nonzero x) (nonzero y) :=
  nonzero_iff_of_representation (denominator_positive y)
    (ZT.derive (ZT.toZ_eq (RationalGaussianEmbedding.rational_cross x y h)).symm)

/-- Normalization of a product preserves exactly the nonzero pairs. -/
theorem nonzero_mul_iff (x y : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (nonzero (multiply x y)) (nonzero x ⋏ nonzero y) := by
  have rep := nonzero_iff_of_representation (Γ := Γ)
    (RationalArithmetic.product_denominator_positive x y) (multiply_value x y)
  have eq := zabs_mul (Γ := Γ) (numeratorOf x) (numeratorOf y)
  refine .andI (.impI ?_) (.impI ?_)
  · have both := le_congr (.eqRefl _) eq.wk (rep.wk.iffMp Prf.hyp0)
    exact .andI
      (Order.lt_of_mul_lt_mul_right (lt_congr (zero_mul _).eqSymm (.eqRefl _) both))
      (Order.lt_of_mul_lt_mul_left (lt_congr (mul_zero _).eqSymm (.eqRefl _) both))
  · exact rep.wk.iffMpr (le_congr (.eqRefl _) eq.wk.eqSymm
      (RationalAlgebra.positive_product Prf.hyp0.andE₁ Prf.hyp0.andE₂))

/-- A nonzero rational product has a nonzero left factor. -/
theorem nonzero_left {a b : PTm n} (h : Γ ⊢[PRAAx] nonzero (multiply a b)) :
    Γ ⊢[PRAAx] nonzero a :=
  ((nonzero_mul_iff a b).iffMp h).andE₁

/-- A nonzero rational product has a nonzero right factor. -/
theorem nonzero_right {a b : PTm n} (h : Γ ⊢[PRAAx] nonzero (multiply a b)) :
    Γ ⊢[PRAAx] nonzero b :=
  ((nonzero_mul_iff a b).iffMp h).andE₂

theorem nonzero_multiply {a b : PTm n} (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] nonzero (multiply a b) :=
  (nonzero_mul_iff a b).iffMpr (.andI ha hb)

#print axioms nonzero_iff_of_representation
#print axioms nonzero_iff_of_rationalEq
#print axioms nonzero_mul_iff
#print axioms nonzero_left
#print axioms nonzero_right
#print axioms nonzero_multiply

/-- Two positive-denominator presentations give the same signed exponent.
The nonzero guard transfers to the computed numerator. -/
theorem value_of_representation (p x D : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one (zabs a))
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] represents x a D) :
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) ⟨val p (zabs a), val p D⟩ := by
  let A := zabs a
  let X := zabs (numeratorOf x)
  let E := denominatorOf x
  have hE : Γ ⊢[PRAAx] le one E := denominator_positive x
  have cross := absolute_cross h
  have hX := (nonzero_iff_of_representation hD h).iffMpr ha
  have eq : Γ ⊢[PRAAx] val p A + val p E ≐ val p X + val p D :=
    (val_mul hp (Common.pos_of_one_le ha) (Common.pos_of_one_le hE)).eqSymm.eqTrans
      ((val_congr p cross).eqTrans (val_mul hp (Common.pos_of_one_le hX) (Common.pos_of_one_le hD)))
  exact .andI hX eq.eqSymm

/-- Rational equality transports the signed exponent and the nonzero guard. -/
theorem congr_value (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] nonzero y) (h : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) (value p y) :=
  value_of_representation p x _ _ hp hy (denominator_positive y)
    (ZT.derive (ZT.toZ_eq (RationalGaussianEmbedding.rational_cross x y h)).symm)

/-- The valuation of the actual normalized rational product is the sum
of the original signed exponents. -/
theorem value_multiply (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] nonzero y) :
    Γ ⊢[PRAAx] nonzero (multiply x y) ⋏
      ZT.eq (value p (multiply x y)) (value p x + value p y) := by
  have hn := zabs_mul (Γ := Γ) (numeratorOf x) (numeratorOf y)
  have h := value_of_representation p (multiply x y) _ _ hp
    (le_congr (.eqRefl _) hn.eqSymm (RationalAlgebra.positive_product hx hy))
    (RationalArithmetic.product_denominator_positive x y) (multiply_value x y)
  have num := (val_congr p hn).eqTrans
    (val_mul hp (Common.pos_of_one_le hx) (Common.pos_of_one_le hy))
  have den := val_mul hp (Common.pos_of_one_le (denominator_positive x))
    (Common.pos_of_one_le (denominator_positive y))
  have combined : Γ ⊢[PRAAx]
      ZT.eq (⟨val p (zabs (numeratorOf x * numeratorOf y)),
        val p (RationalArithmetic.productDenominator x y)⟩ : ZT n) (value p x + value p y) :=
    (congrAdd num (.eqRefl _)).eqTrans (congrAdd (.eqRefl _) den.eqSymm)
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans (ZT.toZ_eq combined)))

/-- Multiplication by a unit preserves nonzeroness and the valuation.
Only the nonzero input or output needs to be known. -/
theorem value_eq_of_unit_mul {p s x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] nonzero s ⋏ ZT.eq (value p s) (ZT.ofNat zero))
    (e : Γ ⊢[PRAAx] rationalEq (multiply s x) y) :
    Γ ⊢[PRAAx]
      (nonzero y ⟶ nonzero x ⋏ ZT.eq (value p x) (value p y)) ⋏
      (nonzero x ⟶ nonzero y ⋏ ZT.eq (value p x) (value p y)) := by
  have back : Γ ⊢[PRAAx] nonzero y ⟶ nonzero x ⋏ ZT.eq (value p x) (value p y) := by
    ipra_enter [hy] with [hp, hu, e]
    have eq := congr_value p _ y hp hy e
    have hx := nonzero_right eq.andE₁
    have prod := value_multiply p s x hp hu.andE₁ hx
    refine .andI hx (ZT.derive ?_)
    rw [← ZT.toZ_eq eq.andE₂, ZT.toZ_eq prod.andE₂, ZT.toZ_add, ZT.toZ_eq hu.andE₂]
    simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.zero_add]
  refine .andI back ?_
  ipra_enter [hx] with [hu, e, back]
  have hy := (nonzero_iff_of_rationalEq e).iffMp (nonzero_multiply hu.andE₁ hx)
  exact .andI hy (back.impE hy).andE₂

#print axioms value_eq_of_unit_mul

/-- The positive half in the finite rational prime product is the
positive part of the same signed exponent. -/
theorem place_factor_value (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] placeFactor p (zabs (numeratorOf x)) (denominatorOf x) ≐
      pw p (monus (value p x).pos (value p x).neg) :=
  congrAp2 powF
    ((congrMul (LeanProofs.IPRA.AnalyticNumberTheory.Valuation.isP_of_prime hp) (.eqRefl _)).eqTrans
      (one_mul _)) (.eqRefl _)

/-- A rational formed from two powers of the same prime has the exact
difference of their exponents as its signed valuation. -/
def ratio (p a b : PTm n) : PTm n := normalize (ZT.ofNat (pw p a)) (pw p b)
ipra_subst ratio

theorem val_prime_power (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (pw p a) ≐ a :=
  val_unique hp.andE₁ (AnalyticNumberTheory.Valuation.pw_pos' (Common.pos_of_two_le hp.andE₁) a)
    ((mul_comm (pw p a) one).eqTrans (one_mul (pw p a))).eqSymm (not_dvd_one hp.andE₁)

theorem value_ratio (p a b : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (ratio p a b) ⋏ ZT.eq (value p (ratio p a b)) (⟨a,b⟩ : ZT n) := by
  have hp1 := le_trans (le_succ_self one) hp.andE₁
  have hb := pw_one_le hp1 b
  have h := value_of_representation p (ratio p a b) _ _ hp
    (le_congr (.eqRefl _) (zabs_ofNat _).eqSymm (pw_one_le hp1 a)) hb
    (normalize_preserves_value _ _ hb)
  have num := (val_congr p (zabs_ofNat (pw p a))).eqTrans (val_prime_power p a hp)
  have den := val_prime_power p b hp
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans
    (ZT.toZ_eq (congrAdd num (.eqRefl b) |>.eqTrans (congrAdd (.eqRefl a) den.eqSymm)) :
      ZT.toZ Γ (⟨val p (zabs (ZT.ofNat (pw p a))), val p (pw p b)⟩ : ZT n) =
        ZT.toZ Γ (⟨a,b⟩ : ZT n))))

/-- The rational unit is nonzero and has valuation zero at every prime. -/
theorem one_value (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero scalarOne ⋏ ZT.eq (value p scalarOne) (ZT.ofNat zero) := by
  have h := value_of_representation p (scalarOne : PTm n) one (ZT.ofNat one) hp
    (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one)) (le_refl one)
    (normalize_preserves_value _ _ (le_refl one))
  have v := (val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)
  have e : Γ ⊢[PRAAx] ZT.eq (⟨val p (zabs (ZT.ofNat one)), val p one⟩ : ZT n) (ZT.ofNat zero) :=
    (congrAdd v (.eqRefl zero)).eqTrans (congrAdd (.eqRefl zero) (val_one hp.andE₁).eqSymm)
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans (ZT.toZ_eq e)))

#print axioms one_value

def powerLaw (p x k : PTm n) : Fm PTm n :=
  nonzero (power x k) ⋏ ZT.eq (value p (power x k)) (ZT.ofNat k * value p x)
ipra_subst powerLaw

theorem nonzero_one : Γ ⊢[PRAAx] nonzero scalarOne :=
  (nonzero_iff_of_representation (le_refl one)
    (normalize_preserves_value (ZT.ofNat one) one (le_refl one))).iffMpr
      (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one))

theorem nonzero_power {a : PTm n} (k : PTm n) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] nonzero (power a k) := by
  have all : Γ ⊢[PRAAx] .all (nonzero (power (Syn.shift a) (var 0))) := by
    ipra_qfind (le_QF _ _) [subst_nonzero, subst_power]
    · ipra_rw [power_zero a] using [subst_nonzero]
      exact nonzero_one
    · ipra_step [ih] with [ha] using [subst_nonzero, subst_power]
      ipra_rw [power_succ _ _] using [subst_nonzero]
      exact nonzero_multiply ih ha
  simpa only [subst_nonzero, subst_power, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k

#print axioms nonzero_one
#print axioms nonzero_power

/-- Arbitrarily many copies of a nonzero rational contribute its
valuation with their numerical multiplicity. -/
theorem value_power (p x k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] powerLaw p x k := by
  have all : Γ ⊢[PRAAx] .all (powerLaw (Syn.shift p) (Syn.shift x) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,trivial⟩) [subst_powerLaw]
    · have h := one_value p hp
      have e := power_zero (Γ := Γ) x
      refine .andI ?_ (ZT.derive ?_)
      · ipra_rw [e] using [subst_nonzero]
        exact h.andE₁
      rw [ZT.toZ_eq (value_eq_congr (.eqRefl p) e), ZT.toZ_eq h.andE₂]
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]
      ring
    · ipra_step [ih] with [hp, hx] using
        [subst_powerLaw, AnalyticNumberTheory.Fermat.subst_prime, subst_nonzero]
      have h := value_multiply _ _ _ hp ih.andE₁ hx
      refine .andI ?_ (ZT.derive ?_)
      · ipra_rw [power_succ _ _] using [subst_nonzero]
        exact h.andE₁
      refine (ZT.toZ_eq (value_eq_congr (.eqRefl _) (power_succ _ _))).trans ?_
      rw [ZT.toZ_eq h.andE₂, ZT.toZ_add, ZT.toZ_eq ih.andE₂]
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_succ, map_add, map_one]
      ring
  simpa only [subst_powerLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k

/-- The negative half is carried separately, preserving cancellation
between local factors above the same rational prime. -/
theorem place_factor_of_value (p x : PTm n) (v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] ZT.eq (value p x) v) :
    Γ ⊢[PRAAx] placeFactor p (zabs (numeratorOf x)) (denominatorOf x) ≐
      pw p (monus v.pos v.neg) :=
  (place_factor_value p x hp).eqTrans (congrAp2 powF (positivePart_congr h) (.eqRefl _))

theorem inverse_place_factor_of_value (p x : PTm n) (v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] ZT.eq (value p x) v) :
    Γ ⊢[PRAAx] placeFactor p (denominatorOf x) (zabs (numeratorOf x)) ≐
      pw p (monus v.neg v.pos) := by
  have e := (congrMul (AnalyticNumberTheory.Valuation.isP_of_prime hp) (.eqRefl _)).eqTrans
    (one_mul (monus (value p x).neg (value p x).pos))
  exact congrAp2 powF (e.eqTrans (negativePart_congr h)) (.eqRefl _)

theorem value_ratio_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (prime (var 0) ⟶ nonzero (ratio (var 0) (var 1) (var 2)) ⋏
      ZT.eq (value (var 0) (ratio (var 0) (var 1) (var 2))) (⟨var 1,var 2⟩ : ZT 3)) :=
  closeUniv 3 (.impI (value_ratio _ _ _ Prf.hyp0))

theorem value_power_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (prime (var 0) ⟶ nonzero (var 1) ⟶ powerLaw (var 0) (var 1) (var 2)) :=
  closeUniv 3 (.impI (.impI (value_power _ _ _ Prf.hyp1 Prf.hyp0)))

theorem value_multiply_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (prime (var 0) ⟶ nonzero (var 1) ⟶ nonzero (var 2) ⟶
      nonzero (multiply (var 1) (var 2)) ⋏
        ZT.eq (value (var 0) (multiply (var 1) (var 2))) (value (var 0) (var 1) + value (var 0) (var 2))) :=
  closeUniv 3 (.impI (.impI (.impI (value_multiply _ _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
