import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralTransfer
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-! # Prime-valuation order, clearing exponents, and minimum-valuation pivot scans

General `p`-adic valuation arithmetic and order theory over canonical rationals:
- `zle` preorder & lattice helpers (`zle_refl`, `zle_trans`, `zle_congr`, `zle_add`, `zle_neg`)
- Valuation laws for `scalarOne`, `negative`, `reciprocal`, and `divide`
- `atLeast p k x` lattice & ultrametric ring/division rules (`atLeast_add`, `atLeast_subtract`,
  `atLeast_multiply`, `atLeast_divide`, `integral_divide_of_le`)
- Minimal nonnegative clearing exponent `clearExp p x` (`clearExp_integral`, `clearExp_neg_exact`,
  `clearExp_sharp`)
- Minimum-valuation finite array scan `minValScan` (proved via `BoundedSyntaxInduction.induction`
  over `BFm`) and 2D matrix pivot scan `minValPivot`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula formula_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_sq zabs_neg)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_add positive_product)
open RationalArgmin (rationalEq denominator_positive)
open RationalArithmetic (add multiply negative represents multiply_guard negative_guard
  negative_value)
open RationalDivision (divide subtract reciprocal reciprocal_guard reciprocal_nonzero
  multiply_reciprocal_right rationalEq_of_eq rationalEq_refl rationalEq_trans
  zabs_eq_zero_of_rationalEq_zero rationalEq_zero_of_zabs_eq_zero negative_rationalEq_congr
  multiply_zero_right rationalEq_multiply_congr)
open RationalDeterminantPrimeIntegral (integral integral_add integral_normalize
  denominator_valuation_zero)
open RationalGaussianEmbedding (scalarZero scalarOne scalar_zero_represents)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalPrimeFactors (factors)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeIntegralTransfer (integral_of_equal)
open RationalPrimeSumFloor (atLeast scale_iff)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value ratio congr_value
  value_of_representation value_multiply value_ratio)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## `zle` and `le` arithmetic helpers -/

theorem zle_refl (u : ZT n) : Γ ⊢[PRAAx] zle u u :=
  Analysis.PolynomialBisection.zle_refl u

theorem zle_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] zle u v) (h₂ : Γ ⊢[PRAAx] zle v w) :
    Γ ⊢[PRAAx] zle u w := by
  refine zle_of_toZ (PTm.monus (v.pos + u.neg) (u.pos + v.neg) +
      PTm.monus (w.pos + v.neg) (v.pos + w.neg)) ?_
  have e₁ := zle_toZ h₁
  have e₂ := zle_toZ h₂
  simp only [Q.mk_add, map_add]
  linear_combination e₁ + e₂

theorem zle_congr {u u' v v' : ZT n} (hu : Γ ⊢[PRAAx] u.eq u') (hv : Γ ⊢[PRAAx] v.eq v')
    (h : Γ ⊢[PRAAx] zle u v) : Γ ⊢[PRAAx] zle u' v' :=
  Analysis.PolynomialBisection.zle_congr (ZT.toZ_eq hu) (ZT.toZ_eq hv) h

theorem zle_add {u u' v v' : ZT n} (h₁ : Γ ⊢[PRAAx] zle u v) (h₂ : Γ ⊢[PRAAx] zle u' v') :
    Γ ⊢[PRAAx] zle (u + u') (v + v') := by
  refine zle_of_toZ (PTm.monus (v.pos + u.neg) (u.pos + v.neg) +
      PTm.monus (v'.pos + u'.neg) (u'.pos + v'.neg)) ?_
  have e₁ := zle_toZ h₁
  have e₂ := zle_toZ h₂
  simp only [ZT.toZ_add, Q.mk_add, map_add]
  linear_combination e₁ + e₂

theorem zle_neg {u v : ZT n} (h : Γ ⊢[PRAAx] zle u v) : Γ ⊢[PRAAx] zle (-v) (-u) := by
  refine zle_of_toZ (PTm.monus (v.pos + u.neg) (u.pos + v.neg)) ?_
  have e := zle_toZ h
  simp only [ZT.toZ_neg]
  linear_combination e

theorem zle_sub_add_iff {u v w : ZT n} (h : Γ ⊢[PRAAx] zle (u + w) v) :
    Γ ⊢[PRAAx] zle u (v - w) := by
  refine zle_of_toZ (PTm.monus (v.pos + (u + w).neg) ((u + w).pos + v.neg)) ?_
  have e := zle_toZ h
  simp only [ZT.toZ_add, ZT.toZ_sub] at e ⊢
  linear_combination e

theorem zle_total (u v : ZT n) : Γ ⊢[PRAAx] (zle u v).or (zle v u) :=
  Analysis.PolynomialBisection.zle_total u v

theorem zle_antisymm {u v : ZT n} (h₁ : Γ ⊢[PRAAx] zle u v) (h₂ : Γ ⊢[PRAAx] zle v u) :
    Γ ⊢[PRAAx] u.eq v :=
  Analysis.PolynomialBisection.zle_antisym h₁ h₂

theorem le_of_add_le_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] le (c + a) (c + b)) :
    Γ ⊢[PRAAx] le a b := by
  have hz : Γ ⊢[PRAAx] zle (ZT.ofNat (c + a)) (ZT.ofNat (c + b)) :=
    le_congr (add_zero _).eqSymm (add_zero _).eqSymm h
  have ha : Γ ⊢[PRAAx] zle (ZT.ofNat a) (ZT.ofNat b) := by
    refine zle_of_toZ (PTm.monus ((ZT.ofNat (c + b)).pos + (ZT.ofNat (c + a)).neg)
      ((ZT.ofNat (c + a)).pos + (ZT.ofNat (c + b)).neg)) ?_
    have e := zle_toZ hz
    simp only [ZT.toZ_ofNat, Q.mk_add, map_add] at e ⊢
    linear_combination e
  exact le_congr (add_zero _) (add_zero _) ha

/-! ## `nonzero` and `val` congruence helpers -/

theorem val_congr {p p' a a' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] val p a ≐ val p' a' := by
  ipra_congr (val (var 0) (var 1) : PTm 2) with [hp, ha] using
    [AnalyticNumberTheory.FactorVector.subst_val]

theorem not_nonzero_of_zabs_eq_zero {x : PTm n} {φ : Fm PTm n}
    (hz : Γ ⊢[PRAAx] zabs (numeratorOf x) ≐ zero) (hnz : Γ ⊢[PRAAx] nonzero x) : Γ ⊢[PRAAx] φ :=
  lt_irrefl zero φ (le_congr (.eqRefl one) hz hnz)

theorem not_nonzero_of_rationalEq_zero {x : PTm n} {φ : Fm PTm n}
    (hz : Γ ⊢[PRAAx] rationalEq x scalarZero) (hnz : Γ ⊢[PRAAx] nonzero x) : Γ ⊢[PRAAx] φ :=
  not_nonzero_of_zabs_eq_zero (zabs_eq_zero_of_rationalEq_zero hz) hnz

theorem not_nonzero_scalarZero {φ : Fm PTm n} (h : Γ ⊢[PRAAx] nonzero scalarZero) : Γ ⊢[PRAAx] φ :=
  not_nonzero_of_rationalEq_zero (rationalEq_refl scalarZero) h

theorem nonzero_of_rationalEq {x y : PTm n} (hy : Γ ⊢[PRAAx] nonzero y)
    (h : Γ ⊢[PRAAx] rationalEq x y) : Γ ⊢[PRAAx] nonzero x :=
  (congr_value two x y prime_two hy h).andE₁

private theorem toZ_numeratorOf_zero_of_zabs_zero {x : PTm n}
    (h : Γ ⊢[PRAAx] zabs (numeratorOf x) ≐ zero) : ZT.toZ Γ (numeratorOf x) = 0 := by
  let u := numeratorOf x
  have eqParts : Γ ⊢[PRAAx] u.pos ≐ u.neg := by
    refine .orE (le_total u.pos u.neg) ?_ ?_
    · let Δ := le u.pos u.neg :: Γ
      have hw : Δ ⊢[PRAAx] zabs u ≐ zero := h.wk
      have h2 := natEq (congrMul hw hw)
      have sp := eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le u.pos u.neg)
      have hsq : Δ ⊢[PRAAx] PTm.monus u.neg u.pos * PTm.monus u.neg u.pos ≐ zero * zero := by
        apply deriveNat
        have h1 := zabs_sq (Γ := Δ) u
        have h3 := natEq sp
        simp only [Q.mk_mul, map_mul, Q.mk_zero, map_zero] at h1 h2
        rw [h2] at h1
        have zu : ZT.toZ Δ u = -(Groth.ι (Q.mk Δ (PTm.monus u.neg u.pos))) := by
          simp only [ZT.toZ, Q.mk_add, map_add] at h3 ⊢
          linear_combination -h3
        rw [zu] at h1
        have hs : Groth.ι (Q.mk Δ (PTm.monus u.neg u.pos)) *
            Groth.ι (Q.mk Δ (PTm.monus u.neg u.pos)) = 0 := by
          linear_combination -h1
        simpa [Q.mk_mul, map_mul, Q.mk_zero, map_zero] using hs
      have dz : Δ ⊢[PRAAx] PTm.monus u.neg u.pos ≐ zero :=
        le_antisymm (Common.le_of_sq_le (le_congr (.eqRefl _) hsq (le_refl _))) (zero_le _)
      exact (sp.eqTrans (congrAdd (.eqRefl _) dz)).eqTrans (add_zero _) |>.eqSymm
    · let Δ := le u.neg u.pos :: Γ
      have hw : Δ ⊢[PRAAx] zabs u ≐ zero := h.wk
      have h2 := natEq (congrMul hw hw)
      have sp := eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le u.neg u.pos)
      have hsq : Δ ⊢[PRAAx] PTm.monus u.pos u.neg * PTm.monus u.pos u.neg ≐ zero * zero := by
        apply deriveNat
        have h1 := zabs_sq (Γ := Δ) u
        have h3 := natEq sp
        simp only [Q.mk_mul, map_mul, Q.mk_zero, map_zero] at h1 h2
        rw [h2] at h1
        have zu : ZT.toZ Δ u = Groth.ι (Q.mk Δ (PTm.monus u.pos u.neg)) := by
          simp only [ZT.toZ, Q.mk_add, map_add] at h3 ⊢
          linear_combination h3
        rw [zu] at h1
        have hs : Groth.ι (Q.mk Δ (PTm.monus u.pos u.neg)) *
            Groth.ι (Q.mk Δ (PTm.monus u.pos u.neg)) = 0 := by
          linear_combination -h1
        simpa [Q.mk_mul, map_mul, Q.mk_zero, map_zero] using hs
      have dz : Δ ⊢[PRAAx] PTm.monus u.pos u.neg ≐ zero :=
        le_antisymm (Common.le_of_sq_le (le_congr (.eqRefl _) hsq (le_refl _))) (zero_le _)
      exact (sp.eqTrans (congrAdd (.eqRefl _) dz)).eqTrans (add_zero _)
  have hnat := natEq eqParts
  change Groth.ι (Q.mk Γ u.pos) = Groth.ι (Q.mk Γ u.neg) at hnat
  simp only [ZT.toZ]
  linear_combination hnat

theorem nonzero_negative {a : PTm n} (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] nonzero (negative a) := by
  have hzu : Γ ⊢[PRAAx] le one (zabs (-(numeratorOf a))) :=
    le_congr (.eqRefl one) (zabs_neg (numeratorOf a)).eqSymm ha
  exact (value_of_representation two (negative a) (denominatorOf a) (-(numeratorOf a)) prime_two
    hzu (denominator_positive a) (negative_value a)).andE₁

theorem nonzero_of_nonzero_negative {a : PTm n} (h : Γ ⊢[PRAAx] nonzero (negative a)) :
    Γ ⊢[PRAAx] nonzero a := by
  refine .orE (zero_or_succ (zabs (numeratorOf a))) ?_ ?_
  · let Δ := (zabs (numeratorOf a) ≐ zero) :: Γ
    have hrz : Δ ⊢[PRAAx] rationalEq a scalarZero := rationalEq_zero_of_zabs_eq_zero Prf.hyp0
    have neg0 : Δ ⊢[PRAAx] negative (scalarZero : PTm n) ≐ scalarZero := by
      refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (negative_guard _)
        (normalize_well_formed _ _ (le_refl one)) (negative_value scalarZero)
        (normalize_preserves_value (ZT.ofNat zero) one (le_refl one))
        (denominator_positive scalarZero) (le_refl one) ?_
      have h0 : ZT.toZ Δ (numeratorOf (scalarZero : PTm n)) = 0 := by
        have p := ZT.toZ_eq (scalar_zero_represents (Γ := Δ) one)
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_one, map_one] at p
        linear_combination -p
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_one, map_one, h0]
      ring
    have hrnz : Δ ⊢[PRAAx] rationalEq (negative a) scalarZero :=
      rationalEq_trans (rationalEq_of_eq (negative_rationalEq_congr hrz)) (rationalEq_of_eq neg0)
    exact not_nonzero_of_rationalEq_zero hrnz h.wk
  · exact Order.zero_lt_of_eq_succ Prf.hyp0

theorem nonzero_divide {a b : PTm n} (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] nonzero (divide a b) :=
  (value_multiply two a (reciprocal b) prime_two ha (reciprocal_nonzero b hb)).andE₁

theorem nonzero_of_nonzero_divide {a b : PTm n} (h : Γ ⊢[PRAAx] nonzero (divide a b)) :
    Γ ⊢[PRAAx] nonzero a ⋏ nonzero b := by
  have f := factors a (reciprocal b) h
  have hb : Γ ⊢[PRAAx] nonzero b := by
    refine .orE (zero_or_succ (zabs (numeratorOf b))) ?_ ?_
    · let Δ := (zabs (numeratorOf b) ≐ zero) :: Γ
      have hrec : Δ ⊢[PRAAx] reciprocal b ≐ scalarZero := by
        refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (reciprocal_guard b)
          (normalize_well_formed _ _ (le_refl one))
          (normalize_preserves_value _ _ (Common.one_le_succ _))
          (normalize_preserves_value (ZT.ofNat zero) one (le_refl one))
          (Common.one_le_succ _) (le_refl one) ?_
        apply ZT.derive
        have hz := toZ_numeratorOf_zero_of_zabs_zero (x := b) (Γ := Δ) Prf.hyp0
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_one, map_one, hz]
        ring
      exact not_nonzero_of_rationalEq_zero (rationalEq_of_eq hrec) (f.andE₂.wk : Δ ⊢[PRAAx] _)
    · exact Order.zero_lt_of_eq_succ Prf.hyp0
  exact .andI f.andE₁ hb

/-! ## Valuation laws for `scalarOne`, `negative`, `reciprocal`, and `divide` -/

theorem value_one (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero scalarOne ⋏ (value p scalarOne).eq (ZT.ofNat zero) := by
  have rep : Γ ⊢[PRAAx] represents scalarOne (ZT.ofNat one) one :=
    normalize_preserves_value (ZT.ofNat one) one (le_refl one)
  have h1 : Γ ⊢[PRAAx] le one (zabs (ZT.ofNat one)) :=
    le_congr (.eqRefl one) (zabs_ofNat one).eqSymm (le_refl one)
  have vr := value_of_representation p scalarOne one (ZT.ofNat one) hp h1 (le_refl one) rep
  have v1 : Γ ⊢[PRAAx] val p (zabs (ZT.ofNat one)) ≐ val p one :=
    val_congr (.eqRefl p) (zabs_ofNat one)
  have veq : Γ ⊢[PRAAx] (value p scalarOne).eq (ZT.ofNat zero) := by
    apply ZT.derive
    have e1 := ZT.toZ_eq vr.andE₂
    have e2 := natEq v1
    rw [ZT.toZ_ofNat]
    simp only [ZT.toZ, Q.mk_zero, map_zero] at e1 ⊢
    linear_combination e1 + e2
  exact .andI vr.andE₁ veq

theorem value_negative (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] nonzero (negative a) ⋏ (value p (negative a)).eq (value p a) := by
  have hzu : Γ ⊢[PRAAx] le one (zabs (-(numeratorOf a))) :=
    le_congr (.eqRefl one) (zabs_neg (numeratorOf a)).eqSymm ha
  have vr := value_of_representation p (negative a) (denominatorOf a) (-(numeratorOf a)) hp
    hzu (denominator_positive a) (negative_value a)
  have vc : Γ ⊢[PRAAx] val p (zabs (-(numeratorOf a))) ≐ val p (zabs (numeratorOf a)) :=
    val_congr (.eqRefl p) (zabs_neg (numeratorOf a))
  have veq : Γ ⊢[PRAAx] (value p (negative a)).eq (value p a) := by
    apply ZT.derive
    have e1 := ZT.toZ_eq vr.andE₂
    have e2 := natEq vc
    simp only [ZT.toZ, value] at e1 ⊢
    linear_combination e1 + e2
  exact .andI vr.andE₁ veq

theorem value_reciprocal (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] nonzero (reciprocal a) ⋏ (value p (reciprocal a)).eq (-(value p a)) := by
  have hrnz : Γ ⊢[PRAAx] nonzero (reciprocal a) := reciprocal_nonzero a ha
  have vMul := value_multiply p a (reciprocal a) hp ha hrnz
  have vOne := value_one p hp
  have vEqOne := congr_value p (multiply a (reciprocal a)) scalarOne hp vOne.andE₁
    (rationalEq_of_eq (multiply_reciprocal_right a ha))
  have veq : Γ ⊢[PRAAx] (value p (reciprocal a)).eq (-(value p a)) := by
    apply ZT.derive
    have eMul := ZT.toZ_eq vMul.andE₂
    have eEq := ZT.toZ_eq vEqOne.andE₂
    have eOne := ZT.toZ_eq vOne.andE₂
    simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero, map_zero] at eMul eEq eOne ⊢
    linear_combination -eMul + eEq + eOne
  exact .andI hrnz veq

theorem value_divide (p a b : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] nonzero a)
    (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] nonzero (divide a b) ⋏ (value p (divide a b)).eq (value p a - value p b) := by
  have hr := value_reciprocal p b hp hb
  have vm := value_multiply p a (reciprocal b) hp ha hr.andE₁
  have veq : Γ ⊢[PRAAx] (value p (divide a b)).eq (value p a - value p b) := by
    apply ZT.derive
    have eM := ZT.toZ_eq vm.andE₂
    have eR := ZT.toZ_eq hr.andE₂
    simp only [divide, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg] at eM eR ⊢
    linear_combination eM + eR
  exact .andI vm.andE₁ veq

/-! ## `atLeast` lattice and ring/field/integrality laws -/

theorem atLeast_mono {p x : PTm n} {k l : ZT n} (hkl : Γ ⊢[PRAAx] zle k l)
    (hx : Γ ⊢[PRAAx] atLeast p l x) : Γ ⊢[PRAAx] atLeast p k x :=
  .impI (zle_trans hkl.wk (.impE hx.wk Prf.hyp0))

theorem atLeast_congr_bound {p x : PTm n} {k l : ZT n} (hkl : Γ ⊢[PRAAx] k.eq l)
    (hx : Γ ⊢[PRAAx] atLeast p l x) : Γ ⊢[PRAAx] atLeast p k x :=
  .impI (zle_congr hkl.wk.eqSymm (ZT.derive rfl) (.impE hx.wk Prf.hyp0))

theorem atLeast_zero_of_integral {p x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) : Γ ⊢[PRAAx] atLeast p (ZT.ofNat zero) x := by
  refine .impI ?_
  let Δ := nonzero x :: Γ
  have dv0 := denominator_valuation_zero p x (hp.wk : Δ ⊢[PRAAx] prime p) (hx.wk : Δ ⊢[PRAAx] integral p x)
  refine zle_of_toZ (val p (zabs (numeratorOf x))) ?_
  have ed := natEq dv0
  rw [ZT.toZ_ofNat]
  simp only [ZT.toZ, value, Q.mk_zero, map_zero] at ed ⊢
  linear_combination ed

theorem atLeast_scalarZero (p : PTm n) (k : ZT n) : Γ ⊢[PRAAx] atLeast p k scalarZero :=
  .impI (not_nonzero_scalarZero Prf.hyp0)

theorem atLeast_of_rationalEq_zero (p x : PTm n) (k : ZT n)
    (h : Γ ⊢[PRAAx] rationalEq x scalarZero) : Γ ⊢[PRAAx] atLeast p k x :=
  .impI (not_nonzero_of_rationalEq_zero h.wk Prf.hyp0)

theorem atLeast_negative {p x : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] atLeast p k x) : Γ ⊢[PRAAx] atLeast p k (negative x) := by
  refine .impI ?_
  have hnx : (nonzero (negative x) :: Γ) ⊢[PRAAx] nonzero x :=
    nonzero_of_nonzero_negative Prf.hyp0
  have hv := (value_negative p x hp.wk hnx).andE₂
  exact zle_congr (ZT.derive rfl) hv.eqSymm (.impE hx.wk hnx)

theorem atLeast_add {p x y : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] atLeast p k x) (hy : Γ ⊢[PRAAx] atLeast p k y) :
    Γ ⊢[PRAAx] atLeast p k (add x y) := by
  let r := ratio p k.neg k.pos
  have hix : Γ ⊢[PRAAx] integral p (multiply r x) := (scale_iff p x k hp).iffMp hx
  have hiy : Γ ⊢[PRAAx] integral p (multiply r y) := (scale_iff p y k hp).iffMp hy
  have hisum : Γ ⊢[PRAAx] integral p (add (multiply r x) (multiply r y)) :=
    integral_add p _ _ hp hix hiy
  have hi : Γ ⊢[PRAAx] integral p (multiply r (add x y)) :=
    integral_of_equal p _ _ hp (multiply_guard r (add x y))
      (rationalEq_of_eq (multiply_add r x y)) hisum
  exact (scale_iff p (add x y) k hp).iffMpr hi

theorem atLeast_subtract {p x y : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] atLeast p k x) (hy : Γ ⊢[PRAAx] atLeast p k y) :
    Γ ⊢[PRAAx] atLeast p k (subtract x y) :=
  atLeast_add hp hx (atLeast_negative hp hy)

theorem atLeast_multiply {p x y : PTm n} {k l : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] atLeast p k x) (hy : Γ ⊢[PRAAx] atLeast p l y) :
    Γ ⊢[PRAAx] atLeast p (k + l) (multiply x y) := by
  refine .impI ?_
  let Δ := nonzero (multiply x y) :: Γ
  have f := factors x y (Prf.hyp0 : Δ ⊢[PRAAx] nonzero (multiply x y))
  have hkx := Prf.impE (hx.wk : Δ ⊢[PRAAx] _) f.andE₁
  have hly := Prf.impE (hy.wk : Δ ⊢[PRAAx] _) f.andE₂
  have vm := (value_multiply p x y (hp.wk : Δ ⊢[PRAAx] _) f.andE₁ f.andE₂).andE₂
  exact zle_congr (ZT.derive rfl) vm.eqSymm (zle_add hkx hly)

/-- Multiplication by a locally integral rational preserves a valuation lower bound. -/
theorem atLeast_multiply_integral {p x y : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] atLeast p k x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] atLeast p k (multiply x y) := by
  refine atLeast_congr_bound ?_ (atLeast_multiply hp hx (atLeast_zero_of_integral hp hy))
  exact ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero])

theorem atLeast_divide {p a b : PTm n} {k l : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] nonzero b) (ha : Γ ⊢[PRAAx] atLeast p k a)
    (hvb : Γ ⊢[PRAAx] zle (value p b) l) : Γ ⊢[PRAAx] atLeast p (k - l) (divide a b) := by
  refine .impI ?_
  let Δ := nonzero (divide a b) :: Γ
  have hna : Δ ⊢[PRAAx] nonzero a :=
    (factors a (reciprocal b) (Prf.hyp0 : Δ ⊢[PRAAx] nonzero (divide a b))).andE₁
  have hka := Prf.impE (ha.wk : Δ ⊢[PRAAx] _) hna
  have vd := (value_divide p a b (hp.wk : Δ ⊢[PRAAx] _) hna (hb.wk : Δ ⊢[PRAAx] _)).andE₂
  have hdiff : Δ ⊢[PRAAx] zle (k - l) (value p a - value p b) :=
    zle_add hka (zle_neg (hvb.wk : Δ ⊢[PRAAx] _))
  exact zle_congr (ZT.derive rfl) vd.eqSymm hdiff

theorem atLeast_divide_exact {p a b : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] nonzero b) (ha : Γ ⊢[PRAAx] atLeast p k a) :
    Γ ⊢[PRAAx] atLeast p (k - value p b) (divide a b) :=
  atLeast_divide hp hb ha (zle_refl (value p b))

theorem integral_divide_of_le {p a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] nonzero b) (ha : Γ ⊢[PRAAx] atLeast p (value p b) a) :
    Γ ⊢[PRAAx] integral p (divide a b) := by
  have hd : Γ ⊢[PRAAx] atLeast p (value p b - value p b) (divide a b) :=
    atLeast_divide_exact hp hb ha
  have hz : Γ ⊢[PRAAx] atLeast p (ZT.ofNat zero) (divide a b) :=
    atLeast_congr_bound (ZT.derive (by simp [ZT.toZ_sub, ZT.toZ_ofNat])) hd
  exact integral_of_nonnegative p (divide a b) hp (multiply_guard a (reciprocal b)) hz

theorem integral_divide_of_atLeast {p a b : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] nonzero b) (ha : Γ ⊢[PRAAx] atLeast p k a)
    (hk : Γ ⊢[PRAAx] zle (value p b) k) : Γ ⊢[PRAAx] integral p (divide a b) :=
  integral_divide_of_le hp hb (atLeast_mono hk ha)

/-! ## Minimal nonnegative clearing exponent `clearExp` -/

/-- Boolean indicator (`1` if `m ≥ 1`, `0` if `m = 0`). -/
def nzBit (m : PTm n) : PTm n := PTm.monus one (PTm.monus one m)

@[simp] theorem subst_nzBit {l : ℕ} (σ : Fin n → PTm l) (m : PTm n) :
    Syn.subst σ (nzBit m) = nzBit (Syn.subst σ m) := by
  simp only [nzBit, PTm.subst_monus, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- Minimal nonnegative exponent `e` such that `p^e * x` is `p`-integral (`0` when `x = 0`
or `v_p(x) ≥ 0`, and `-v_p(x)` when `x ≠ 0` and `v_p(x) < 0`). -/
def clearExp (p x : PTm n) : PTm n :=
  nzBit (zabs (numeratorOf x)) * PTm.monus (value p x).neg (value p x).pos

@[simp] theorem subst_clearExp {l : ℕ} (σ : Fin n → PTm l) (p x : PTm n) :
    Syn.subst σ (clearExp p x) = clearExp (Syn.subst σ p) (Syn.subst σ x) := by
  have hv := subst_value σ p x
  have hp : Syn.subst σ (value p x).pos = (value (Syn.subst σ p) (Syn.subst σ x)).pos := by
    simpa only [ZT.subst] using congrArg ZT.pos hv
  have hn : Syn.subst σ (value p x).neg = (value (Syn.subst σ p) (Syn.subst σ x)).neg := by
    simpa only [ZT.subst] using congrArg ZT.neg hv
  simp only [clearExp, PTm.subst_mul, subst_nzBit, LeanProofs.IPRA.Foundations.GapDecision.subst_zabs,
    subst_numeratorOf, PTm.subst_monus, hp, hn]

private theorem nzBit_zero {m : PTm n} (h : Γ ⊢[PRAAx] m ≐ zero) :
    Γ ⊢[PRAAx] nzBit m ≐ zero := by
  have hm : Γ ⊢[PRAAx] PTm.monus one m ≐ one :=
    (congrMonus (.eqRefl one) h).eqTrans (monus_zero one)
  exact (congrMonus (.eqRefl one) hm).eqTrans (monus_self one)

private theorem nzBit_pos {m : PTm n} (h : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] nzBit m ≐ one :=
  (congrMonus (.eqRefl one) h).eqTrans (monus_zero one)

theorem clearExp_zero_of_zabs_zero {p x : PTm n} (h : Γ ⊢[PRAAx] zabs (numeratorOf x) ≐ zero) :
    Γ ⊢[PRAAx] clearExp p x ≐ zero := by
  have hb := nzBit_zero h
  exact (congrMul hb (.eqRefl _)).eqTrans (zero_mul _)

theorem clearExp_zero_of_eq_zero {p x : PTm n} (h : Γ ⊢[PRAAx] rationalEq x scalarZero) :
    Γ ⊢[PRAAx] clearExp p x ≐ zero :=
  clearExp_zero_of_zabs_zero (zabs_eq_zero_of_rationalEq_zero h)

theorem clearExp_eq_monus_of_nonzero {p x : PTm n} (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] clearExp p x ≐ PTm.monus (value p x).neg (value p x).pos := by
  have hb := nzBit_pos hx
  exact (congrMul hb (.eqRefl _)).eqTrans (one_mul _)

theorem clearExp_neg_exact {p x : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] nonzero x)
    (hle : Γ ⊢[PRAAx] zle (value p x) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] nonzero (multiply (ratio p (clearExp p x) zero) x) ⋏
      (value p (multiply (ratio p (clearExp p x) zero) x)).eq (ZT.ofNat zero) := by
  have vr := value_ratio p (clearExp p x) zero hp
  have vm := value_multiply p (ratio p (clearExp p x) zero) x hp vr.andE₁ hx
  have hle_nat : Γ ⊢[PRAAx] le (value p x).pos (value p x).neg :=
    le_congr (add_zero _) (zero_add _) hle
  have hce := clearExp_eq_monus_of_nonzero (p := p) hx
  have veq : Γ ⊢[PRAAx] (value p (multiply (ratio p (clearExp p x) zero) x)).eq (ZT.ofNat zero) := by
    apply ZT.derive
    have eM := ZT.toZ_eq vm.andE₂
    have eR := ZT.toZ_eq vr.andE₂
    have eC := natEq hce
    have eSplit := natEq (eq_add_of_le hle_nat)
    rw [ZT.toZ_add] at eM
    rw [ZT.toZ_ofNat]
    simp only [ZT.toZ, Q.mk_zero, map_zero] at eM eR ⊢
    simp only [Q.mk_add, map_add] at eSplit
    linear_combination eM + eR + eC - eSplit
  exact .andI vm.andE₁ veq

private theorem rem_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a')
    (hb : Γ ⊢[PRAAx] b ≐ b') : Γ ⊢[PRAAx] rem a b ≐ rem a' b' :=
  congrAp2 remF ha hb

theorem not_dvd_one_of_prime {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] neg (dvd p one) := by
  refine .impI ?_
  let Δ := (dvd p one) :: Γ
  have h2p : Δ ⊢[PRAAx] le two p := (hp.wk : Δ ⊢[PRAAx] prime p).andE₁
  have ps : Δ ⊢[PRAAx] p ≐ (PTm.pred p).succ :=
    Common.pos_of_one_le (le_trans (le_succ_self one) h2p)
  have hdvd : Δ ⊢[PRAAx] dvd (PTm.pred p).succ one :=
    (rem_congr (.eqRefl one) ps).eqSymm.eqTrans Prf.hyp0
  have h1p : Δ ⊢[PRAAx] le (PTm.pred p).succ one :=
    dvd_le hdvd (Common.pos_of_one_le (le_refl one))
  have h21 : Δ ⊢[PRAAx] le two one := le_trans h2p (le_congr ps.eqSymm (.eqRefl one) h1p)
  exact lt_irrefl one Fm.bot h21

theorem integral_ratio_zero (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (ratio p a zero) := by
  have hp0 : Γ ⊢[PRAAx] pw p zero ≐ one := pw_zero p
  have hle1 : Γ ⊢[PRAAx] le one (pw p zero) := le_congr (.eqRefl one) hp0.eqSymm (le_refl one)
  have hnd : Γ ⊢[PRAAx] neg (dvd p (pw p zero)) := by
    refine .impI ?_
    have h1 : (dvd p (pw p zero) :: Γ) ⊢[PRAAx] dvd p one :=
      (rem_congr hp0.wk.eqSymm (.eqRefl p)).eqTrans Prf.hyp0
    exact .impE (not_dvd_one_of_prime hp).wk h1
  exact integral_normalize p (pw p zero) (ZT.ofNat (pw p a)) hp hle1 hnd

theorem clearExp_integral (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (multiply (ratio p (clearExp p x) zero) x) := by
  refine .orE (zero_or_succ (zabs (numeratorOf x))) ?_ ?_
  · let Δ := (zabs (numeratorOf x) ≐ zero) :: Γ
    have hrz : Δ ⊢[PRAAx] rationalEq x scalarZero := rationalEq_zero_of_zabs_eq_zero Prf.hyp0
    have hprod0 : Δ ⊢[PRAAx] rationalEq (multiply (ratio p (clearExp p x) zero) x) scalarZero :=
      rationalEq_trans
        (rationalEq_multiply_congr (rationalEq_refl _) hrz)
        (rationalEq_of_eq (multiply_zero_right _))
    have hi0 : Δ ⊢[PRAAx] integral p scalarZero :=
      integral_normalize p one (ZT.ofNat zero) hp.wk (le_refl one) (not_dvd_one_of_prime hp.wk)
    exact integral_of_equal p _ scalarZero hp.wk (multiply_guard _ _) hprod0 hi0
  · let Δ := (zabs (numeratorOf x) ≐ (PTm.pred (zabs (numeratorOf x))).succ) :: Γ
    have hx : Δ ⊢[PRAAx] nonzero x := Order.zero_lt_of_eq_succ Prf.hyp0
    have ha : Δ ⊢[PRAAx] atLeast p { pos := zero, neg := clearExp p x } x := by
      refine .impI ?_
      let Δ' := nonzero x :: Δ
      have hce := clearExp_eq_monus_of_nonzero (p := p) (hx.wk : Δ' ⊢[PRAAx] nonzero x)
      have hle : Δ' ⊢[PRAAx]
          le (value p x).neg ((value p x).pos + PTm.monus (value p x).neg (value p x).pos) :=
        Common.le_add_monus (value p x).neg (value p x).pos
      have hle' := le_congr (.eqRefl _) (congrAdd (.eqRefl _) hce.eqSymm) hle
      exact le_congr (zero_add _).eqSymm (.eqRefl _) hle'
    exact (scale_iff p x { pos := zero, neg := clearExp p x } hp.wk).iffMp ha

theorem clearExp_sharp (p x k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] integral p (multiply (ratio p k zero) x)) :
    Γ ⊢[PRAAx] le (clearExp p x) k := by
  refine .orE (zero_or_succ (zabs (numeratorOf x))) ?_ ?_
  · let Δ := (zabs (numeratorOf x) ≐ zero) :: Γ
    have hce := clearExp_zero_of_zabs_zero (p := p) (Prf.hyp0 : Δ ⊢[PRAAx] zabs (numeratorOf x) ≐ zero)
    exact le_congr hce.eqSymm (.eqRefl k) (zero_le k)
  · let Δ := (zabs (numeratorOf x) ≐ (PTm.pred (zabs (numeratorOf x))).succ) :: Γ
    have hx : Δ ⊢[PRAAx] nonzero x := Order.zero_lt_of_eq_succ Prf.hyp0
    have ha : Δ ⊢[PRAAx] atLeast p { pos := zero, neg := k } x :=
      (scale_iff p x { pos := zero, neg := k } hp.wk).iffMpr hk.wk
    have hz : Δ ⊢[PRAAx] zle { pos := zero, neg := k } (value p x) := .impE ha hx
    have hle : Δ ⊢[PRAAx] le (value p x).neg ((value p x).pos + k) :=
      le_congr (zero_add _) (.eqRefl _) hz
    have hmonus : Δ ⊢[PRAAx] le (PTm.monus (value p x).neg (value p x).pos) k := by
      refine .orE (le_total (value p x).neg (value p x).pos) ?_ ?_
      · exact le_congr (Prf.hyp0 : (le (value p x).neg (value p x).pos :: Δ) ⊢[PRAAx] _).eqSymm
          (.eqRefl k) (zero_le k)
      · let Δ' := le (value p x).pos (value p x).neg :: Δ
        have sp : Δ' ⊢[PRAAx] (value p x).neg ≐ (value p x).pos +
            PTm.monus (value p x).neg (value p x).pos :=
          eq_add_of_le Prf.hyp0
        have hle' : Δ' ⊢[PRAAx] le ((value p x).pos + PTm.monus (value p x).neg (value p x).pos)
            ((value p x).pos + k) :=
          le_congr sp (.eqRefl _) hle.wk
        exact le_of_add_le_add_left hle'
    exact le_congr (clearExp_eq_monus_of_nonzero (p := p) hx).eqSymm (.eqRefl k) hmonus

/-! ## Minimum-valuation selection and pivot scan -/

/-- Select index `ib` when `b ≠ 0` and either `a = 0` or `v_p(b) < v_p(a)`; otherwise `ia`. -/
def chooseMinVal (p a b ia ib : PTm n) : PTm n :=
  let nzA := nzBit (zabs (numeratorOf a))
  let nzB := nzBit (zabs (numeratorOf b))
  let ltVal := nzBit (PTm.monus ((value p a).pos + (value p b).neg) ((value p b).pos + (value p a).neg))
  let takeB := nzB * nzBit (PTm.monus one nzA + ltVal)
  Foundations.GuardedTotalization.sel takeB ib ia

@[simp] theorem subst_chooseMinVal {l : ℕ} (σ : Fin n → PTm l) (p a b ia ib : PTm n) :
    Syn.subst σ (chooseMinVal p a b ia ib) =
      chooseMinVal (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ b)
        (Syn.subst σ ia) (Syn.subst σ ib) := by
  have ha := subst_value σ p a
  have hb := subst_value σ p b
  have hap : Syn.subst σ (value p a).pos = (value (Syn.subst σ p) (Syn.subst σ a)).pos := by
    simpa only [ZT.subst] using congrArg ZT.pos ha
  have han : Syn.subst σ (value p a).neg = (value (Syn.subst σ p) (Syn.subst σ a)).neg := by
    simpa only [ZT.subst] using congrArg ZT.neg ha
  have hbp : Syn.subst σ (value p b).pos = (value (Syn.subst σ p) (Syn.subst σ b)).pos := by
    simpa only [ZT.subst] using congrArg ZT.pos hb
  have hbn : Syn.subst σ (value p b).neg = (value (Syn.subst σ p) (Syn.subst σ b)).neg := by
    simpa only [ZT.subst] using congrArg ZT.neg hb
  have hna' : PTm.monus (Syn.subst σ (numeratorOf a).pos) (Syn.subst σ (numeratorOf a).neg) +
      PTm.monus (Syn.subst σ (numeratorOf a).neg) (Syn.subst σ (numeratorOf a).pos) =
      zabs (numeratorOf (Syn.subst σ a)) := by
    have hna : Syn.subst σ (zabs (numeratorOf a)) = zabs (numeratorOf (Syn.subst σ a)) := by
      rw [LeanProofs.IPRA.Foundations.GapDecision.subst_zabs, subst_numeratorOf]
    simpa only [PTm.subst_add, PTm.subst_monus] using hna
  have hnb' : PTm.monus (Syn.subst σ (numeratorOf b).pos) (Syn.subst σ (numeratorOf b).neg) +
      PTm.monus (Syn.subst σ (numeratorOf b).neg) (Syn.subst σ (numeratorOf b).pos) =
      zabs (numeratorOf (Syn.subst σ b)) := by
    have hnb : Syn.subst σ (zabs (numeratorOf b)) = zabs (numeratorOf (Syn.subst σ b)) := by
      rw [LeanProofs.IPRA.Foundations.GapDecision.subst_zabs, subst_numeratorOf]
    simpa only [PTm.subst_add, PTm.subst_monus] using hnb
  simp only [chooseMinVal, Foundations.GuardedTotalization.sel, PTm.subst_add, PTm.subst_mul,
    PTm.subst_monus, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_nzBit]
  rw [hna', hnb', hap, han, hbp, hbn]

private theorem nzBit_cases (m : PTm n) : Γ ⊢[PRAAx] (nzBit m ≐ zero) ⋎ (nzBit m ≐ one) := by
  refine .orE (zero_or_succ m) ?_ ?_
  · exact .orI₁ (nzBit_zero Prf.hyp0)
  · exact .orI₂ (nzBit_pos (Order.zero_lt_of_eq_succ Prf.hyp0))

private theorem chooseMinVal_take_cases (p a b : PTm n) :
    let nzA := nzBit (zabs (numeratorOf a))
    let nzB := nzBit (zabs (numeratorOf b))
    let ltVal := nzBit (PTm.monus ((value p a).pos + (value p b).neg) ((value p b).pos + (value p a).neg))
    let takeB := nzB * nzBit (PTm.monus one nzA + ltVal)
    Γ ⊢[PRAAx] (takeB ≐ zero) ⋎ (takeB ≐ one) := by
  intro nzA nzB ltVal takeB
  refine .orE (nzBit_cases (zabs (numeratorOf b))) ?_ ?_
  · exact .orI₁ ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))
  · let Δ₁ := (nzB ≐ one) :: Γ
    let c := PTm.monus one nzA + ltVal
    refine .orE (nzBit_cases c) ?_ ?_
    · let Δ₂ := (nzBit c ≐ zero) :: Δ₁
      have h0 : Δ₂ ⊢[PRAAx] nzB * nzBit c ≐ zero :=
        (congrMul (Prf.hyp0 : Δ₁ ⊢[PRAAx] nzB ≐ one).wk (Prf.hyp0 : Δ₂ ⊢[PRAAx] nzBit c ≐ zero)).eqTrans
          (one_mul zero)
      exact .orI₁ h0
    · let Δ₂ := (nzBit c ≐ one) :: Δ₁
      have h1 : Δ₂ ⊢[PRAAx] nzB * nzBit c ≐ one :=
        (congrMul (Prf.hyp0 : Δ₁ ⊢[PRAAx] nzB ≐ one).wk (Prf.hyp0 : Δ₂ ⊢[PRAAx] nzBit c ≐ one)).eqTrans
          (one_mul one)
      exact .orI₂ h1

theorem chooseMinVal_congr {p p' a a' b b' ia ia' ib ib' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (hia : Γ ⊢[PRAAx] ia ≐ ia') (hib : Γ ⊢[PRAAx] ib ≐ ib') :
    Γ ⊢[PRAAx] chooseMinVal p a b ia ib ≐ chooseMinVal p' a' b' ia' ib' := by
  ipra_congr (chooseMinVal (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hp, ha, hb, hia, hib] using [subst_chooseMinVal]

theorem chooseMinVal_bound {p a b ia ib K : PTm n}
    (hia : Γ ⊢[PRAAx] lt ia K) (hib : Γ ⊢[PRAAx] lt ib K) :
    Γ ⊢[PRAAx] lt (chooseMinVal p a b ia ib) K := by
  let nzA := nzBit (zabs (numeratorOf a))
  let nzB := nzBit (zabs (numeratorOf b))
  let ltVal := nzBit (PTm.monus ((value p a).pos + (value p b).neg) ((value p b).pos + (value p a).neg))
  let takeB := nzB * nzBit (PTm.monus one nzA + ltVal)
  refine .orE (chooseMinVal_take_cases p a b) ?_ ?_
  · let Δ := (takeB ≐ zero) :: Γ
    have he := Foundations.GuardedTotalization.sel_zero (a := ib) (d := ia) (Prf.hyp0 : Δ ⊢[PRAAx] takeB ≐ zero)
    exact lt_congr he.eqSymm (.eqRefl K) hia.wk
  · let Δ := (takeB ≐ one) :: Γ
    have he := Foundations.GuardedTotalization.sel_one (a := ib) (d := ia) (Prf.hyp0 : Δ ⊢[PRAAx] takeB ≐ one)
    exact lt_congr he.eqSymm (.eqRefl K) hib.wk

private theorem chooseMinVal_eq_left_of_zabs_zero {p a b ia ib : PTm n}
    (hzB : Γ ⊢[PRAAx] zabs (numeratorOf b) ≐ zero) :
    Γ ⊢[PRAAx] chooseMinVal p a b ia ib ≐ ia := by
  let nzA := nzBit (zabs (numeratorOf a))
  let ltVal := nzBit (PTm.monus ((value p a).pos + (value p b).neg) ((value p b).pos + (value p a).neg))
  let rhs := nzBit (PTm.monus one nzA + ltVal)
  have hb0 : Γ ⊢[PRAAx] nzBit (zabs (numeratorOf b)) ≐ zero := nzBit_zero hzB
  have ht0 : Γ ⊢[PRAAx] nzBit (zabs (numeratorOf b)) * rhs ≐ zero :=
    (congrMul hb0 (.eqRefl rhs)).eqTrans (zero_mul rhs)
  exact Foundations.GuardedTotalization.sel_zero ht0

private theorem chooseMinVal_eq_right_of_zero_nonzero {p a b ia ib : PTm n}
    (hzA : Γ ⊢[PRAAx] zabs (numeratorOf a) ≐ zero) (hnzB : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] chooseMinVal p a b ia ib ≐ ib := by
  let nzA := nzBit (zabs (numeratorOf a))
  let nzB := nzBit (zabs (numeratorOf b))
  let ltVal := nzBit (PTm.monus ((value p a).pos + (value p b).neg) ((value p b).pos + (value p a).neg))
  have ha0 : Γ ⊢[PRAAx] nzA ≐ zero := nzBit_zero hzA
  have hb1 : Γ ⊢[PRAAx] nzB ≐ one := nzBit_pos hnzB
  have hm1 : Γ ⊢[PRAAx] PTm.monus one nzA ≐ one :=
    (congrMonus (.eqRefl one) ha0).eqTrans (monus_zero one)
  have hle1 : Γ ⊢[PRAAx] le one (PTm.monus one nzA + ltVal) :=
    le_congr hm1 (.eqRefl (PTm.monus one nzA + ltVal)) (le_add_right (PTm.monus one nzA) ltVal)
  have hs1 : Γ ⊢[PRAAx] nzBit (PTm.monus one nzA + ltVal) ≐ one := nzBit_pos hle1
  have ht1 : Γ ⊢[PRAAx] nzB * nzBit (PTm.monus one nzA + ltVal) ≐ one :=
    (congrMul hb1 hs1).eqTrans (one_mul one)
  exact Foundations.GuardedTotalization.sel_one ht1

private theorem chooseMinVal_eq_right_of_lt {p a b ia ib : PTm n}
    (hnzB : Γ ⊢[PRAAx] nonzero b)
    (hlt : Γ ⊢[PRAAx] lt ((value p b).pos + (value p a).neg) ((value p a).pos + (value p b).neg)) :
    Γ ⊢[PRAAx] chooseMinVal p a b ia ib ≐ ib := by
  let nzA := nzBit (zabs (numeratorOf a))
  let nzB := nzBit (zabs (numeratorOf b))
  let diff := PTm.monus ((value p a).pos + (value p b).neg) ((value p b).pos + (value p a).neg)
  let ltVal := nzBit diff
  have hb1 : Γ ⊢[PRAAx] nzB ≐ one := nzBit_pos hnzB
  have h1m : Γ ⊢[PRAAx] le one diff := by
    refine .orE (zero_or_succ diff) ?_ ?_
    · have hm : ((diff ≐ zero) :: Γ) ⊢[PRAAx] le ((value p a).pos + (value p b).neg)
          ((value p b).pos + (value p a).neg) := Prf.hyp0
      exact lt_irrefl _ _ (le_congr (.eqRefl _) (.eqRefl _) (le_trans hlt.wk hm))
    · exact Order.zero_lt_of_eq_succ Prf.hyp0
  have hl1 : Γ ⊢[PRAAx] ltVal ≐ one := nzBit_pos h1m
  have hadd1 : Γ ⊢[PRAAx] le one (PTm.monus one nzA + ltVal) :=
    le_congr hl1 (.eqRefl (PTm.monus one nzA + ltVal)) (le_add_left ltVal (PTm.monus one nzA))
  have ht1 : Γ ⊢[PRAAx] nzB * nzBit (PTm.monus one nzA + ltVal) ≐ one :=
    (congrMul hb1 (nzBit_pos hadd1)).eqTrans (one_mul one)
  exact Foundations.GuardedTotalization.sel_one ht1

private theorem chooseMinVal_eq_left_of_nz_zle {p a b ia ib : PTm n}
    (hnzA : Γ ⊢[PRAAx] nonzero a) (hle : Γ ⊢[PRAAx] zle (value p a) (value p b)) :
    Γ ⊢[PRAAx] chooseMinVal p a b ia ib ≐ ia := by
  have hm0 : Γ ⊢[PRAAx] PTm.monus one (nzBit (zabs (numeratorOf a))) ≐ zero :=
    (congrMonus (.eqRefl one) (nzBit_pos hnzA)).eqTrans (monus_self one)
  have hl0 : Γ ⊢[PRAAx] nzBit (PTm.monus ((value p a).pos + (value p b).neg)
      ((value p b).pos + (value p a).neg)) ≐ zero :=
    nzBit_zero hle
  have hsum0 : Γ ⊢[PRAAx] nzBit (PTm.monus one (nzBit (zabs (numeratorOf a))) +
      nzBit (PTm.monus ((value p a).pos + (value p b).neg)
        ((value p b).pos + (value p a).neg))) ≐ zero :=
    nzBit_zero ((congrAdd hm0 hl0).eqTrans (add_zero zero))
  have ht0 := (congrMul (.eqRefl (nzBit (zabs (numeratorOf b)))) hsum0).eqTrans (mul_zero _)
  exact Foundations.GuardedTotalization.sel_zero ht0

/-- Recurrence step for `minValScan` on `f : PTm 2`:
`var 0 = k` (new candidate), `var 1 = prev`, `var 2 = pairT p x`. -/
def minValStep (f : PTm 2) : PTm 3 :=
  chooseMinVal (fstT (var 2)) (inst2 f (var 1) (sndT (var 2)))
    (inst2 f (var 0) (sndT (var 2))) (var 1) (var 0)

def minValScanF (f : PTm 2) : PR 2 := rec2 zero (minValStep f)

/-- Minimum-valuation index `< N` among nonzero entries `inst2 f j x` (`0` when `N = 0` or all zero). -/
def minValScan (f : PTm 2) (p N x : PTm n) : PTm n := ap2 (minValScanF f) N (pairT p x)

@[simp] theorem subst_minValScan {l : ℕ} (σ : Fin n → PTm l) (f : PTm 2) (p N x : PTm n) :
    Syn.subst σ (minValScan f p N x) =
      minValScan f (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [minValScan, subst_ap2, subst_pairT]

theorem minValScan_congr {f : PTm 2} {p p' N N' x x' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hN : Γ ⊢[PRAAx] N ≐ N') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] minValScan f p N x ≐ minValScan f p' N' x' := by
  ipra_congr (minValScan f (var 0) (var 1) (var 2) : PTm 3) with [hp, hN, hx] using
    [subst_minValScan]

theorem minValScan_zero (f : PTm 2) (p x : PTm n) :
    Γ ⊢[PRAAx] minValScan f p zero x ≐ zero := by
  simpa only [minValScan, minValScanF, ConciseIPRA.PTm.subst_zero] using
    rec2_zero (Γ := Γ) (zero : PTm 1) (minValStep f) (pairT p x)

theorem minValScan_succ (f : PTm 2) (p k x : PTm n) :
    Γ ⊢[PRAAx] minValScan f p (succ k) x ≐
      chooseMinVal p (inst2 f (minValScan f p k x) x) (inst2 f k x) (minValScan f p k x) k := by
  have h := rec2_succ (Γ := Γ) (zero : PTm 1) (minValStep f) k (pairT p x)
  have h1 : Γ ⊢[PRAAx] minValScan f p (succ k) x ≐
      chooseMinVal (fstT (pairT p x))
        (inst2 f (minValScan f p k x) (sndT (pairT p x)))
        (inst2 f k (sndT (pairT p x))) (minValScan f p k x) k := by
    simpa only [minValScan, minValScanF, minValStep, subst_chooseMinVal, subst_fstT, subst_sndT,
      subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] using h
  have hc1 : Γ ⊢[PRAAx] inst2 f (minValScan f p k x) (sndT (pairT p x)) ≐
      inst2 f (minValScan f p k x) x := by
    ipra_congr (inst2 f (var 0) (var 1) : PTm 2) with [.eqRefl _, snd_pair p x] using [subst_inst2]
  have hc2 : Γ ⊢[PRAAx] inst2 f k (sndT (pairT p x)) ≐ inst2 f k x := by
    ipra_congr (inst2 f (var 0) (var 1) : PTm 2) with [.eqRefl k, snd_pair p x] using [subst_inst2]
  exact h1.eqTrans (chooseMinVal_congr (fst_pair p x) hc1 hc2 (.eqRefl _) (.eqRefl _))

private theorem inst2_congr {f : PTm 2} {a a' x x' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] inst2 f a x ≐ inst2 f a' x' := by
  ipra_congr (inst2 f (var 0) (var 1) : PTm 2) with [ha, hx] using [subst_inst2]

private theorem nonzero_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] nonzero b := by
  have hzu : Γ ⊢[PRAAx] zabs (numeratorOf a) ≐ zabs (numeratorOf b) := by
    ipra_congr (zabs (numeratorOf (var 0)) : PTm 1) with [h] using
      [LeanProofs.IPRA.Foundations.GapDecision.subst_zabs, subst_numeratorOf]
  exact le_congr (.eqRefl one) hzu ha

private theorem value_eq_of_eq {p a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (value p a).eq (value p b) := by
  have hzu : Γ ⊢[PRAAx] zabs (numeratorOf a) ≐ zabs (numeratorOf b) := by
    ipra_congr (zabs (numeratorOf (var 0)) : PTm 1) with [h] using
      [LeanProofs.IPRA.Foundations.GapDecision.subst_zabs, subst_numeratorOf]
  have hdn : Γ ⊢[PRAAx] denominatorOf a ≐ denominatorOf b := by
    ipra_congr (denominatorOf (var 0) : PTm 1) with [h] using [subst_denominatorOf]
  have h1 : Γ ⊢[PRAAx] (value p a).pos ≐ (value p b).pos :=
    AnalyticNumberTheory.ValuationMul.val_congr p hzu
  have h2 : Γ ⊢[PRAAx] (value p a).neg ≐ (value p b).neg :=
    AnalyticNumberTheory.ValuationMul.val_congr p hdn
  exact congrAdd h1 h2.eqSymm

private theorem zle_of_eq_eq {p a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (h : Γ ⊢[PRAAx] zle (value p a) (value p b)) : Γ ⊢[PRAAx] zle (value p a') (value p b') :=
  zle_congr (value_eq_of_eq ha) (value_eq_of_eq hb) h

/-- Bounded formula invariant for `minValScan` on `[0, N)`. -/
private def nzBF {m : ℕ} (t : PTm m) : BFm m := BFm.le one (zabs (numeratorOf t))

private def zleBF {m : ℕ} (u v : ZT m) : BFm m := BFm.le (u.pos + v.neg) (v.pos + u.neg)

private def minValInvBFm (f : PTm 2) (p x : PTm n) : BFm (n + 1) :=
  let p' := Syn.shift p
  let x' := Syn.shift x
  let k := var 0
  let idx := minValScan f p' k x'
  let p'' := Syn.shift p'
  let x'' := Syn.shift x'
  let idx' := Syn.shift idx
  BFm.and
    (BFm.imp (BFm.lt zero k) (BFm.lt idx k))
    (BFm.and
      (BFm.imp (BFm.ex k (nzBF (inst2 f (var 0) x''))) (nzBF (inst2 f idx x')))
      (BFm.imp (nzBF (inst2 f idx x'))
        (BFm.all k (BFm.imp (nzBF (inst2 f (var 0) x''))
          (zleBF (value p'' (inst2 f idx' x'')) (value p'' (inst2 f (var 0) x'')))))))

private def minValInv (f : PTm 2) (p N x : PTm n) : Fm PTm n :=
  let idx := minValScan f p N x
  (lt zero N ⟶ lt idx N) ⋏
  (.ex (lt (var 0) (Syn.shift N) ⋏ nonzero (inst2 f (var 0) (Syn.shift x))) ⟶
    nonzero (inst2 f idx x)) ⋏
  (nonzero (inst2 f idx x) ⟶
    .all (lt (var 0) (Syn.shift N) ⟶
      nonzero (inst2 f (var 0) (Syn.shift x)) ⟶
      zle (value (Syn.shift p) (inst2 f (Syn.shift idx) (Syn.shift x)))
          (value (Syn.shift p) (inst2 f (var 0) (Syn.shift x)))))

private theorem formula_minValInvBFm (f : PTm 2) (p x : PTm n) :
    formula (minValInvBFm f p x) = minValInv f (Syn.shift p) (var 0) (Syn.shift x) := by
  rfl

private theorem subst_minValInv {l : ℕ} (σ : Fin n → PTm l) (f : PTm 2) (p N x : PTm n) :
    (minValInv f p N x).subst σ =
      minValInv f (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ x) := by
  have hv (idx : PTm n) :
      (zle (value (Syn.shift p) (inst2 f (Syn.shift idx) (Syn.shift x)))
        (value (Syn.shift p) (inst2 f (var 0) (Syn.shift x)))).subst (Syn.up σ) =
      zle (value (Syn.shift (Syn.subst σ p))
          (inst2 f (Syn.shift (Syn.subst σ idx)) (Syn.shift (Syn.subst σ x))))
        (value (Syn.shift (Syn.subst σ p))
          (inst2 f (var 0) (Syn.shift (Syn.subst σ x)))) := by
    have h1 := subst_value (Syn.up σ) (Syn.shift p) (inst2 f (Syn.shift idx) (Syn.shift x))
    have h2 := subst_value (Syn.up σ) (Syn.shift p) (inst2 f (var 0) (Syn.shift x))
    have hp1 := congrArg ZT.pos h1
    have hn1 := congrArg ZT.neg h1
    have hp2 := congrArg ZT.pos h2
    have hn2 := congrArg ZT.neg h2
    simp only [ZT.subst] at hp1 hn1 hp2 hn2
    simp only [zle, subst_le, PTm.subst_add]
    rw [hp1, hn2, hp2, hn1]
    simp only [subst_inst2, Syn.subst_var, Syn.up_zero, Foundations.BoundedFormulas.subst_up_shift']
  simp only [minValInv, Fm.subst_and, Fm.subst_imp, Fm.subst_ex, Fm.subst_all, subst_lt,
    subst_nonzero, subst_inst2, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.up_zero, Foundations.BoundedFormulas.subst_up_shift']
  rw [hv (minValScan f p N x), subst_minValScan]

private theorem minValInv_ex {m : ℕ} {Δ : List (Fm PTm m)} {f : PTm 2} {p N x j : PTm m}
    (h : Δ ⊢[PRAAx] minValInv f p N x) (hj : Δ ⊢[PRAAx] lt j N)
    (hjnz : Δ ⊢[PRAAx] nonzero (inst2 f j x)) :
    Δ ⊢[PRAAx] nonzero (inst2 f (minValScan f p N x) x) := by
  have hex : Δ ⊢[PRAAx] .ex (lt (var 0) (Syn.shift N) ⋏ nonzero (inst2 f (var 0) (Syn.shift x))) := by
    refine Prf.exI j ?_
    simpa only [Fm.subst_and, subst_lt, subst_nonzero, subst_inst2, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using Prf.andI hj hjnz
  exact Prf.impE h.andE₂.andE₁ hex

private theorem minValInv_at {m : ℕ} {Δ : List (Fm PTm m)} {f : PTm 2} {p N x j : PTm m}
    (h : Δ ⊢[PRAAx] minValInv f p N x)
    (hnz : Δ ⊢[PRAAx] nonzero (inst2 f (minValScan f p N x) x))
    (hj : Δ ⊢[PRAAx] lt j N) (hjnz : Δ ⊢[PRAAx] nonzero (inst2 f j x)) :
    Δ ⊢[PRAAx] zle (value p (inst2 f (minValScan f p N x) x)) (value p (inst2 f j x)) := by
  have hall := Prf.impE h.andE₂.andE₂ hnz
  have hi := hall.allE j
  have hstep : Δ ⊢[PRAAx] lt j N ⟶ nonzero (inst2 f j x) ⟶
      zle (value p (inst2 f (minValScan f p N x) x)) (value p (inst2 f j x)) := by
    have h1 : ZT.subst (Syn.inst j) (value (Syn.shift p)
          (inst2 f (Syn.shift (minValScan f p N x)) (Syn.shift x))) =
        value p (inst2 f (minValScan f p N x) x) := by
      have sv := subst_value (Syn.inst j) (Syn.shift p)
        (inst2 f (Syn.shift (minValScan f p N x)) (Syn.shift x))
      simpa only [subst_inst2, Syn.subst_inst_shift] using sv
    have h2 : ZT.subst (Syn.inst j) (value (Syn.shift p) (inst2 f (var 0) (Syn.shift x))) =
        value p (inst2 f j x) := by
      have sv := subst_value (Syn.inst j) (Syn.shift p) (inst2 f (var 0) (Syn.shift x))
      simpa only [subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using sv
    have hp1 := congrArg ZT.pos h1
    have hn1 := congrArg ZT.neg h1
    have hp2 := congrArg ZT.pos h2
    have hn2 := congrArg ZT.neg h2
    simp only [ZT.subst] at hp1 hn1 hp2 hn2
    simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_inst2, zle, subst_le, PTm.subst_add,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, hp1, hn1, hp2, hn2] using hi
  exact Prf.impE (Prf.impE hstep hj) hjnz

private theorem minValInv_zero (f : PTm 2) (p x : PTm n) :
    Γ ⊢[PRAAx] minValInv f p zero x := by
  refine .andI (.impI (lt_irrefl zero _ Prf.hyp0)) (.andI (.impI ?_) (.impI (.allI (.impI ?_))))
  · refine Prf.exE Prf.hyp0 ?_
    let φ := lt (var 0) (Syn.shift (zero : PTm n)) ⋏ nonzero (inst2 f (var 0) (Syn.shift x))
    let Δ₁ := (.ex φ) :: Γ
    have hlt0 : (φ :: Δ₁.map Fm.shift) ⊢[PRAAx] lt (var 0) zero := by
      simpa only [φ, Syn.shift, ConciseIPRA.PTm.subst_zero] using
        (Prf.hyp0 : (φ :: Δ₁.map Fm.shift) ⊢[PRAAx] φ).andE₁
    have hlt : (φ :: Δ₁.map Fm.shift) ⊢[PRAAx] lt zero zero :=
      le_trans (Common.one_le_succ (var 0)) hlt0
    exact lt_irrefl zero _ hlt
  · let Δ₁ := nonzero (inst2 f (minValScan f p zero x) x) :: Γ
    have hlt0 : (lt (var 0) (Syn.shift (zero : PTm n)) :: Δ₁.map Fm.shift) ⊢[PRAAx] lt (var 0) zero := by
      simpa only [Syn.shift, ConciseIPRA.PTm.subst_zero] using
        (Prf.hyp0 : (lt (var 0) (Syn.shift (zero : PTm n)) :: Δ₁.map Fm.shift) ⊢[PRAAx] _)
    have hlt : (lt (var 0) (Syn.shift (zero : PTm n)) :: Δ₁.map Fm.shift) ⊢[PRAAx] lt zero zero :=
      le_trans (Common.one_le_succ (var 0)) hlt0
    exact lt_irrefl zero _ hlt

private theorem minValInv_step {m : ℕ} {Δ : List (Fm PTm m)} (f : PTm 2) (p k x : PTm m)
    (ih : Δ ⊢[PRAAx] minValInv f p k x) :
    Δ ⊢[PRAAx] minValInv f p (succ k) x := by
  let old := minValScan f p k x
  let cur := minValScan f p (succ k) x
  have stepEq : Δ ⊢[PRAAx] cur ≐ chooseMinVal p (inst2 f old x) (inst2 f k x) old k :=
    minValScan_succ f p k x
  have hcBound : Δ ⊢[PRAAx] lt zero (succ k) ⟶ lt cur (succ k) := by
    refine .impI ?_
    let Δ₁ := lt zero (succ k) :: Δ
    have holdLt : Δ₁ ⊢[PRAAx] lt old (succ k) := by
      refine .orE (zero_or_succ k) ?_ ?_
      · let Δ₂ := (k ≐ zero) :: Δ₁
        have hscan0 : Δ₂ ⊢[PRAAx] old ≐ zero :=
          (minValScan_congr (.eqRefl p) Prf.hyp0 (.eqRefl x)).eqTrans (minValScan_zero f p x)
        exact lt_congr hscan0.eqSymm (.eqRefl (succ k)) (Order.lt_succ_of_le (zero_le k))
      · let Δ₂ := (k ≐ (PTm.pred k).succ) :: Δ₁
        have hkpos : Δ₂ ⊢[PRAAx] lt zero k := Order.zero_lt_of_eq_succ Prf.hyp0
        have holdk : Δ₂ ⊢[PRAAx] lt old k := Prf.impE ih.wk.wk.andE₁ hkpos
        exact le_trans holdk (le_succ_self k)
    have hkLt : Δ₁ ⊢[PRAAx] lt k (succ k) := Order.lt_succ_of_le (le_refl k)
    exact lt_congr stepEq.wk.eqSymm (.eqRefl (succ k)) (chooseMinVal_bound holdLt hkLt)
  have hcEx : Δ ⊢[PRAAx]
      .ex (lt (var 0) (Syn.shift (succ k)) ⋏ nonzero (inst2 f (var 0) (Syn.shift x))) ⟶
        nonzero (inst2 f cur x) := by
    refine .impI ?_
    let Δ₁ := (.ex (lt (var 0) (Syn.shift (succ k)) ⋏
        nonzero (inst2 f (var 0) (Syn.shift x)))) :: Δ
    have hOldOrNew : Δ₁ ⊢[PRAAx] nonzero (inst2 f old x) ⋎ nonzero (inst2 f k x) := by
      refine Prf.exE Prf.hyp0 ?_
      let w := (var 0 : PTm (m + 1))
      let p' := Syn.shift p
      let k' := Syn.shift k
      let x' := Syn.shift x
      let Δ₂ := (lt w (Syn.shift (succ k)) ⋏ nonzero (inst2 f w x')) :: Δ₁.map Fm.shift
      have hwLt : Δ₂ ⊢[PRAAx] lt w (succ k') := (Prf.hyp0 : Δ₂ ⊢[PRAAx] _).andE₁
      have hwLe : Δ₂ ⊢[PRAAx] le w k' := Common.le_of_lt_succ hwLt
      have hwNz : Δ₂ ⊢[PRAAx] nonzero (inst2 f w x') := (Prf.hyp0 : Δ₂ ⊢[PRAAx] _).andE₂
      have ih₂ : Δ₂ ⊢[PRAAx] minValInv f p' k' x' := by
        simpa only [Fm.shift, subst_minValInv, p', k', x', Syn.shift] using ih.wk.shift.wk
      refine .orE (lt_or_eq_of_le hwLe) ?_ ?_
      · let Δ₃ := lt w k' :: Δ₂
        have honz : Δ₃ ⊢[PRAAx] nonzero (inst2 f (minValScan f p' k' x') x') :=
          minValInv_ex ih₂.wk Prf.hyp0 hwNz.wk
        exact .orI₁ (by
          simpa only [Δ₃, Δ₂, w, Fm.shift, subst_nonzero, subst_inst2, old, subst_minValScan,
            Syn.shift, p', k', x'] using honz)
      · let Δ₃ := (w ≐ k') :: Δ₂
        have hknz : Δ₃ ⊢[PRAAx] nonzero (inst2 f k' x') :=
          nonzero_congr (inst2_congr Prf.hyp0 (.eqRefl x')) hwNz.wk
        exact .orI₂ (by
          simpa only [Δ₃, Δ₂, w, Fm.shift, subst_nonzero, subst_inst2, Syn.shift, k', x'] using hknz)
    refine .orE (zero_or_succ (zabs (numeratorOf (inst2 f k x)))) ?_ ?_
    · let Δ₂ := (zabs (numeratorOf (inst2 f k x)) ≐ zero) :: Δ₁
      have hcur : Δ₂ ⊢[PRAAx] cur ≐ old :=
        stepEq.wk.wk.eqTrans (chooseMinVal_eq_left_of_zabs_zero Prf.hyp0)
      have hold : Δ₂ ⊢[PRAAx] nonzero (inst2 f old x) := by
        refine .orE hOldOrNew.wk Prf.hyp0 ?_
        exact not_nonzero_of_zabs_eq_zero Prf.hyp0.wk Prf.hyp0
      exact nonzero_congr (inst2_congr hcur.eqSymm (.eqRefl x)) hold
    · let Δ₂ := (zabs (numeratorOf (inst2 f k x)) ≐
          (PTm.pred (zabs (numeratorOf (inst2 f k x)))).succ) :: Δ₁
      have hknz : Δ₂ ⊢[PRAAx] nonzero (inst2 f k x) := Order.zero_lt_of_eq_succ Prf.hyp0
      refine .orE (zero_or_succ (zabs (numeratorOf (inst2 f old x)))) ?_ ?_
      · let Δ₃ := (zabs (numeratorOf (inst2 f old x)) ≐ zero) :: Δ₂
        have hcur : Δ₃ ⊢[PRAAx] cur ≐ k :=
          stepEq.wk.wk.wk.eqTrans (chooseMinVal_eq_right_of_zero_nonzero Prf.hyp0 hknz.wk)
        exact nonzero_congr (inst2_congr hcur.eqSymm (.eqRefl x)) hknz.wk
      · let Δ₃ := (zabs (numeratorOf (inst2 f old x)) ≐
            (PTm.pred (zabs (numeratorOf (inst2 f old x)))).succ) :: Δ₂
        have honz : Δ₃ ⊢[PRAAx] nonzero (inst2 f old x) := Order.zero_lt_of_eq_succ Prf.hyp0
        have hstep3 : Δ₃ ⊢[PRAAx] cur ≐ chooseMinVal p (inst2 f old x) (inst2 f k x) old k :=
          stepEq.wk.wk.wk
        refine .orE (chooseMinVal_take_cases p (inst2 f old x) (inst2 f k x)) ?_ ?_
        · have hcur := hstep3.wk.eqTrans
            (Foundations.GuardedTotalization.sel_zero (a := k) (d := old) Prf.hyp0)
          exact nonzero_congr (inst2_congr hcur.eqSymm (.eqRefl x)) honz.wk
        · have hcur := hstep3.wk.eqTrans
            (Foundations.GuardedTotalization.sel_one (a := k) (d := old) Prf.hyp0)
          exact nonzero_congr (inst2_congr hcur.eqSymm (.eqRefl x)) hknz.wk.wk
  have hcAll : Δ ⊢[PRAAx] nonzero (inst2 f cur x) ⟶
      .all (lt (var 0) (Syn.shift (succ k)) ⟶
        nonzero (inst2 f (var 0) (Syn.shift x)) ⟶
        zle (value (Syn.shift p) (inst2 f (Syn.shift cur) (Syn.shift x)))
            (value (Syn.shift p) (inst2 f (var 0) (Syn.shift x)))) := by
    refine .impI (.allI (.impI (.impI ?_)))
    let j := (var 0 : PTm (m + 1))
    let p' := Syn.shift p
    let k' := Syn.shift k
    let x' := Syn.shift x
    let old' := minValScan f p' k' x'
    let cur' := minValScan f p' (succ k') x'
    let Δ₁ := nonzero (inst2 f j x') :: lt j (Syn.shift (succ k)) ::
      (nonzero (inst2 f cur x) :: Δ).map Fm.shift
    have hj_nz : Δ₁ ⊢[PRAAx] nonzero (inst2 f j x') := Prf.hyp0
    have hj_lt : Δ₁ ⊢[PRAAx] lt j (succ k') := Prf.hyp1
    have hj_le : Δ₁ ⊢[PRAAx] le j k' := Common.le_of_lt_succ hj_lt
    have hcur_shift : Δ₁ ⊢[PRAAx] (nonzero (inst2 f cur x)).shift :=
      (Prf.hyp0 : nonzero (inst2 f cur x) :: Δ ⊢[PRAAx] _).shift.wk.wk
    have hcur_nz : Δ₁ ⊢[PRAAx] nonzero (inst2 f cur' x') := by
      simpa only [Fm.shift, subst_nonzero, subst_inst2, cur, cur', subst_minValScan,
        ConciseIPRA.PTm.subst_succ, p', k', x', Syn.shift] using hcur_shift
    have hstep_shift : Δ₁ ⊢[PRAAx] (cur ≐ chooseMinVal p (inst2 f old x) (inst2 f k x) old k).shift :=
      stepEq.shift.wk.wk.wk
    have stepEq' : Δ₁ ⊢[PRAAx] cur' ≐ chooseMinVal p' (inst2 f old' x') (inst2 f k' x') old' k' := by
      simpa only [Fm.shift, Fm.subst_eq, subst_chooseMinVal, subst_inst2, subst_minValScan,
        cur, old, cur', old', ConciseIPRA.PTm.subst_succ, p', k', x', Syn.shift] using hstep_shift
    have ih₁ : Δ₁ ⊢[PRAAx] minValInv f p' k' x' := by
      simpa only [Fm.shift, subst_minValInv, p', k', x', Syn.shift] using ih.wk.shift.wk.wk
    have goal_cur' : Δ₁ ⊢[PRAAx] zle (value p' (inst2 f cur' x')) (value p' (inst2 f j x')) := by
      refine .orE (zero_or_succ (zabs (numeratorOf (inst2 f k' x')))) ?_ ?_
      · let Δ₂ := (zabs (numeratorOf (inst2 f k' x')) ≐ zero) :: Δ₁
        have hcur : Δ₂ ⊢[PRAAx] cur' ≐ old' :=
          stepEq'.wk.eqTrans (chooseMinVal_eq_left_of_zabs_zero Prf.hyp0)
        have honz : Δ₂ ⊢[PRAAx] nonzero (inst2 f old' x') :=
          nonzero_congr (inst2_congr hcur (.eqRefl x')) hcur_nz.wk
        refine .orE (lt_or_eq_of_le hj_le.wk) ?_ ?_
        · have hz := minValInv_at ih₁.wk.wk honz.wk Prf.hyp0 hj_nz.wk.wk
          exact zle_of_eq_eq (inst2_congr hcur.wk.eqSymm (.eqRefl x')) (.eqRefl _) hz
        · have hk_nz : ((j ≐ k') :: Δ₂) ⊢[PRAAx] nonzero (inst2 f k' x') :=
            nonzero_congr (inst2_congr Prf.hyp0 (.eqRefl x')) hj_nz.wk.wk
          exact not_nonzero_of_zabs_eq_zero Prf.hyp0.wk hk_nz
      · let Δ₂ := (zabs (numeratorOf (inst2 f k' x')) ≐
            (PTm.pred (zabs (numeratorOf (inst2 f k' x')))).succ) :: Δ₁
        have hknz : Δ₂ ⊢[PRAAx] nonzero (inst2 f k' x') := Order.zero_lt_of_eq_succ Prf.hyp0
        refine .orE (zero_or_succ (zabs (numeratorOf (inst2 f old' x')))) ?_ ?_
        · let Δ₃ := (zabs (numeratorOf (inst2 f old' x')) ≐ zero) :: Δ₂
          have hcur : Δ₃ ⊢[PRAAx] cur' ≐ k' :=
            stepEq'.wk.wk.eqTrans (chooseMinVal_eq_right_of_zero_nonzero Prf.hyp0 hknz.wk)
          refine .orE (lt_or_eq_of_le hj_le.wk.wk) ?_ ?_
          · have honz : (lt j k' :: Δ₃) ⊢[PRAAx] nonzero (inst2 f old' x') :=
              minValInv_ex ih₁.wk.wk.wk Prf.hyp0 hj_nz.wk.wk.wk
            exact not_nonzero_of_zabs_eq_zero Prf.hyp0.wk honz
          · have heqj : ((j ≐ k') :: Δ₃) ⊢[PRAAx] cur' ≐ j :=
              hcur.wk.eqTrans Prf.hyp0.eqSymm
            exact zle_of_eq_eq (inst2_congr heqj.eqSymm (.eqRefl x')) (.eqRefl _)
              (zle_refl (value p' (inst2 f j x')))
        · let Δ₃ := (zabs (numeratorOf (inst2 f old' x')) ≐
              (PTm.pred (zabs (numeratorOf (inst2 f old' x')))).succ) :: Δ₂
          have honz : Δ₃ ⊢[PRAAx] nonzero (inst2 f old' x') := Order.zero_lt_of_eq_succ Prf.hyp0
          refine .orE (lt_or_le ((value p' (inst2 f k' x')).pos + (value p' (inst2 f old' x')).neg)
              ((value p' (inst2 f old' x')).pos + (value p' (inst2 f k' x')).neg)) ?_ ?_
          · let Δ₄ := lt ((value p' (inst2 f k' x')).pos + (value p' (inst2 f old' x')).neg)
                ((value p' (inst2 f old' x')).pos + (value p' (inst2 f k' x')).neg) :: Δ₃
            have hcur : Δ₄ ⊢[PRAAx] cur' ≐ k' :=
              stepEq'.wk.wk.wk.eqTrans (chooseMinVal_eq_right_of_lt hknz.wk.wk Prf.hyp0)
            have hk_le_old : Δ₄ ⊢[PRAAx] zle (value p' (inst2 f k' x')) (value p' (inst2 f old' x')) :=
              le_of_lt Prf.hyp0
            refine .orE (lt_or_eq_of_le hj_le.wk.wk.wk) ?_ ?_
            · have h_ih4 : ((lt j k') :: Δ₄) ⊢[PRAAx] minValInv f p' k' x' := ih₁.wk.wk.wk.wk
              have h_onz4 : ((lt j k') :: Δ₄) ⊢[PRAAx] nonzero (inst2 f old' x') := honz.wk.wk
              have h_jnz4 : ((lt j k') :: Δ₄) ⊢[PRAAx] nonzero (inst2 f j x') := hj_nz.wk.wk.wk.wk
              have hold_le_j := minValInv_at h_ih4 h_onz4 Prf.hyp0 h_jnz4
              have hk_le_j := zle_trans hk_le_old.wk hold_le_j
              exact zle_of_eq_eq (inst2_congr hcur.wk.eqSymm (.eqRefl x')) (.eqRefl _) hk_le_j
            · have heqj : ((j ≐ k') :: Δ₄) ⊢[PRAAx] cur' ≐ j := hcur.wk.eqTrans Prf.hyp0.eqSymm
              exact zle_of_eq_eq (inst2_congr heqj.eqSymm (.eqRefl x')) (.eqRefl _)
                (zle_refl (value p' (inst2 f j x')))
          · let Δ₄ := zle (value p' (inst2 f old' x')) (value p' (inst2 f k' x')) :: Δ₃
            have hcur : Δ₄ ⊢[PRAAx] cur' ≐ old' :=
              stepEq'.wk.wk.wk.eqTrans (chooseMinVal_eq_left_of_nz_zle honz.wk Prf.hyp0)
            refine .orE (lt_or_eq_of_le hj_le.wk.wk.wk) ?_ ?_
            · have h_ih4 : ((lt j k') :: Δ₄) ⊢[PRAAx] minValInv f p' k' x' := ih₁.wk.wk.wk.wk
              have h_onz4 : ((lt j k') :: Δ₄) ⊢[PRAAx] nonzero (inst2 f old' x') := honz.wk.wk
              have h_jnz4 : ((lt j k') :: Δ₄) ⊢[PRAAx] nonzero (inst2 f j x') := hj_nz.wk.wk.wk.wk
              have hold_le_j := minValInv_at h_ih4 h_onz4 Prf.hyp0 h_jnz4
              exact zle_of_eq_eq (inst2_congr hcur.wk.eqSymm (.eqRefl x')) (.eqRefl _) hold_le_j
            · have heq : ((j ≐ k') :: Δ₄) ⊢[PRAAx]
                  zle (value p' (inst2 f old' x')) (value p' (inst2 f j x')) :=
                zle_of_eq_eq (.eqRefl _) (inst2_congr Prf.hyp0.eqSymm (.eqRefl x'))
                  (Prf.hyp0 : Δ₄ ⊢[PRAAx] _).wk
              exact zle_of_eq_eq (inst2_congr hcur.wk.eqSymm (.eqRefl x')) (.eqRefl _) heq
    simpa only [Δ₁, j, cur, cur', Syn.shift, subst_minValScan, ConciseIPRA.PTm.subst_succ, p', k', x'] using
      goal_cur'
  exact .andI hcBound (.andI hcEx hcAll)

private theorem minValInv_holds (f : PTm 2) (p N x : PTm n) :
    Γ ⊢[PRAAx] minValInv f p N x := by
  have hall : Γ ⊢[PRAAx] .all (formula (minValInvBFm f p x)) := by
    refine induction (minValInvBFm f p x) ?_ ?_
    · rw [formula_minValInvBFm, subst_minValInv]
      simpa only [Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using minValInv_zero f p x
    · rw [formula_minValInvBFm, subst_minValInv]
      let Δ := minValInv f (Syn.shift p) (var 0) (Syn.shift x) :: Γ.map Fm.shift
      have hs := minValInv_step f (Syn.shift p) (var 0) (Syn.shift x) (Prf.hyp0 : Δ ⊢[PRAAx] _)
      have hrepl : ∀ t : PTm n, Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) = Syn.shift t := by
        intro t
        calc
          Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) =
              Syn.subst (fun i => Syn.repl (succ (var 0)) i.succ) t := Syn.subst_shift _ t
          _ = Syn.shift t := by simp [Syn.repl, Syn.shift]
      simpa only [Δ, hrepl p, hrepl x, Syn.subst_var, Syn.repl, Fin.cases_zero] using hs
  have hall' : Γ ⊢[PRAAx] .all (minValInv f (Syn.shift p) (var 0) (Syn.shift x)) := hall
  have hit := hall'.allE N
  rw [subst_minValInv] at hit
  simpa only [Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using hit

theorem minValScan_bound (f : PTm 2) (p N x : PTm n) (hN : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] lt (minValScan f p N x) N :=
  Prf.impE (minValInv_holds f p N x).andE₁ hN

theorem minValScan_nonzero (f : PTm 2) (p N x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hinz : Γ ⊢[PRAAx] nonzero (inst2 f i x)) :
    Γ ⊢[PRAAx] nonzero (inst2 f (minValScan f p N x) x) :=
  minValInv_ex (minValInv_holds f p N x) hi hinz

theorem minValScan_min (f : PTm 2) (p N x j : PTm n)
    (hnz : Γ ⊢[PRAAx] nonzero (inst2 f (minValScan f p N x) x))
    (hj : Γ ⊢[PRAAx] lt j N) (hjnz : Γ ⊢[PRAAx] nonzero (inst2 f j x)) :
    Γ ⊢[PRAAx] zle (value p (inst2 f (minValScan f p N x) x)) (value p (inst2 f j x)) :=
  minValInv_at (minValInv_holds f p N x) hnz hj hjnz

theorem minValScan_atLeast (f : PTm 2) (p N x j : PTm n)
    (hnz : Γ ⊢[PRAAx] nonzero (inst2 f (minValScan f p N x) x))
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] atLeast p (value p (inst2 f (minValScan f p N x) x)) (inst2 f j x) :=
  .impI (minValScan_min f p N x j hnz.wk hj.wk Prf.hyp0)

theorem minValScan_spec (f : PTm 2) (p N x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hinz : Γ ⊢[PRAAx] nonzero (inst2 f i x)) :
    let idx := minValScan f p N x
    Γ ⊢[PRAAx] lt idx N ⋏ nonzero (inst2 f idx x) ⋏
      .all (lt (var 0) (Syn.shift N) ⟶
        atLeast (Syn.shift p) (value (Syn.shift p) (inst2 f (Syn.shift idx) (Syn.shift x)))
          (inst2 f (var 0) (Syn.shift x))) := by
  intro idx
  have hpos : Γ ⊢[PRAAx] lt zero N := le_trans (Common.one_le_succ i) hi
  have hbd : Γ ⊢[PRAAx] lt idx N := minValScan_bound f p N x hpos
  have hnz : Γ ⊢[PRAAx] nonzero (inst2 f idx x) := minValScan_nonzero f p N x i hi hinz
  have hall : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      atLeast (Syn.shift p) (value (Syn.shift p) (inst2 f (Syn.shift idx) (Syn.shift x)))
        (inst2 f (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hnz0 : Δ ⊢[PRAAx] (nonzero (inst2 f idx x)).shift := hnz.shift.wk
    have hnz' : Δ ⊢[PRAAx]
        nonzero (inst2 f (minValScan f (Syn.shift p) (Syn.shift N) (Syn.shift x)) (Syn.shift x)) := by
      simpa only [idx, Fm.shift, subst_nonzero, subst_inst2, subst_minValScan, Syn.shift] using hnz0
    have hle := minValScan_atLeast f (Syn.shift p) (Syn.shift N) (Syn.shift x) (var 0) hnz' Prf.hyp0
    simpa only [Δ, idx, subst_minValScan, Syn.shift] using hle
  exact .andI hbd (.andI hnz hall)

/-! ## 2D matrix minimum-valuation pivot scan -/

private theorem cell_congr {A A' r r' c c' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr : Γ ⊢[PRAAx] r ≐ r') (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] cell A r c ≐ cell A' r' c' := by
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [hA, hr, hc] using [subst_cell]

/-- Body for scanning column `j = var 0` of row `(sndT (var 1))` in matrix `(fstT (var 1))`. -/
def rowCellBody : PTm 2 := cell (fstT (var 1)) (sndT (var 1)) (var 0)

/-- Minimum-valuation column index `< N` in row `i` of matrix `A`. -/
def rowBestCol (A p N i : PTm n) : PTm n := minValScan rowCellBody p N (pairT A i)

@[simp] theorem subst_rowBestCol {l : ℕ} (σ : Fin n → PTm l) (A p N i : PTm n) :
    Syn.subst σ (rowBestCol A p N i) =
      rowBestCol (Syn.subst σ A) (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ i) := by
  simp only [rowBestCol, subst_minValScan, subst_pairT]

theorem rowBestCol_congr {A A' p p' N N' i i' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hp : Γ ⊢[PRAAx] p ≐ p')
    (hN : Γ ⊢[PRAAx] N ≐ N') (hi : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] rowBestCol A p N i ≐ rowBestCol A' p' N' i' := by
  ipra_congr (rowBestCol (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hA, hp, hN, hi] using
    [subst_rowBestCol]

private theorem rowCellBody_at (A i j : PTm n) :
    Γ ⊢[PRAAx] inst2 rowCellBody j (pairT A i) ≐ cell A i j := by
  have heq : inst2 rowCellBody j (pairT A i) = cell (fstT (pairT A i)) (sndT (pairT A i)) j := by
    simp only [rowCellBody, inst2, subst_cell, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  exact cell_congr (fst_pair A i) (snd_pair A i) (.eqRefl j)

/-- Body for scanning row `i = var 0` with context `var 1 = pairT A (pairT p N)`. -/
def rowBestValBody : PTm 2 :=
  cell (fstT (var 1)) (var 0)
    (rowBestCol (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

/-- Row index `< M` containing a global minimum-valuation nonzero entry in `M × N` matrix `A`. -/
def minValPivotRow (A p M N : PTm n) : PTm n :=
  minValScan rowBestValBody p M (pairT A (pairT p N))

/-- Column index `< N` of the global minimum-valuation pivot in `M × N` matrix `A`. -/
def minValPivotCol (A p M N : PTm n) : PTm n :=
  rowBestCol A p N (minValPivotRow A p M N)

@[simp] theorem subst_minValPivotRow {l : ℕ} (σ : Fin n → PTm l) (A p M N : PTm n) :
    Syn.subst σ (minValPivotRow A p M N) =
      minValPivotRow (Syn.subst σ A) (Syn.subst σ p) (Syn.subst σ M) (Syn.subst σ N) := by
  simp only [minValPivotRow, subst_minValScan, subst_pairT]

@[simp] theorem subst_minValPivotCol {l : ℕ} (σ : Fin n → PTm l) (A p M N : PTm n) :
    Syn.subst σ (minValPivotCol A p M N) =
      minValPivotCol (Syn.subst σ A) (Syn.subst σ p) (Syn.subst σ M) (Syn.subst σ N) := by
  simp only [minValPivotCol, subst_rowBestCol, subst_minValPivotRow]

private theorem rowBestValBody_at (A p N i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBestValBody i (pairT A (pairT p N)) ≐ cell A i (rowBestCol A p N i) := by
  have heq : inst2 rowBestValBody i (pairT A (pairT p N)) =
      cell (fstT (pairT A (pairT p N))) i
        (rowBestCol (fstT (pairT A (pairT p N))) (fstT (sndT (pairT A (pairT p N))))
          (sndT (sndT (pairT A (pairT p N)))) i) := by
    simp only [rowBestValBody, inst2, subst_cell, subst_rowBestCol, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  have hpA := fst_pair (Γ := Γ) A (pairT p N)
  have hppN := snd_pair (Γ := Γ) A (pairT p N)
  exact cell_congr hpA (.eqRefl i) (rowBestCol_congr hpA hppN.fstE hppN.sndE (.eqRefl i))

theorem minValPivot_at (A p M N r0 c0 i j : PTm n)
    (hr0 : Γ ⊢[PRAAx] lt r0 M) (hc0 : Γ ⊢[PRAAx] lt c0 N)
    (hnz : Γ ⊢[PRAAx] nonzero (cell A r0 c0))
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    let r := minValPivotRow A p M N
    let c := minValPivotCol A p M N
    Γ ⊢[PRAAx] lt r M ⋏ lt c N ⋏ nonzero (cell A r c) ⋏
      atLeast p (value p (cell A r c)) (cell A i j) := by
  intro r c
  have hc0_scan : Γ ⊢[PRAAx] nonzero (inst2 rowCellBody c0 (pairT A r0)) :=
    nonzero_congr (rowCellBody_at A r0 c0).eqSymm hnz
  have hrow0_scan := minValScan_spec rowCellBody p N (pairT A r0) c0 hc0 hc0_scan
  have hr0_nz : Γ ⊢[PRAAx] nonzero (inst2 rowBestValBody r0 (pairT A (pairT p N))) := by
    have h1 : Γ ⊢[PRAAx] nonzero (cell A r0 (rowBestCol A p N r0)) :=
      nonzero_congr (rowCellBody_at A r0 (rowBestCol A p N r0)) hrow0_scan.andE₂.andE₁
    exact nonzero_congr (rowBestValBody_at A p N r0).eqSymm h1
  have hrow_bd : Γ ⊢[PRAAx] lt r M :=
    minValScan_bound rowBestValBody p M (pairT A (pairT p N))
      (le_trans (Common.one_le_succ r0) hr0)
  have hrow_scan_nz : Γ ⊢[PRAAx] nonzero (inst2 rowBestValBody r (pairT A (pairT p N))) :=
    minValScan_nonzero rowBestValBody p M (pairT A (pairT p N)) r0 hr0 hr0_nz
  have hpiv_nz : Γ ⊢[PRAAx] nonzero (cell A r c) :=
    nonzero_congr (rowBestValBody_at A p N r) hrow_scan_nz
  have hci_nz : Γ ⊢[PRAAx] nonzero (inst2 rowCellBody c (pairT A r)) :=
    nonzero_congr (rowCellBody_at A r c).eqSymm hpiv_nz
  have hc_bd : Γ ⊢[PRAAx] lt c N :=
    minValScan_bound rowCellBody p N (pairT A r) (le_trans (Common.one_le_succ c0) hc0)
  have hAt : Γ ⊢[PRAAx] atLeast p (value p (cell A r c)) (cell A i j) := by
    refine .impI ?_
    let Δ := nonzero (cell A i j) :: Γ
    have hij_scan : Δ ⊢[PRAAx] nonzero (inst2 rowCellBody j (pairT A i)) :=
      nonzero_congr (rowCellBody_at A i j).eqSymm Prf.hyp0
    have hicol_nz : Δ ⊢[PRAAx] nonzero (cell A i (rowBestCol A p N i)) :=
      nonzero_congr (rowCellBody_at A i (rowBestCol A p N i))
        (minValScan_nonzero rowCellBody p N (pairT A i) j hj.wk hij_scan)
    have h1 : Δ ⊢[PRAAx]
        zle (value p (cell A i (rowBestCol A p N i))) (value p (cell A i j)) := by
      have hm := minValScan_min rowCellBody p N (pairT A i) j
        (nonzero_congr (rowCellBody_at A i (rowBestCol A p N i)).eqSymm hicol_nz) hj.wk hij_scan
      exact zle_of_eq_eq (rowCellBody_at A i (rowBestCol A p N i)) (rowCellBody_at A i j) hm
    have hi_scan_nz : Δ ⊢[PRAAx] nonzero (inst2 rowBestValBody i (pairT A (pairT p N))) :=
      nonzero_congr (rowBestValBody_at A p N i).eqSymm hicol_nz
    have h2 : Δ ⊢[PRAAx]
        zle (value p (cell A r c)) (value p (cell A i (rowBestCol A p N i))) := by
      have hm := minValScan_min rowBestValBody p M (pairT A (pairT p N)) i
        hrow_scan_nz.wk hi.wk hi_scan_nz
      exact zle_of_eq_eq (rowBestValBody_at A p N r) (rowBestValBody_at A p N i) hm
    exact zle_trans h2 h1
  exact .andI hrow_bd (.andI hc_bd (.andI hpiv_nz hAt))

theorem minValPivot_spec (A p M N r0 c0 : PTm n)
    (hr0 : Γ ⊢[PRAAx] lt r0 M) (hc0 : Γ ⊢[PRAAx] lt c0 N)
    (hnz : Γ ⊢[PRAAx] nonzero (cell A r0 c0)) :
    let r := minValPivotRow A p M N
    let c := minValPivotCol A p M N
    Γ ⊢[PRAAx] lt r M ⋏ lt c N ⋏ nonzero (cell A r c) ⋏
      .all (lt (var 0) (Syn.shift M) ⟶
        .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
          atLeast (Syn.shift (Syn.shift p))
            (value (Syn.shift (Syn.shift p))
              (cell (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift c))))
            (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)))) := by
  intro r c
  have hbase := minValPivot_at A p M N r0 c0 r0 c0 hr0 hc0 hnz hr0 hc0
  have hall : Γ ⊢[PRAAx]
      .all (lt (var 0) (Syn.shift M) ⟶
        .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
          atLeast (Syn.shift (Syn.shift p))
            (value (Syn.shift (Syn.shift p))
              (cell (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift c))))
            (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)))) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let Δ := lt (var 0) (Syn.shift (Syn.shift N)) ::
      (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift).map Fm.shift
    have hr0_s : Δ ⊢[PRAAx] (lt r0 M).shift.shift := hr0.shift.wk.shift.wk
    have hc0_s : Δ ⊢[PRAAx] (lt c0 N).shift.shift := hc0.shift.wk.shift.wk
    have hnz_s : Δ ⊢[PRAAx] (nonzero (cell A r0 c0)).shift.shift := hnz.shift.wk.shift.wk
    have hi_s : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift M)).shift :=
      (Prf.hyp0 : lt (var 0) (Syn.shift M) :: Γ.map Fm.shift ⊢[PRAAx] _).shift.wk
    have hr0' : Δ ⊢[PRAAx] lt (Syn.shift (Syn.shift r0)) (Syn.shift (Syn.shift M)) := by
      simpa only [Fm.shift, subst_lt, Syn.shift] using hr0_s
    have hc0' : Δ ⊢[PRAAx] lt (Syn.shift (Syn.shift c0)) (Syn.shift (Syn.shift N)) := by
      simpa only [Fm.shift, subst_lt, Syn.shift] using hc0_s
    have hnz' : Δ ⊢[PRAAx] nonzero (cell (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift r0))
        (Syn.shift (Syn.shift c0))) := by
      simpa only [Fm.shift, subst_nonzero, subst_cell, Syn.shift] using hnz_s
    have hi' : Δ ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift M)) := by
      simpa only [Fm.shift, subst_lt, Syn.subst_var, Syn.shift, Fin.succ_zero_eq_one] using hi_s
    have hat := (minValPivot_at (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift p))
      (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift N))
      (Syn.shift (Syn.shift r0)) (Syn.shift (Syn.shift c0)) (var 1) (var 0)
      hr0' hc0' hnz' hi' Prf.hyp0).andE₂.andE₂.andE₂
    simpa only [Δ, r, c, Syn.shift, subst_minValPivotRow, subst_minValPivotCol] using hat
  exact .andI hbase.andE₁ (.andI hbase.andE₂.andE₁ (.andI hbase.andE₂.andE₂.andE₁ hall))

#print axioms zle_trans
#print axioms le_of_add_le_add_left
#print axioms nonzero_of_rationalEq
#print axioms nonzero_negative
#print axioms nonzero_of_nonzero_negative
#print axioms nonzero_divide
#print axioms nonzero_of_nonzero_divide
#print axioms value_one
#print axioms value_negative
#print axioms value_reciprocal
#print axioms value_divide
#print axioms atLeast_mono
#print axioms atLeast_zero_of_integral
#print axioms atLeast_scalarZero
#print axioms atLeast_of_rationalEq_zero
#print axioms atLeast_negative
#print axioms atLeast_add
#print axioms atLeast_subtract
#print axioms atLeast_multiply
#print axioms atLeast_multiply_integral
#print axioms atLeast_divide
#print axioms integral_divide_of_le
#print axioms clearExp_zero_of_eq_zero
#print axioms clearExp_eq_monus_of_nonzero
#print axioms clearExp_neg_exact
#print axioms integral_ratio_zero
#print axioms clearExp_integral
#print axioms clearExp_sharp
#print axioms minValScan_bound
#print axioms minValScan_nonzero
#print axioms minValScan_min
#print axioms minValScan_spec
#print axioms minValPivot_at
#print axioms minValPivot_spec

end LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder
