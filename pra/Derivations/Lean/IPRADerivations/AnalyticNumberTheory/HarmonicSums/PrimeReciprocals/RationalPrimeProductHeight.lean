import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductFormula
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Foundations.SignedSums

/-!
# Combine the actual rational prime factors with an archimedean bound

A finite table gives one upper rational factor per candidate prime.
Once it bounds each ratio of computed negative and positive valuation
factors, a denominator-covering cutoff suffices to combine their product
with a cleared archimedean bound. The resulting inequality applies to
the same actual rational code throughout.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight

open_ipra
open RationalPrimeProductFormula
open Valuation (isP isP_01 prime_of_isP)
open FactorVector (R)
open PhiLower (le_mul_mono)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Analysis.RationalNormalForm (denominator_positive)
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero value value_power place_factor_of_value inverse_place_factor_of_value)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (positivePart negativePart parts_value)
open LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power subst_power)
open LeanProofs.IPRA.Analysis.RationalSupMetric (subst_numeratorOf subst_denominatorOf)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prod_le_bounded (f g : PTm 2) (x y N : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (ap2 (prodF g) N y) := by
  ipra_qfind_upto N with
    (le (ap2 (prodF f) (var 0) (Syn.shift x)) (ap2 (prodF g) (var 0) (Syn.shift y)))
    (le_QF _ _) [subst_le, subst_ap2]
  · exact le_congr (prod_zero f x).eqSymm (prod_zero g y).eqSymm (le_refl _)
  · exact le_congr (prod_succ f _ _).eqSymm (prod_succ g _ _).eqSymm
      (le_mul_mono Prf.hyp1 (.impE h.allOpen.wk2 Prf.hyp0))

private def mixedBody (f g : PTm 2) : PTm 2 := fstB f * sndB g

private theorem product_mix (f g : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (mixedBody f g)) N (pairT x y) ≐
      ap2 (prodF f) N x * ap2 (prodF g) N y :=
  (prod_mul_body _ _ _ _).eqTrans (congrMul
    (prod_congr_bounded _ _ _ _ _ (.allI (.impI (by
      rw [shift_pairT, inst2_fstB]; exact congrInst2 f (.eqRefl _) (fst_pair _ _)))))
    (prod_congr_bounded _ _ _ _ _ (.allI (.impI (by
      rw [shift_pairT, inst2_sndB]; exact congrInst2 g (.eqRefl _) (snd_pair _ _))))))

private def placePairBody : PTm 2 := placeFactor (var 0) (fstT (var 1)) (sndT (var 1))

private theorem place_pair_at (p a d : PTm n) :
    Γ ⊢[PRAAx] inst2 placePairBody p (pairT a d) ≐ placeFactor p a d := by
  ipra_congr (placeFactor (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, fst_pair a d, snd_pair a d]
    using [placePairBody, inst2, subst_placeFactor]

private theorem product_place (N a d : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF placePairBody) N (pairT a d) ≐ placeProduct N a d := by
  ipra_qfind_at N with
    (ap2 (prodF placePairBody) (var 0) (pairT (Syn.shift a) (Syn.shift d)) ≐
      placeProduct (var 0) (Syn.shift a) (Syn.shift d))
    (trivial) [subst_ap2, subst_pairT, subst_placeProduct]
  · exact (prod_zero _ _).eqTrans (prod2_zero placeBody _ _).eqSymm
  · exact (prod_succ _ _ _).eqTrans ((congrMul Prf.hyp0 (place_pair_at _ _ _)).eqTrans
      (by simpa only [placeProduct, place_body_at] using
        (prod2_succ placeBody (var 0) (Syn.shift a) (Syn.shift d)).eqSymm))

private theorem one_le_masked_power (p e : PTm n) : Γ ⊢[PRAAx] le one (pw p (isP p * e)) := by
  refine .orE (zero_or_succ p) ?_ (pw_one_le (Order.zero_lt_of_eq_succ Prf.hyp0) _)
  ipra_branch hp0
  refine .orE (isP_01 p)
    (le_congr (.eqRefl _) ((congrAp2 powF (mul_eq_zero_of_left Prf.hyp0) (.eqRefl p)).eqTrans (pw_zero p)).eqSymm
      (le_refl one)) ?_
  ipra_branch h1 with [hp0]
  exact lt_zero_absurd _ (le_congr (.eqRefl _) hp0 (prime_of_isP h1).andE₁)

private theorem place_product_positive (N a d : PTm n) : Γ ⊢[PRAAx] le one (placeProduct N a d) :=
  le_congr (.eqRefl _) (product_place _ _ _) (prod_one_le_bounded placePairBody (pairT a d) N (.allI (.impI (by
    rw [shift_pairT]
    exact le_congr (.eqRefl _) (place_pair_at _ _ _).eqSymm (one_le_masked_power _ _)))))

def capNumerator (T p : PTm n) : PTm n := fstT (entry T p)
def capDenominator (T p : PTm n) : PTm n := succ (sndT (entry T p))
ipra_subst capNumerator
ipra_subst capDenominator

private def numeratorBody : PTm 2 := capNumerator (var 1) (var 0)
private def denominatorBody : PTm 2 := capDenominator (var 1) (var 0)

def numeratorProduct (T N : PTm n) : PTm n := ap2 (prodF numeratorBody) N T
def denominatorProduct (T N : PTm n) : PTm n := ap2 (prodF denominatorBody) N T
ipra_subst numeratorProduct
ipra_subst denominatorProduct

def primeCaps (T N a d : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    le (capDenominator (Syn.shift T) (var 0) * placeFactor (var 0) (Syn.shift d) (Syn.shift a))
      (capNumerator (Syn.shift T) (var 0) * placeFactor (var 0) (Syn.shift a) (Syn.shift d)))

private theorem prime_products (T N a d : PTm n) (h : Γ ⊢[PRAAx] primeCaps T N a d) :
    Γ ⊢[PRAAx] le (denominatorProduct T N * placeProduct N d a) (numeratorProduct T N * placeProduct N a d) := by
  have decode {m : ℕ} {Δ : List (Fm PTm m)} (b : PTm 2) (T a d p : PTm m) : Δ ⊢[PRAAx]
      inst2 (mixedBody b placePairBody) p (pairT T (pairT a d)) ≐ inst2 b p T * placeFactor p a d := by
    simp only [mixedBody,inst2,PTm.subst_mul]
    change Δ ⊢[PRAAx] inst2 (fstB b) p (pairT T (pairT a d)) *
      inst2 (sndB placePairBody) p (pairT T (pairT a d)) ≐ _
    rw [inst2_fstB,inst2_sndB]
    exact congrMul (congrInst2 b (.eqRefl _) (fst_pair _ _))
      ((congrInst2 placePairBody (.eqRefl _) (snd_pair _ _)).eqTrans (place_pair_at _ _ _))
  exact le_congr ((product_mix denominatorBody placePairBody N T (pairT d a)).eqTrans
    (congrMul (.eqRefl _) (product_place _ _ _))) ((product_mix numeratorBody placePairBody N T (pairT a d)).eqTrans
    (congrMul (.eqRefl _) (product_place _ _ _))) (prod_le_bounded (mixedBody denominatorBody placePairBody)
    (mixedBody numeratorBody placePairBody) (pairT T (pairT d a)) (pairT T (pairT a d)) N (.allI (.impI (by
      simp only [shift_pairT]
      exact le_congr (decode denominatorBody (Syn.shift T) (Syn.shift d) (Syn.shift a) (var 0)).eqSymm
        (decode numeratorBody (Syn.shift T) (Syn.shift a) (Syn.shift d) (var 0)).eqSymm
        (by simpa [denominatorBody,numeratorBody,inst2] using Prf.impE h.allOpen.wk Prf.hyp0)))))

/-- The upper factors bound the inverse absolute rational value even
when the cutoff omits primes in its numerator. -/
theorem reciprocal_bounded (T N a d : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hd : Γ ⊢[PRAAx] R N d ≐ d) (hc : Γ ⊢[PRAAx] primeCaps T N a d) :
    Γ ⊢[PRAAx] le (d * denominatorProduct T N) (a * numeratorProduct T N) := by
  refine Common.mul_cancel_le (place_product_positive N a d) ?_
  ipra_le 𝔞 a * sl (prime_products T N a d hc) +
    𝔞 (denominatorProduct T N) * sl (finite_product_le_of_denominator_covered N a d ha hd)

/-- The actual finite height comparison, with one-sided denominator
coverage and all prime factors and archimedean denominators cleared. -/
theorem finite_height_bound (T N a d A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hd : Γ ⊢[PRAAx] le one d)
    (hcut : Γ ⊢[PRAAx] R N d ≐ d)
    (hc : Γ ⊢[PRAAx] primeCaps T N a d)
    (hinf : Γ ⊢[PRAAx] le (B * a) (A * d)) :
    Γ ⊢[PRAAx] le (B * denominatorProduct T N) (A * numeratorProduct T N) := by
  refine Common.mul_cancel_le hd ?_
  ipra_le 𝔞 B * sl (reciprocal_bounded T N a d ha hcut hc) + 𝔞 (numeratorProduct T N) * sl hinf

theorem rational_code_height_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (nonzero (var 0) ⟶ lt (denominatorOf (var 0)) (var 2) ⟶
      primeCaps (var 1) (var 2) (zabs (numeratorOf (var 0))) (denominatorOf (var 0)) ⟶
      le (var 4 * zabs (numeratorOf (var 0))) (var 3 * denominatorOf (var 0)) ⟶
      le (var 4 * denominatorProduct (var 1) (var 2)) (var 3 * numeratorProduct (var 1) (var 2))) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (finite_height_bound _ _ _ _ _ _
    Prf.hyp3 (denominator_positive _) (FactorVector.reconstruct
      (Common.pos_of_one_le (denominator_positive _)) Prf.hyp2) Prf.hyp1 Prf.hyp0)))))

/-- A signed power charge per rational prime. Both signs remain stored
until the two finite products are compared. -/
def signedCap (S p : PTm n) : ZT n := ⟨fstT (entry S p),sndT (entry S p)⟩
ipra_subst signedCap [ZT.subst]

private def upPower (S p m : PTm n) : PTm n := pw p (isP p * (m * (signedCap S p).pos))
private def downPower (S p m : PTm n) : PTm n := pw p (isP p * (m * (signedCap S p).neg))
ipra_subst upPower [FactorVector.subst_isP, signedCap]
ipra_subst downPower [FactorVector.subst_isP, signedCap]

private def powerRow (S p m : PTm n) : PTm n := pairT (upPower S p m) (pred (downPower S p m))
ipra_subst powerRow

private def powerBody : PTm 2 := powerRow (fstT (var 1)) (var 0) (sndT (var 1))

def powerCaps (S N m : PTm n) : PTm n := sequence powerBody N (pairT S m)
ipra_subst powerCaps [subst_sequence]

private theorem power_row_at (S N p m : PTm n) (h : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] entry (powerCaps S N m) p ≐ powerRow S p m := by
  refine (sequence_decode powerBody h).eqTrans ?_
  ipra_congr (powerRow (var 0) (var 1) (var 2) : PTm 3) with [fst_pair S m, .eqRefl p, snd_pair S m]
    using [powerBody, inst2, subst_powerRow]

private theorem cap_power_num (S N p m : PTm n) (h : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] capNumerator (powerCaps S N m) p ≐ upPower S p m := (power_row_at S N p m h).fstE

private theorem cap_power_den (S N p m : PTm n) (h : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] capDenominator (powerCaps S N m) p ≐ downPower S p m :=
  (congrSucc (power_row_at S N p m h).sndE).eqTrans
    (Common.pos_of_one_le (one_le_masked_power _ _)).eqSymm

private theorem masked_zero (p e : PTm n) (h : Γ ⊢[PRAAx] isP p ≐ zero) :
    Γ ⊢[PRAAx] pw p (isP p * e) ≐ one :=
  (congrAp2 powF (mul_eq_zero_of_left h) (.eqRefl p)).eqTrans (pw_zero p)

private theorem masked_one (p e : PTm n) (h : Γ ⊢[PRAAx] isP p ≐ one) :
    Γ ⊢[PRAAx] pw p (isP p * e) ≐ pw p e :=
  congrAp2 powF ((congrMul h (.eqRefl e)).eqTrans (one_mul e)) (.eqRefl p)

/-- The local inequality may be signed on either side. The scale S is
applied to the computed norm valuation at the same prime. -/
def signedBounds (T N x S m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (- (ZT.ofNat (Syn.shift S) * value (var 0) (Syn.shift x)))
      (ZT.ofNat (Syn.shift m) * signedCap (Syn.shift T) (var 0)))

private theorem signed_to_prime_cap (T N p z m : PTm n)
    (hi : Γ ⊢[PRAAx] lt p N) (hbit : Γ ⊢[PRAAx] isP p ≐ one)
    (h : Γ ⊢[PRAAx] zle (-value p z) (ZT.ofNat m * signedCap T p)) :
    Γ ⊢[PRAAx] le (capDenominator (powerCaps T N m) p *
      placeFactor p (denominatorOf z) (zabs (numeratorOf z)))
      (capNumerator (powerCaps T N m) p * placeFactor p (zabs (numeratorOf z)) (denominatorOf z)) := by
  let v := value p z
  let b := signedCap T p
  have cross : Γ ⊢[PRAAx] le (m * b.neg + negativePart v) (m * b.pos + positivePart v) := by
    have parts := ZT.toZ_eq (parts_value (Γ := Γ) v)
    have gap := zle_toZ h
    refine le_of_eq_add (d := monus ((ZT.ofNat m * b).pos + v.pos)
      (v.neg + (ZT.ofNat m * b).neg)) ?_
    apply deriveNat
    simp only [ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat] at gap
    simp only [v, b, ZT.toZ, Q.mk_mul, map_mul, Q.mk_add, map_add] at parts gap ⊢
    linear_combination parts - gap
  have hp := prime_of_isP hbit
  exact le_congr ((pw_add _ _ _).eqTrans (congrMul ((cap_power_den T N p m hi).eqTrans
      (masked_one p (m * b.neg) hbit)).eqSymm (inverse_place_factor_of_value p z v hp (ZT.derive rfl)).eqSymm))
    ((pw_add _ _ _).eqTrans (congrMul ((cap_power_num T N p m hi).eqTrans
      (masked_one p (m * b.pos) hbit)).eqSymm (place_factor_of_value p z v hp (ZT.derive rfl)).eqSymm))
    (pw_le_pw_exp (le_trans (le_succ_self one) hp.andE₁) cross)

private theorem signed_power_caps (T N x S m : PTm n) (hx : Γ ⊢[PRAAx] nonzero x)
    (h : Γ ⊢[PRAAx] signedBounds T N x S m) :
    Γ ⊢[PRAAx] primeCaps (powerCaps T N m) N
      (zabs (numeratorOf (power x S))) (denominatorOf (power x S)) := by
  unfold primeCaps
  ipra_enter [hi] with [hx] using [subst_powerCaps, subst_power, subst_numeratorOf, subst_denominatorOf,
    Foundations.GapDecision.subst_zabs, LeanProofs.IPRA.Analysis.RationalPrimeValuation.subst_nonzero]
  have all := Prf.impE (by simpa only [Fm.shift, Syn.shift] using h.allOpen.wk) hi
  refine .orE (isP_01 (var 0)) ?_ ?_
  · ipra_branch h0 with [hi]
    exact le_congr (congrMul ((cap_power_den _ _ _ _ hi).eqTrans (masked_zero _ _ h0))
      (masked_zero _ _ h0)).eqSymm (congrMul ((cap_power_num _ _ _ _ hi).eqTrans (masked_zero _ _ h0))
      (masked_zero _ _ h0)).eqSymm (le_refl _)
  · ipra_branch h1 with [hi, hx, all]
    have hp := prime_of_isP h1
    have hnum : numeratorOf (power (Syn.shift x) (Syn.shift S)) =
        ZT.subst (fun i => var i.succ) (numeratorOf (power x S)) := by
      rw [Syn.shift, Syn.shift, ← subst_power, ← subst_numeratorOf]
    have hres := signed_to_prime_cap (Syn.shift T) (Syn.shift N) (var 0) (power (Syn.shift x) (Syn.shift S)) (Syn.shift m)
      hi h1 (zle_of_toZ _ (by
        simp only [Syn.shift]
        rw [ZT.toZ_neg, ZT.toZ_eq (value_power _ _ (Syn.subst (fun i => var i.succ) S) hp hx).andE₂, ← ZT.toZ_neg]
        exact zle_toZ (.impE all hp)))
    rw [hnum] at hres
    simpa only [Syn.shift, ZT.subst] using hres

/-- Finite height on the actual rational power, with signed local
bounds and no independence assumption on the local signs. -/
theorem signed_rational_height (x T N S m A B : PTm n)
    (hx : Γ ⊢[PRAAx] nonzero x)
    (hc : Γ ⊢[PRAAx] lt (denominatorOf (power x S)) N)
    (hl : Γ ⊢[PRAAx] signedBounds T N x S m)
    (ha : Γ ⊢[PRAAx] le (B * zabs (numeratorOf (power x S))) (A * denominatorOf (power x S))) :
    Γ ⊢[PRAAx] le (B * denominatorProduct (powerCaps T N m) N) (A * numeratorProduct (powerCaps T N m) N) :=
  finite_height_bound _ _ _ _ _ _ (value_power two x S PhiLower.prime_two hx).andE₁
    (denominator_positive _) (FactorVector.reconstruct (Common.pos_of_one_le (denominator_positive _)) hc)
    (signed_power_caps T N x S m hx hl) ha

theorem signed_rational_height_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (nonzero (var 0) ⟶ lt (denominatorOf (power (var 0) (var 3))) (var 2) ⟶
      signedBounds (var 1) (var 2) (var 0) (var 3) (var 4) ⟶
      le (var 6 * zabs (numeratorOf (power (var 0) (var 3)))) (var 5 * denominatorOf (power (var 0) (var 3))) ⟶
      le (var 6 * denominatorProduct (powerCaps (var 1) (var 2) (var 4)) (var 2))
        (var 5 * numeratorProduct (powerCaps (var 1) (var 2) (var 4)) (var 2))) :=
  closeUniv 7 (.impI (.impI (.impI (.impI (signed_rational_height _ _ _ _ _ _ _
    Prf.hyp3 Prf.hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
