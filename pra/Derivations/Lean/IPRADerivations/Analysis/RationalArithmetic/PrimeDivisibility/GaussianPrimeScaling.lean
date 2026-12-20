import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Gaussian
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeCongruence
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1

/-! # Cancelling prime powers in Gaussian rational codes

Division by A times p^m costs m powers of p when p does not divide A.
The numerator is divided as a signed integer and the common positive
scale is cancelled once for both coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianPrimeScaling

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_mul' dvd_self')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_ofNat)
open ComplexLogarithmRemainder (oneCode code scale re im eval_re_code eval_im_code)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_congr radius_represents)
open GaussianNaturalFraction (natural_radius radius_embedding radius_reciprocal)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalHorner
  (qmul qmul_canonical qmul_represents ofGaussian ofGaussian_canonical ofGaussian_represents
   represents represents_cancel represents_congr)
open GaussianRationalL1 (rawDen rawGaussian raw_represents raw_den_positive)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_one im_one re_scale im_scale)
open RationalNormalForm (absolute_scale_right)
open RationalPrimeDivisibility
  (qIntegral qDivisible qDivisible_congr qDivisible_congr_exp qDivisible_of_represents qDivisible_qmul)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeCongruence (signedQuotient signedQuotient_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem divide_power {p m k : PTm n} {a : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] dvd (pw p (m+k)) (zabs a)) :
    Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat (pw p m) * signedQuotient (pw p m) a) ⋏
      dvd (pw p k) (zabs (signedQuotient (pw p m) a)) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have hm := pw_pos' pos m
  have eq := (eq_of_dvd' (pw_pos' pos (m+k)) h).eqTrans
    ((congrMul (pw_add p m k) (.eqRefl _)).eqTrans (mul_assoc _ _ _))
  have div := signedQuotient_spec (pw p m) a hm (dvd_of_eq' hm eq)
  have magnitude := (zabs_congr (ZT.toZ_eq div)).eqTrans (zabs_scale _ _)
  exact .andI div (dvd_of_eq' (pw_pos' pos k) (Common.mul_cancel_eq hm (magnitude.eqSymm.eqTrans eq)))

theorem qDivisible_mul_inv_scaled {p A m k q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] le one A)
    (hndA : Γ ⊢[PRAAx] neg (dvd p A)) (hq : Γ ⊢[PRAAx] qDivisible p (m+k) q) :
    Γ ⊢[PRAAx] qDivisible p k (qmul (ofGaussian oneCode (A * pw p m)) q) := by
  let P := pw p m
  let inv := ofGaussian oneCode (A * P)
  let D := rawDen q
  let x := signedQuotient P (numeratorOf (fstT q))
  let y := signedQuotient P (numeratorOf (sndT q))
  let X := x * ZT.ofNat (denominatorOf (sndT q))
  let Y := y * ZT.ofNat (denominatorOf (fstT q))
  have hP := pw_one_le (le_trans (le_succ_self one) hp.andE₁) m
  have hAP := Common.one_le_mul _ _ hA hP
  have hD := raw_den_positive (Γ := Γ) q
  have nd : Γ ⊢[PRAAx] neg (dvd p (A * D)) :=
    .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) (.impE hndA.wk.wk Prf.hyp0)
      (.orE (euclid_lemma_at hp.wk.wk Prf.hyp0) (.impE hq.andE₁.andE₁.wk.wk.wk Prf.hyp0)
        (.impE hq.andE₂.andE₁.wk.wk.wk Prf.hyp0)))
  have hx := divide_power (m := m) (k := k) (a := numeratorOf (fstT q)) hp hq.andE₁.andE₂
  have hy := divide_power (m := m) (k := k) (a := numeratorOf (sndT q)) hp hq.andE₂.andE₂
  have product := qmul_represents inv q oneCode (rawGaussian q) (A * P) D hAP hD
    (ofGaussian_represents _ _ hAP) (raw_represents q)
  have eq : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul oneCode (rawGaussian q))
      (scale P (code X Y)) := by
    apply equal_of_values
    · have e := ZT.toZ_eq hx.andE₁
      simp only [ZT.toZ_mul, ZT.toZ_ofNat] at e
      simp only [re_mul, re_one, im_one, re_scale, rawGaussian, eval_re_code, eval_im_code,
        X, x, P, ZT.toZ_mul, ZT.toZ_ofNat]
      linear_combination e * Groth.ι (IPRA.Q.mk Γ (denominatorOf (sndT q)))
    · have e := ZT.toZ_eq hy.andE₁
      simp only [ZT.toZ_mul, ZT.toZ_ofNat] at e
      simp only [im_mul, re_one, im_one, im_scale, rawGaussian, eval_re_code, eval_im_code,
        Y, y, P, ZT.toZ_mul, ZT.toZ_ofNat]
      linear_combination e * Groth.ι (IPRA.Q.mk Γ (denominatorOf (fstT q)))
  have value : Γ ⊢[PRAAx] represents (qmul inv q) (code X Y) (A * D) :=
    represents_cancel _ (code X Y) (A * D) P hP (represents_congr (.eqRefl _) eq (by ipra_ring) product)
  have hk := pw_pos' (Common.pos_of_two_le hp.andE₁) k
  refine qDivisible_of_represents hp (qmul_canonical _ _) (Common.one_le_mul _ _ hA hD) nd ?_ ?_ value
  · exact dvd_congr ((zabs_congr (eval_re_code X Y)).eqTrans (absolute_scale_right x _)).eqSymm
      (dvd_mul' hk _ hx.andE₂)
  · exact dvd_congr ((zabs_congr (eval_im_code X Y)).eqTrans (absolute_scale_right y _)).eqSymm
      (dvd_mul' hk _ hy.andE₂)

theorem qIntegral_mul_inv_scaled {p A m q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] le one A)
    (hndA : Γ ⊢[PRAAx] neg (dvd p A)) (hq : Γ ⊢[PRAAx] qDivisible p m q) :
    Γ ⊢[PRAAx] qIntegral p (qmul (ofGaussian oneCode (A * pw p m)) q) :=
  qDivisible_mul_inv_scaled (m := m) (k := zero) hp hA hndA
    (qDivisible_congr_exp p q (add_zero m).eqSymm hq)

theorem qDivisible_mul_inv_prime {p k q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p (succ k) q) :
    Γ ⊢[PRAAx] qDivisible p k (qmul (ofGaussian oneCode p) q) := by
  have mul : Γ ⊢[PRAAx] one * pw p one ≐ p := (one_mul _).eqTrans (pw_one p)
  have add : Γ ⊢[PRAAx] succ k ≐ one + k := (succ_eq_add_one _).eqTrans (add_comm _ _)
  exact qDivisible_congr p k (qmul_congr (radius_congr (.eqRefl one) mul) (.eqRefl q))
    (qDivisible_mul_inv_scaled (m := one) (k := k) hp (le_refl one) (not_dvd_one hp.andE₁)
      (qDivisible_congr_exp p q add hq))

theorem qDivisible_naturalPoint {p k a : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] dvd (pw p k) a) :
    Γ ⊢[PRAAx] qDivisible p k (naturalPoint a) := by
  have hr : Γ ⊢[PRAAx] zabs (re (radiusNumerator a)) ≐ a :=
    (zabs_congr (eval_re_code (ZT.ofNat a) (ZT.ofNat zero))).eqTrans (zabs_ofNat a)
  have hi : Γ ⊢[PRAAx] zabs (im (radiusNumerator a)) ≐ zero :=
    (zabs_congr (eval_im_code (ZT.ofNat a) (ZT.ofNat zero))).eqTrans (zabs_ofNat zero)
  exact qDivisible_congr p k (natural_radius a).eqSymm
    (qDivisible_of_represents hp (ofGaussian_canonical _ _ (le_refl one)) (le_refl one)
      (not_dvd_one hp.andE₁) (dvd_congr hr.eqSymm ha)
      (dvd_of_eq' (pw_pos' (Common.pos_of_two_le hp.andE₁) k) (hi.eqTrans (mul_zero _).eqSymm))
      (radius_represents a one (le_refl one)))

theorem qDivisible_naturalPoint_pow {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (m : PTm n) :
    Γ ⊢[PRAAx] qDivisible p m (naturalPoint (pw p m)) :=
  qDivisible_naturalPoint hp (dvd_self' (pw_pos' (Common.pos_of_two_le hp.andE₁) m))

theorem qDivisible_naturalPoint_prime {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qDivisible p one (naturalPoint p) :=
  qDivisible_naturalPoint hp (dvd_congr_left (pw_one p).eqSymm (dvd_self' (Common.pos_of_two_le hp.andE₁)))

theorem qDivisible_mul_prime {p k q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) :
    Γ ⊢[PRAAx] qDivisible p (succ k) (qmul (naturalPoint p) q) :=
  qDivisible_congr_exp p _ (by ipra_ring : Γ ⊢[PRAAx] one + k ≐ succ k)
    (qDivisible_qmul hp (qDivisible_naturalPoint_prime hp) hq)

theorem point_radius (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] point (radiusPoint a b) ≐ radiusPoint a b := by
  have e := radius_embedding a b hb
  exact (point_congr e.eqSymm).eqTrans ((point_embed _).eqTrans e)

theorem point_naturalPoint (a : PTm n) :
    Γ ⊢[PRAAx] point (naturalPoint a) ≐ naturalPoint a :=
  (point_congr (natural_radius a)).eqTrans ((point_radius a one (le_refl one)).eqTrans (natural_radius a).eqSymm)

theorem point_ofGaussian_oneCode {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] point (ofGaussian oneCode d) ≐ ofGaussian oneCode d :=
  point_radius one d hd

theorem qmul_naturalPoint_ofGaussian_oneCode {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] qmul (naturalPoint d) (ofGaussian oneCode d) ≐ qone :=
  (qmul_congr (natural_radius d) (.eqRefl (ofGaussian oneCode d))).eqTrans
    (radius_reciprocal one d (le_refl one) hd)

#print axioms qDivisible_mul_inv_scaled
#print axioms qIntegral_mul_inv_scaled
#print axioms qDivisible_mul_inv_prime
#print axioms qDivisible_naturalPoint_pow

end LeanProofs.IPRA.Analysis.GaussianPrimeScaling
