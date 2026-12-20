import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRingTactic
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Regression Tests for `GaussianFieldTactics` and `GaussianRingTactic`

The examples cover these tactics.

* `ipra_gauss_ring`
* `ipra_gauss_canon`
* `ipra_gauss_val_eq`
* `ipra_gauss_rep`
* `ipra_gauss_eq`
* `ipra_gauss_eval_dist` (and `ipra_gauss_bound`)
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Analysis.GaussianFieldTactics.Tests

open_ipra
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder
  (code add mul scale zeroCode oneCode normSq re im)
open LeanProofs.IPRA.Analysis.GaussianRootAlgebra (equal)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner
  (represents canonical ofGaussian qzero qadd qmul horner evaluate)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric
  (qnegative qsub bounded distanceBounded)
open LeanProofs.IPRA.Analysis.GaussianRationalL1 (rawDen rawGaussian)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal
  (conjugate normNumerator reciprocal power normLower)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (tail)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize)

section LocalWrappers

variable {n : ℕ}

private def myConj (q : PTm n) : PTm n :=
  qadd qzero (pairT (fstT q) (RationalArithmetic.negative (sndT q)))

private def myConjPair (q : PTm n) : PTm n :=
  pairT (fstT q) (RationalArithmetic.negative (sndT q))

private def myScalarZero : PTm n := normalize (ZT.ofNat zero) one

private def myEmbed (c : PTm n) : PTm n := pairT (RationalArithmetic.recode c) myScalarZero

private def myNatPt (t : PTm n) : PTm n := ofGaussian (scale t oneCode) one

private def myNatScale (t q : PTm n) : PTm n := ofGaussian (scale t (rawGaussian q)) (rawDen q)

private def myRadPt (A B : PTm n) : PTm n := ofGaussian (code (ZT.ofNat A) (ZT.ofNat zero)) B

private def localRad (A : PTm n) : PTm n := code (ZT.ofNat A) (ZT.ofNat zero)

private def localLogNum (N : PTm n) : PTm n := code ⟨num 12 * N * N, one⟩ (ZT.ofNat zero)

private def localWeightNumerator (N : PTm n) : PTm n := num 6 * N + one

end LocalWrappers

/-! ## 1. `ipra_gauss_canon` Tests -/

private theorem canon_all_constructors {n : ℕ} {Γ : List (Fm PTm n)}
    (q r a C z w N k D B : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx]
      canonical (qzero : PTm n) ⋏
      (canonical (GaussianRationalReciprocal.qone : PTm n) ⋏
      (canonical (GaussianRationalSyntheticDivision.qone : PTm n) ⋏
      (canonical (qadd q r) ⋏
      (canonical (qsub q r) ⋏
      (canonical (qmul q r) ⋏
      (canonical (qnegative q) ⋏
      (canonical (ofGaussian a D) ⋏
      (canonical (ofGaussian a (num 12 * (B * D))) ⋏
      (canonical (reciprocal q) ⋏
      (canonical (power q k) ⋏
      (canonical (horner C z k) ⋏
      (canonical (evaluate C z) ⋏
      canonical (tail C w N k))))))))))))) := by
  ipra_gauss_canon

private theorem canon_wrappers_and_meta_and {n : ℕ} {Γ : List (Fm PTm n)}
    (q r c t x a D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] canonical r)
    (hx : Γ ⊢[PRAAx] x ≐ ofGaussian a D) :
    (Γ ⊢[PRAAx] canonical (myConj q) ⋏ canonical (myConjPair r)) ∧
    (Γ ⊢[PRAAx] canonical (myEmbed c) ⋏ (canonical (myNatPt t) ⋏ canonical x)) := by
  ipra_gauss_canon

/-! ## 2. `ipra_gauss_val_eq` Tests -/

private theorem val_eq_ring_and_explicit_mk {n : ℕ} {Γ : List (Fm PTm n)}
    (N a b : PTm n) :
    Γ ⊢[PRAAx]
      equal (add (ComplexLogarithmRemainder.neg (scale N oneCode)) (scale N oneCode)) zeroCode ⋏
      equal (add (scale (num 6) (mul (scale N oneCode) (scale (two * N + one) oneCode)))
        (ComplexLogarithmRemainder.neg (scale (localWeightNumerator N) oneCode))) (localLogNum N) ⋏
      equal (GaussianRootAlgebra.sub (mul (add a b) (conjugate (add a b)))
        (mul (add a b) (add (conjugate a) (conjugate b)))) zeroCode := by
  ipra_gauss_val_eq using [localWeightNumerator]

private theorem val_eq_hypotheses {n : ℕ} {Γ : List (Fm PTm n)}
    (a b c x y z w : PTm n) (u v : ZT n)
    (h1 : Γ ⊢[PRAAx] equal a b) (h2 : Γ ⊢[PRAAx] ZT.eq u v)
    (h3 : Γ ⊢[PRAAx] x ≐ y) (hinv : Γ ⊢[PRAAx] qmul z w ≐ GaussianRationalReciprocal.qone) :
    (Γ ⊢[PRAAx] equal (mul a (code u (ZT.ofNat zero))) (mul b (code v (ZT.ofNat zero)))) ∧
    (Γ ⊢[PRAAx] equal (scale x (localRad one)) (scale y (localRad one)) ⋏
      equal (mul (mul (rawGaussian c) (rawGaussian z)) (rawGaussian w))
        (scale (rawDen z * rawDen w) (rawGaussian c))) := by
  ipra_gauss_val_eq

/-! ## 3. `ipra_gauss_rep` Tests -/

private theorem rep_constructors_and_wrappers {n : ℕ} {Γ : List (Fm PTm n)}
    (a b D E : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx]
      represents (qzero : PTm n) zeroCode one ⋏
      represents (GaussianRationalReciprocal.qone : PTm n) oneCode one ⋏
      represents (GaussianRationalSyntheticDivision.qone : PTm n) oneCode one ⋏
      represents (qadd (ofGaussian a D) (ofGaussian b D)) (add a b) D ⋏
      represents (qadd GaussianRationalReciprocal.qone (ofGaussian b D)) (add (scale D oneCode) b) D ⋏
      represents (qsub (ofGaussian a D) (ofGaussian b E)) (GaussianRootAlgebra.sub (scale E a) (scale D b)) (D * E) ⋏
      represents (qmul (ofGaussian a D) GaussianRationalSyntheticDivision.qone) a D ⋏
      represents (qnegative (ofGaussian a D)) (ComplexLogarithmRemainder.neg a) D := by
  refine .andI (by ipra_gauss_rep) (.andI (by ipra_gauss_rep) (.andI (by ipra_gauss_rep)
    (.andI (by ipra_gauss_rep) (.andI (by ipra_gauss_rep) (.andI (by ipra_gauss_rep)
      (.andI (by ipra_gauss_rep) (by ipra_gauss_rep)))))))

private theorem rep_conj_embed_natscale_power {n : ℕ} {Γ : List (Fm PTm n)}
    (q a D c t k : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    (Γ ⊢[PRAAx] represents (myConj (ofGaussian a D)) (conjugate a) D) ∧
    (Γ ⊢[PRAAx] represents (myEmbed c) (code (RationalSupMetric.numeratorOf c) (ZT.ofNat zero))
      (RationalSupMetric.denominatorOf c)) ∧
    (Γ ⊢[PRAAx] represents (myNatScale t q) (scale t (rawGaussian q)) (rawDen q)) ∧
    (Γ ⊢[PRAAx] represents (myNatScale t (ofGaussian a D)) (scale t a) D) ∧
    (Γ ⊢[PRAAx] represents (power (ofGaussian a D) zero) oneCode one) ∧
    (Γ ⊢[PRAAx] represents (power (ofGaussian a D) one) a D) ∧
    (Γ ⊢[PRAAx] represents (power (ofGaussian a D) two) (mul a a) (D * D)) ∧
    (Γ ⊢[PRAAx] represents (power (ofGaussian a D) (num 3)) (ComplexLogarithmRemainder.power a (num 3)) (pw D (num 3))) ∧
    (Γ ⊢[PRAAx] represents (power (ofGaussian a D) (succ two)) (mul (mul a a) a) ((D * D) * D)) ∧
    (Γ ⊢[PRAAx] represents (power (ofGaussian a D) k) (ComplexLogarithmRemainder.power a k) (pw D k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ipra_gauss_rep

private theorem rep_reciprocal_and_cross_no_pos {n : ℕ} {Γ : List (Fm PTm n)}
    (q a D E R dummy : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le one (normNumerator q))
    (hR : Γ ⊢[PRAAx] le one R) (hnl : Γ ⊢[PRAAx] normLower E R)
    (hNa : Γ ⊢[PRAAx] le one (normSq a)) :
    (Γ ⊢[PRAAx] represents (reciprocal q) (GaussianRationalReciprocal.inverseNumerator q) (normNumerator q)) ∧
    (Γ ⊢[PRAAx] represents (reciprocal E) (GaussianRationalReciprocal.inverseNumerator E) (normNumerator E)) ∧
    (Γ ⊢[PRAAx] represents (reciprocal (ofGaussian a D)) (scale D (conjugate a)) (normSq a)) ∧
    (Γ ⊢[PRAAx] represents (qzero : PTm n) zeroCode dummy) ∧
    ([represents q a D ⋏ le one D] ⊢[PRAAx] represents (qadd q GaussianRationalReciprocal.qone)
      (add a (scale D oneCode)) D) := by
  refine ⟨by ipra_gauss_rep, by ipra_gauss_rep, by ipra_gauss_rep, by ipra_gauss_rep, ?_⟩
  ipra_gauss_rep

/-! ## 4. `ipra_gauss_eq` Tests -/

private theorem eq_field_identities_and_synthetic {n : ℕ} {Γ : List (Fm PTm n)}
    (q r s w c y z : PTm n) (hq : Γ ⊢[PRAAx] canonical q) (hr : Γ ⊢[PRAAx] canonical r) :
    (Γ ⊢[PRAAx]
      qadd q r ≐ qadd r q ⋏
      qmul (qmul q r) s ≐ qmul q (qmul r s) ⋏
      qmul q (qadd r s) ≐ qadd (qmul q r) (qmul q s) ⋏
      qsub (qadd q r) q ≐ r ⋏
      qadd q (qsub r q) ≐ r ⋏
      qadd q (qnegative q) ≐ qzero ⋏
      qmul qzero q ≐ qzero ⋏
      qmul q GaussianRationalReciprocal.qone ≐ q ⋏
      qmul q GaussianRationalSyntheticDivision.qone ≐ q) ∧
    (Γ ⊢[PRAAx]
      qadd (qmul (qadd (qmul (qsub y z) w) r) y) c ≐
        qadd (qmul (qsub y z) (qadd (qmul w y) r)) (qadd (qmul r z) c)) := by
  ipra_gauss_eq

private theorem eq_role_a_b_power_reciprocal_using {n : ℕ} {Γ : List (Fm PTm n)}
    (x h z c t w q r R N a D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] x ≐ qadd (ofGaussian a D) GaussianRationalReciprocal.qone)
    (unit : Γ ⊢[PRAAx] qmul w (myConj w) ≐ GaussianRationalReciprocal.qone)
    (hinv : Γ ⊢[PRAAx] qmul z w ≐ GaussianRationalReciprocal.qone)
    (hR : Γ ⊢[PRAAx] le one R) (hnl : Γ ⊢[PRAAx] normLower q R)
    (hN : Γ ⊢[PRAAx] le one (normNumerator r)) :
    (Γ ⊢[PRAAx] qsub x (ofGaussian a D) ≐ GaussianRationalReciprocal.qone) ∧
    (Γ ⊢[PRAAx] qmul t (qsub GaussianRationalReciprocal.qone (qmul w (myConj w))) ≐ qzero) ∧
    (Γ ⊢[PRAAx] qmul (qadd (qadd (qmul h z) c) t) w ≐ qadd h (qmul w (qadd t c))) ∧
    (Γ ⊢[PRAAx] qmul q (reciprocal q) ≐ GaussianRationalReciprocal.qone) ∧
    (Γ ⊢[PRAAx] qmul r (reciprocal r) ≐ GaussianRationalSyntheticDivision.qone) ∧
    (Γ ⊢[PRAAx] power q two ≐ qmul q q ⋏ power (qmul q r) two ≐ qmul (power q two) (power r two)) ∧
    (Γ ⊢[PRAAx] qadd (qmul (myNatPt N) (qadd GaussianRationalReciprocal.qone
        (ofGaussian (code ⟨two * N, one⟩ (ZT.ofNat zero)) two)))
        (ofGaussian (ComplexLogarithmRemainder.neg (scale (localWeightNumerator N) oneCode)) (num 12)) ≐
      ofGaussian (localLogNum N) (num 12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ipra_gauss_eq
  · ipra_gauss_eq
  · ipra_gauss_eq
  · ipra_gauss_eq
  · ipra_gauss_eq
  · ipra_gauss_eq
  · ipra_gauss_eq using [localWeightNumerator]

/-! ## 5. `ipra_gauss_eval_dist` & `ipra_gauss_bound` Tests -/

private theorem eval_dist_exact_zero_and_auto_bounds {n : ℕ} {Γ : List (Fm PTm n)}
    (a b q A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    (Γ ⊢[PRAAx] distanceBounded (qadd a b) (qadd b a) zero one) ∧
    (Γ ⊢[PRAAx] distanceBounded (qsub (qadd a b) a) b zero D) ∧
    (Γ ⊢[PRAAx] bounded (qsub q q) zero D) ∧
    (Γ ⊢[PRAAx] bounded (myNatPt A) A one) ∧
    (Γ ⊢[PRAAx] bounded (myRadPt A (two * D)) A D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ipra_gauss_eval_dist
  · ipra_gauss_eval_dist
  · ipra_gauss_bound
  · ipra_gauss_bound
  · ipra_gauss_eval_dist

private theorem eval_dist_partial_reduction {n : ℕ} {Γ : List (Fm PTm n)}
    (x y A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hxy : (Γ ⊢[PRAAx] equal zero zero) → (Γ ⊢[PRAAx] le (x + y) A)) :
    Γ ⊢[PRAAx] distanceBounded (myRadPt (x + y) B) qzero A B := by
  ipra_gauss_eval_dist
  have hx := hxy (by ipra_alg)
  exact Common.mul_le_mul hx hx

/-! ## 6. v1.1 Regressions (`withContext`, `normSq` positivity, wrapper peeling, explicit hints) -/

private theorem v1_1_regressions {n : ℕ} {Γ : List (Fm PTm n)}
    (A D p a q₁ E : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hD : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le one p)
    (mkE : (Γ ⊢[PRAAx] equal zero zero) → (Γ ⊢[PRAAx] le one E))
    (mkRep : (Γ ⊢[PRAAx] equal zero zero) → (Γ ⊢[PRAAx] represents q₁ oneCode E)) :
    (Γ ⊢[PRAAx] reciprocal (ofGaussian (scale A oneCode) D) ≐ ofGaussian (scale D oneCode) A) ∧
    (Γ ⊢[PRAAx] reciprocal GaussianRationalReciprocal.qone ≐ GaussianRationalReciprocal.qone) ∧
    (Γ ⊢[PRAAx] bounded (myRadPt one (pw p a)) one one) ∧
    (Γ ⊢[PRAAx] bounded q₁ one one) := by
  have _hA' : Γ ⊢[PRAAx] le one A := hA
  let _z := ofGaussian (scale A oneCode) D
  refine ⟨?_, ?_, ?_, ?_⟩
  · ipra_gauss_eq
  · ipra_gauss_eq
  · ipra_gauss_bound
  · ipra_gauss_bound with [mkE (by ipra_alg), mkRep (by ipra_alg)]

/-! ## 7. v1.2 Regressions (`withContext`, `gft_wk`, formula-wrapper hints, `ZT.mk` `normSq`) -/

private def myValEqLaw {n : ℕ} (a b : PTm n) : Fm PTm n := equal a b

private theorem v1_2_regressions {n : ℕ} {Γ : List (Fm PTm n)}
    (A D E a q₁ : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hQ : (r : PTm n) → Γ ⊢[PRAAx] q₁ ≐ ofGaussian (scale r oneCode) D)
    (hLaw : Γ ⊢[PRAAx] myValEqLaw (code (ZT.ofNat a) (ZT.ofNat one)) (code (ZT.ofNat D) (ZT.ofNat one))) :
    (Γ ⊢[PRAAx] q₁ ≐ ofGaussian (scale (A + D) oneCode) D) ∧
    (Γ ⊢[PRAAx] (le one E ⟶ reciprocal (ofGaussian (scale E oneCode) D) ≐ ofGaussian (scale D oneCode) E)) ∧
    (Γ ⊢[PRAAx] myValEqLaw (scale A oneCode) (code (ZT.ofNat A) (ZT.ofNat zero))) ∧
    (Γ ⊢[PRAAx] myValEqLaw (add (code (ZT.ofNat a) (ZT.ofNat one)) zeroCode) (code (ZT.ofNat D) (ZT.ofNat one))) ∧
    (Γ ⊢[PRAAx] bounded (ofGaussian (code (ZT.ofNat zero) ⟨one, zero⟩) D) one D) ∧
    (Γ ⊢[PRAAx] bounded (ofGaussian (code (ZT.ofNat zero) ⟨zero, one⟩) D) one D) := by
  let r := A + D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ipra_gauss_eq with [hQ r]
  · refine .impI ?_
    have hD' := hD
    ipra_gauss_eq
  · ipra_gauss_val_eq
  · ipra_gauss_val_eq with [hLaw]
  · ipra_gauss_bound
  · ipra_gauss_bound

/-! ## 8. Gaussian polynomial identities -/

private theorem ring_distributes {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) :
    Γ ⊢[PRAAx] equal (mul a (GaussianRootAlgebra.sub b c))
      (GaussianRootAlgebra.sub (mul a b) (mul a c)) := by
  ipra_gauss_ring

private theorem ring_quarter_turn {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) :
    let i : PTm n := code (ZT.ofNat zero) (ZT.ofNat one)
    Γ ⊢[PRAAx] ZT.eq (im (mul i a)) (re a) := by
  intro i
  -- The real coordinates agree, but the imaginary coordinates differ by one.
  fail_if_success (have _ : Γ ⊢[PRAAx] equal (add a i) a := by ipra_gauss_ring [i])
  ipra_gauss_ring [i]

private theorem ring_scaled_norm {n : ℕ} {Γ : List (Fm PTm n)} (t a : PTm n) :
    Γ ⊢[PRAAx] normSq (mul (localRad t) a) ≐ (t * t) * normSq a := by
  ipra_gauss_ring [localRad]

end LeanProofs.IPRA.Analysis.GaussianFieldTactics.Tests
