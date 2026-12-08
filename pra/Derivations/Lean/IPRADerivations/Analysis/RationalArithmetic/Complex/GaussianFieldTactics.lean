import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-!
# Domain Automation for Gaussian Integer Value Equality & Gaussian Rational Field Identities

Zero-fan-out leaf tactic module anchored at
`Analysis/RationalArithmetic/Distances/MetricTactics`. All Gaussian-rational operators
(`qzero`, `qone`, `qadd`, `qsub`, `qmul`, `qnegative`, `ofGaussian`, `reciprocal`, `power`,
`horner`, `evaluate`, `tail`, `qnormSq`, `bounded`, `distanceBounded`) are treated as
opaque constructors — never expanded with full default `whnf`.

Provides five user-facing tactics:
* `ipra_gauss_canon (with [h₁, …])? (using [d₁, …])?` — prove `canonical q` (and conjunctions).
* `ipra_gauss_val_eq (with [h₁, …])? (using [d₁, …])?` — prove `GaussianRootAlgebra.equal a b`
  with atomic `ZT.toZ Γ (re _)` / `ZT.toZ Γ (im _)` leaves, targeted `gft_toZ_mk`, automatic
  Gaussian-integer wrapper unfolding, hypothesis harvesting (`equal`, `ZT.eq`, `≐` via
  `values_of_code` and rational `represents_cross_of_eq`), and Gröbner closure (`ipra_alg`).
* `ipra_gauss_rep (with [h₁, …])? (using [d₁, …])?` — prove `represents q a D` by bottom-up
  representation synthesis across `qzero`, both `qone`s, `ofGaussian`, `qadd`/`qsub`/`qmul`/
  `qnegative`, conjugation pairs, real-axis embeddings, `natScale`, `power`, `reciprocal`, and
  cross-multiplication (`represents_of_cross`, without requiring `le one D`).
* `ipra_gauss_eq (with [h₁, …])? (using [d₁, …])?` — prove `lhs ≐ rhs` (and conjunctions)
  for canonical Gaussian rationals by canonicality checking, bottom-up representation synthesis,
  equality/unit-circle/inverse hypothesis harvesting, and `ipra_gauss_val_eq`.
* `ipra_gauss_eval_dist (with [h₁, …])? (using [d₁, …])?` (alias `ipra_gauss_bound`) —
  discharge `distanceBounded q r A B` or `bounded q A B` via exact-zero detection (including
  `A = zero`), or clear denominators to a clean `normSq`-simplified `le` obligation closed by
  `ipra_le!` / equality when possible, or left cleanly as a single subgoal otherwise.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Analysis.GaussianFieldTactics

open_ipra
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder
  (re im code add mul scale zeroCode oneCode normSq eval_re_code eval_im_code
    normSq_eval normSq_scale normSq_mul normSq_neg normSq_zero normSq_one)
open LeanProofs.IPRA.Analysis.GaussianRootAlgebra
  (equal equal_of_values equal_re equal_im values_of_code equal_of_code equal_refl normSq_equal
    re_add im_add re_mul im_mul re_neg im_neg re_scale im_scale re_sub im_sub
    re_zero im_zero re_one im_one)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner
  (represents canonical ofGaussian qzero qadd qmul horner evaluate
    represents_congr ofGaussian_represents canonical_pair ofGaussian_canonical
    qadd_canonical qmul_canonical represents_rescale represents_cancel
    qadd_represents qmul_represents canonical_congr canonical_unique horner_canonical
    zero_represents scalar_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric
  (qnegative qsub qnormSq bounded distanceBounded qnegative_canonical qsub_canonical
    qnormSq_canonical qnegative_represents qsub_represents bounded_of_cleared
    bounded_of_same_denominator)
open LeanProofs.IPRA.Analysis.GaussianRationalL1
  (rawDen rawGaussian raw_den_positive raw_represents)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal
  (conjugate re_conjugate im_conjugate norm_conjugate normNumerator inverseNumerator
    reciprocal reciprocal_canonical reciprocal_represents norm_positive power_canonical
    power_zero power_succ)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qzero_canonical qone_canonical)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner
  (numerator_unique tail_canonical)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize normalize_preserves_value)
open LeanProofs.IPRA.Analysis.RationalNormalForm (wellFormed normalize_well_formed)

/-! ## Section 1: Pure Kernel Helper Lemmas -/

section KernelHelpers

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- Targeted constructor `toZ` reduction leaving `ZT.toZ Γ (re a)` and `ZT.toZ Γ (im a)` atomic. -/
theorem gft_toZ_mk {p q : PTm n} :
    ZT.toZ Γ ⟨p, q⟩ = Groth.ι (Q.mk Γ p) - Groth.ι (Q.mk Γ q) := rfl

theorem qone_recip_canonical :
    Γ ⊢[PRAAx] canonical (GaussianRationalReciprocal.qone : PTm n) :=
  ofGaussian_canonical _ _ (le_refl one)

theorem qone_synth_canonical :
    Γ ⊢[PRAAx] canonical (GaussianRationalSyntheticDivision.qone : PTm n) :=
  qone_canonical

theorem qone_recip_represents :
    Γ ⊢[PRAAx] represents (GaussianRationalReciprocal.qone : PTm n) oneCode one :=
  ofGaussian_represents _ _ (le_refl one)

theorem qone_synth_represents :
    Γ ⊢[PRAAx] represents (GaussianRationalSyntheticDivision.qone : PTm n) oneCode one :=
  ofGaussian_represents _ _ (le_refl one)

theorem qzero_represents_one : Γ ⊢[PRAAx] represents (qzero : PTm n) zeroCode one :=
  zero_represents one

theorem evaluate_canonical (C z : PTm n) : Γ ⊢[PRAAx] canonical (evaluate C z) :=
  horner_canonical C z _

theorem qadd_represents_cross {q r a b E F : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b F) :
    Γ ⊢[PRAAx] represents (qadd q r) (add (scale F a) (scale E b)) (E * F) := by
  have hEF : Γ ⊢[PRAAx] le one (E * F) := RationalAlgebra.positive_product hE hF
  have hq' := represents_rescale q a E F hq
  have hr' := represents_congr (.eqRefl r) (equal_refl _) (mul_comm F E) (represents_rescale r b F E hr)
  exact qadd_represents q r _ _ (E * F) hEF hq' hr'

theorem qadd_represents_one_left {q r a b F : PTm n}
    (hF : Γ ⊢[PRAAx] le one F)
    (hq : Γ ⊢[PRAAx] represents q a one) (hr : Γ ⊢[PRAAx] represents r b F) :
    Γ ⊢[PRAAx] represents (qadd q r) (add (scale F a) b) F :=
  qadd_represents q r _ b F hF
    (represents_congr (.eqRefl q) (equal_refl _) (one_mul F) (represents_rescale q a one F hq)) hr

theorem qadd_represents_one_right {q r a b E : PTm n}
    (hE : Γ ⊢[PRAAx] le one E)
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b one) :
    Γ ⊢[PRAAx] represents (qadd q r) (add a (scale E b)) E :=
  qadd_represents q r a _ E hE hq
    (represents_congr (.eqRefl r) (equal_refl _) (one_mul E) (represents_rescale r b one E hr))

theorem qsub_represents_cross {q r a b E F : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b F) :
    Γ ⊢[PRAAx] represents (qsub q r) (GaussianRootAlgebra.sub (scale F a) (scale E b)) (E * F) := by
  have hEF : Γ ⊢[PRAAx] le one (E * F) := RationalAlgebra.positive_product hE hF
  have hq' := represents_rescale q a E F hq
  have hr' := represents_congr (.eqRefl r) (equal_refl _) (mul_comm F E) (represents_rescale r b F E hr)
  exact qsub_represents q r _ _ (E * F) hEF hq' hr'

theorem qsub_represents_one_left {q r a b F : PTm n}
    (hF : Γ ⊢[PRAAx] le one F)
    (hq : Γ ⊢[PRAAx] represents q a one) (hr : Γ ⊢[PRAAx] represents r b F) :
    Γ ⊢[PRAAx] represents (qsub q r) (GaussianRootAlgebra.sub (scale F a) b) F :=
  qsub_represents q r _ b F hF
    (represents_congr (.eqRefl q) (equal_refl _) (one_mul F) (represents_rescale q a one F hq)) hr

theorem qsub_represents_one_right {q r a b E : PTm n}
    (hE : Γ ⊢[PRAAx] le one E)
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b one) :
    Γ ⊢[PRAAx] represents (qsub q r) (GaussianRootAlgebra.sub a (scale E b)) E :=
  qsub_represents q r a _ E hE hq
    (represents_congr (.eqRefl r) (equal_refl _) (one_mul E) (represents_rescale r b one E hr))

theorem qmul_represents_one_left {q r a b F : PTm n}
    (hF : Γ ⊢[PRAAx] le one F)
    (hq : Γ ⊢[PRAAx] represents q a one) (hr : Γ ⊢[PRAAx] represents r b F) :
    Γ ⊢[PRAAx] represents (qmul q r) (mul a b) F :=
  represents_congr (.eqRefl _) (equal_refl _) (one_mul F)
    (qmul_represents q r a b one F (le_refl one) hF hq hr)

theorem qmul_represents_one_right {q r a b E : PTm n}
    (hE : Γ ⊢[PRAAx] le one E)
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b one) :
    Γ ⊢[PRAAx] represents (qmul q r) (mul a b) E :=
  represents_congr (.eqRefl _) (equal_refl _) (Common.mul_one_right E)
    (qmul_represents q r a b E one hE (le_refl one) hq hr)

/-- Cross-denominator transport of a representation, without needing `le one D`. -/
theorem represents_of_cross {q a E b D : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] represents q a E)
    (heq : Γ ⊢[PRAAx] equal (scale D a) (scale E b)) :
    Γ ⊢[PRAAx] represents q b D :=
  represents_cancel q b D E hE
    (represents_congr (.eqRefl q) heq (mul_comm E D) (represents_rescale q a E D hq))

theorem eq_of_reps {q r a b E F : PTm n}
    (hqC : Γ ⊢[PRAAx] canonical q) (hrC : Γ ⊢[PRAAx] canonical r)
    (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b F)
    (heq : Γ ⊢[PRAAx] equal (scale F a) (scale E b)) :
    Γ ⊢[PRAAx] q ≐ r :=
  canonical_unique q r (scale E b) (E * F) hqC hrC (RationalAlgebra.positive_product hE hF)
    (represents_congr (.eqRefl q) heq (.eqRefl _) (represents_rescale q a E F hq))
    (represents_congr (.eqRefl r) (equal_refl _) (mul_comm F E) (represents_rescale r b F E hr))

theorem eq_of_reps_same {q r a b E : PTm n}
    (hqC : Γ ⊢[PRAAx] canonical q) (hrC : Γ ⊢[PRAAx] canonical r)
    (hE : Γ ⊢[PRAAx] le one E)
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b E)
    (heq : Γ ⊢[PRAAx] equal a b) :
    Γ ⊢[PRAAx] q ≐ r :=
  canonical_unique q r b E hqC hrC hE (represents_congr (.eqRefl q) heq (.eqRefl _) hq) hr

/-- Extract `scale F a = scale E b` from `q ≐ r`, without requiring `le one E` or `le one F`. -/
theorem represents_cross_of_eq {q r a b E F : PTm n}
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b F)
    (heq : Γ ⊢[PRAAx] q ≐ r) :
    Γ ⊢[PRAAx] equal (scale F a) (scale E b) :=
  numerator_unique r (scale F a) (scale E b) (E * F)
    (represents_congr heq (equal_refl _) (.eqRefl _) (represents_rescale q a E F hq))
    (represents_congr (.eqRefl r) (equal_refl _) (mul_comm F E) (represents_rescale r b F E hr))

theorem represents_same_of_eq {q r a b E : PTm n}
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b E)
    (heq : Γ ⊢[PRAAx] q ≐ r) :
    Γ ⊢[PRAAx] equal a b :=
  numerator_unique r a b E (represents_congr heq (equal_refl _) (.eqRefl _) hq) hr

theorem pair_conj_represents {q a E : PTm n} (hq : Γ ⊢[PRAAx] represents q a E) :
    Γ ⊢[PRAAx] represents (pairT (fstT q) (RationalArithmetic.negative (sndT q))) (conjugate a) E := by
  refine .andI
    (scalar_congr (fst_pair _ _).eqSymm ?_ (.eqRefl _) (Prf.andE₁ hq))
    (scalar_congr (snd_pair _ _).eqSymm ?_ (.eqRefl _)
      (RationalRepresentations.represents_negative _ _ _ (Prf.andE₂ hq)))
  · apply ZT.derive; simp only [re_conjugate]
  · apply ZT.derive; simp only [im_conjugate, ZT.toZ_neg]

theorem qadd_zero_pair_conj_represents {q a E : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] represents q a E) :
    Γ ⊢[PRAAx] represents (qadd qzero (pairT (fstT q) (RationalArithmetic.negative (sndT q))))
      (conjugate a) E := by
  have heq : Γ ⊢[PRAAx] equal (add zeroCode (conjugate a)) (conjugate a) := by
    apply equal_of_values <;> simp only [re_add, im_add, re_zero, im_zero] <;> ring
  exact represents_congr (.eqRefl _) heq (.eqRefl _)
    (qadd_represents _ _ _ _ E hE (zero_represents E) (pair_conj_represents hq))

theorem embed_pair_canonical (c : PTm n) :
    Γ ⊢[PRAAx] canonical (pairT (RationalArithmetic.recode c) (normalize (ZT.ofNat zero) one)) :=
  canonical_pair _ _ (RationalArithmetic.recode_guard c) (normalize_well_formed _ _ (le_refl one))

theorem embed_pair_represents_of_scalar {c : PTm n} {a : ZT n} {A : PTm n}
    (hc : Γ ⊢[PRAAx] RationalArithmetic.represents c a A) :
    Γ ⊢[PRAAx] represents (pairT (RationalArithmetic.recode c) (normalize (ZT.ofNat zero) one))
      (code a (ZT.ofNat zero)) A := by
  have hrec : Γ ⊢[PRAAx] RationalArithmetic.represents (RationalArithmetic.recode c) a A := by
    apply RationalNormalForm.positive_integer_cancel (denominatorOf c) _ _
      (RationalArgmin.denominator_positive c)
    ipra_lc [RationalArithmetic.represents]
      𝔞 (denominatorOf (RationalArithmetic.recode c)) * ZT.toZ_eq hc +
        𝔞 A * ZT.toZ_eq (RationalArithmetic.recode_value c)
  have hzero : Γ ⊢[PRAAx] RationalArithmetic.represents (normalize (ZT.ofNat zero) one)
      (ZT.ofNat zero) A := by
    have h0 := normalize_preserves_value (Γ := Γ) (ZT.ofNat zero) one (le_refl one)
    ipra_lc [zero_mul, Common.mul_one_right, RationalArithmetic.represents] 𝔞 A * ZT.toZ_eq h0
  refine .andI
    (scalar_congr (fst_pair _ _).eqSymm ?_ (.eqRefl _) hrec)
    (scalar_congr (snd_pair _ _).eqSymm ?_ (.eqRefl _) hzero)
  · apply ZT.derive; simp only [eval_re_code]
  · apply ZT.derive; simp only [eval_im_code]

theorem embed_pair_represents (c : PTm n) :
    Γ ⊢[PRAAx] represents (pairT (RationalArithmetic.recode c) (normalize (ZT.ofNat zero) one))
      (code (numeratorOf c) (ZT.ofNat zero)) (denominatorOf c) :=
  embed_pair_represents_of_scalar (RationalRepresentations.represents_self c)

theorem natScale_represents_of_rep {q a E t : PTm n}
    (_hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] represents q a E) :
    Γ ⊢[PRAAx] represents (ofGaussian (scale t (rawGaussian q)) (rawDen q)) (scale t a) E := by
  have hcross := represents_cross_of_eq hq (raw_represents q) (.eqRefl q)
  have hr := equal_re hcross
  have hi := equal_im hcross
  simp only [re_scale, im_scale] at hr hi
  refine represents_of_cross (raw_den_positive q)
    (ofGaussian_represents _ _ (raw_den_positive q)) ?_
  apply equal_of_values
  · simp only [re_scale]
    linear_combination -𝔞 t * hr
  · simp only [im_scale]
    linear_combination -𝔞 t * hi

theorem power_zero_represents (q : PTm n) :
    Γ ⊢[PRAAx] represents (GaussianRationalReciprocal.power q zero) oneCode one :=
  represents_congr (power_zero q).eqSymm (equal_refl _) (.eqRefl _) qone_recip_represents

theorem power_one_represents {q a E : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] represents q a E) :
    Γ ⊢[PRAAx] represents (GaussianRationalReciprocal.power q one) a E := by
  have hmul := qmul_represents_one_left hE qone_recip_represents hq
  have heq : Γ ⊢[PRAAx] equal (mul oneCode a) a := by
    apply equal_of_values <;> simp only [re_mul, im_mul, re_one, im_one] <;> ring
  exact represents_congr ((power_succ q zero).eqTrans (GaussianRationalSyntheticDivision.qmul_congr (power_zero q) (.eqRefl q))).eqSymm
    heq (.eqRefl E) hmul

theorem power_succ_represents {q k p a E F : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (hp : Γ ⊢[PRAAx] represents (GaussianRationalReciprocal.power q k) p E)
    (hq : Γ ⊢[PRAAx] represents q a F) :
    Γ ⊢[PRAAx] represents (GaussianRationalReciprocal.power q (succ k)) (mul p a) (E * F) :=
  represents_congr (power_succ q k).eqSymm (equal_refl _) (.eqRefl _)
    (qmul_represents _ _ p a E F hE hF hp hq)

theorem power_succ_represents_one {q k p a : PTm n}
    (hp : Γ ⊢[PRAAx] represents (GaussianRationalReciprocal.power q k) p one)
    (hq : Γ ⊢[PRAAx] represents q a one) :
    Γ ⊢[PRAAx] represents (GaussianRationalReciprocal.power q (succ k)) (mul p a) one :=
  represents_congr (power_succ q k).eqSymm (equal_refl _) (.eqRefl _)
    (qmul_represents_one_left (le_refl one) hp hq)

theorem power_represents {q a E : PTm n} (k : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] represents q a E) :
    Γ ⊢[PRAAx] represents (GaussianRationalReciprocal.power q k)
      (ComplexLogarithmRemainder.power a k) (pw E k) := by
  have all : Γ ⊢[PRAAx] .all
      (represents (GaussianRationalReciprocal.power (Syn.shift q) (var 0))
        (ComplexLogarithmRemainder.power (Syn.shift a) (var 0)) (pw (Syn.shift E) (var 0))) := by
    ipra_qfind (by trivial) [GaussianRationalHorner.subst_represents,
      GaussianRationalReciprocal.subst_power, ComplexLogarithmRemainder.subst_power, subst_ap2]
    · exact represents_congr (power_zero q).eqSymm
        (equal_of_code (ComplexLogarithmRemainder.power_zero a).eqSymm) (pw_zero E).eqSymm
        qone_recip_represents
    · let Δ := represents (GaussianRationalReciprocal.power (Syn.shift q) (var 0))
          (ComplexLogarithmRemainder.power (Syn.shift a) (var 0)) (pw (Syn.shift E) (var 0)) ::
          Γ.map Fm.shift
      have hEs : Δ ⊢[PRAAx] le one (Syn.shift E) := by
        simpa only [Fm.shift, subst_le, ConciseIPRA.PTm.subst_zero,
          ConciseIPRA.PTm.subst_succ, Syn.shift] using hE.shift.wk
      have hqs : Δ ⊢[PRAAx] represents (Syn.shift q) (Syn.shift a) (Syn.shift E) := by
        simpa only [Fm.shift, GaussianRationalHorner.subst_represents, Syn.shift] using hq.shift.wk
      have prod := qmul_represents _ _ _ _ (pw (Syn.shift E) (var 0)) (Syn.shift E)
        (pw_one_le hEs (var 0)) hEs Prf.hyp0 hqs
      exact represents_congr (power_succ (Syn.shift q) (var 0)).eqSymm
        (equal_of_code (ComplexLogarithmRemainder.power_succ (Syn.shift a) (var 0)).eqSymm)
        (pw_succ (Syn.shift E) (var 0)).eqSymm prod
  ipra_simpa_inst [GaussianRationalHorner.subst_represents,
    GaussianRationalReciprocal.subst_power, ComplexLogarithmRemainder.subst_power, subst_ap2] using
    Prf.allE k all

theorem pos_right_of_pos_mul {A B : PTm n} (h : Γ ⊢[PRAAx] le one (A * B)) :
    Γ ⊢[PRAAx] le one B := by
  refine .orE (zero_or_succ B) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
  have hzero : (B ≐ zero) :: Γ ⊢[PRAAx] A * B ≐ zero :=
    (congrMul (.eqRefl A) Prf.hyp0).eqTrans ((mul_comm A zero).eqTrans (zero_mul A))
  have h10 : (B ≐ zero) :: Γ ⊢[PRAAx] le one zero := le_congr (.eqRefl _) hzero h.wk
  exact le_lt_absurd (le one B) (le_refl zero) h10

theorem normSq_pos_of_rep {q a E : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] represents q a E)
    (hN : Γ ⊢[PRAAx] le one (normNumerator q)) :
    Γ ⊢[PRAAx] le one (normSq a) := by
  have hcross := represents_cross_of_eq hq (raw_represents q) (.eqRefl q)
  have hns : Γ ⊢[PRAAx] (E * E) * normNumerator q ≐ (rawDen q * rawDen q) * normSq a :=
    (normSq_scale E (rawGaussian q)).eqSymm.eqTrans
      ((normSq_equal hcross).eqSymm.eqTrans (normSq_scale (rawDen q) a))
  have hpos : Γ ⊢[PRAAx] le one ((rawDen q * rawDen q) * normSq a) :=
    le_congr (.eqRefl _) hns (RationalAlgebra.positive_product (RationalAlgebra.positive_product hE hE) hN)
  exact pos_right_of_pos_mul hpos

theorem normNumerator_pos_of_rep {q a E : PTm n}
    (_hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] represents q a E)
    (hN : Γ ⊢[PRAAx] le one (normSq a)) :
    Γ ⊢[PRAAx] le one (normNumerator q) := by
  have hcross := represents_cross_of_eq hq (raw_represents q) (.eqRefl q)
  have hns : Γ ⊢[PRAAx] (rawDen q * rawDen q) * normSq a ≐ (E * E) * normNumerator q :=
    (normSq_scale (rawDen q) a).eqSymm.eqTrans
      ((normSq_equal hcross).eqTrans (normSq_scale E (rawGaussian q)))
  have hpos : Γ ⊢[PRAAx] le one ((E * E) * normNumerator q) :=
    le_congr (.eqRefl _) hns
      (RationalAlgebra.positive_product (RationalAlgebra.positive_product (raw_den_positive q) (raw_den_positive q)) hN)
  exact pos_right_of_pos_mul hpos

theorem reciprocal_represents_of_rep {q a E : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] represents q a E)
    (hN : Γ ⊢[PRAAx] le one (normSq a)) :
    Γ ⊢[PRAAx] represents (reciprocal q) (scale E (conjugate a)) (normSq a) := by
  have hNn : Γ ⊢[PRAAx] le one (normNumerator q) := normNumerator_pos_of_rep hE hq hN
  have hrec := reciprocal_represents q hNn
  have hcross := represents_cross_of_eq hq (raw_represents q) (.eqRefl q)
  have hr := equal_re hcross
  have hi := equal_im hcross
  simp only [re_scale, im_scale] at hr hi
  refine represents_of_cross hNn hrec (.andI ?_ ?_)
  · apply RationalNormalForm.positive_integer_cancel E _ _ hE
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, re_scale, re_conjugate, inverseNumerator, normNumerator]
    rw [normSq_eval, normSq_eval]
    linear_combination
      -((ZT.toZ Γ (re a) ^ 2 + ZT.toZ Γ (im a) ^ 2) * 𝔞 (rawDen q)) * hr +
      ZT.toZ Γ (re a) * (𝔞 E * ZT.toZ Γ (re (rawGaussian q)) + 𝔞 (rawDen q) * ZT.toZ Γ (re a)) * hr +
      ZT.toZ Γ (re a) * (𝔞 E * ZT.toZ Γ (im (rawGaussian q)) + 𝔞 (rawDen q) * ZT.toZ Γ (im a)) * hi
  · apply RationalNormalForm.positive_integer_cancel E _ _ hE
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, im_scale, im_conjugate, inverseNumerator, normNumerator]
    rw [normSq_eval, normSq_eval]
    linear_combination
      ((ZT.toZ Γ (re a) ^ 2 + ZT.toZ Γ (im a) ^ 2) * 𝔞 (rawDen q)) * hi -
      ZT.toZ Γ (im a) * (𝔞 E * ZT.toZ Γ (re (rawGaussian q)) + 𝔞 (rawDen q) * ZT.toZ Γ (re a)) * hr -
      ZT.toZ Γ (im a) * (𝔞 E * ZT.toZ Γ (im (rawGaussian q)) + 𝔞 (rawDen q) * ZT.toZ Γ (im a)) * hi

theorem bounded_of_zero_rep {q a E A B : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] represents q a E) (hz : Γ ⊢[PRAAx] equal a zeroCode) :
    Γ ⊢[PRAAx] bounded q A B := by
  have hq0 := represents_congr (.eqRefl q) hz (.eqRefl E) hq
  refine bounded_of_cleared q zeroCode E A B hE hB hq0 ?_
  have hleft : Γ ⊢[PRAAx] (B * B) * normSq (zeroCode : PTm n) ≐ zero :=
    (congrMul (.eqRefl _) normSq_zero).eqTrans ((mul_comm (B * B) zero).eqTrans (zero_mul (B * B)))
  exact le_congr hleft.eqSymm (.eqRefl _) (zero_le _)

theorem distanceBounded_of_same_rep {q r a b E A B : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b E)
    (heq : Γ ⊢[PRAAx] equal a b) :
    Γ ⊢[PRAAx] distanceBounded q r A B := by
  have hs := qsub_represents q r a b E hE hq hr
  have hsub0 : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub a b) zeroCode := by
    apply equal_of_values
    · simp only [re_sub, re_zero]; rw [equal_re heq]; ring
    · simp only [im_sub, im_zero]; rw [equal_im heq]; ring
  exact bounded_of_zero_rep hE hB hs hsub0

theorem distanceBounded_of_cross_eq {q r a b E F A B : PTm n}
    (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] represents q a E) (hr : Γ ⊢[PRAAx] represents r b F)
    (heq : Γ ⊢[PRAAx] equal (scale F a) (scale E b)) :
    Γ ⊢[PRAAx] distanceBounded q r A B := by
  have hs := qsub_represents_cross hE hF hq hr
  have hsub0 : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub (scale F a) (scale E b)) zeroCode := by
    apply equal_of_values
    · simp only [re_sub, re_zero]; rw [equal_re heq]; ring
    · simp only [im_sub, im_zero]; rw [equal_im heq]; ring
  exact bounded_of_zero_rep (RationalAlgebra.positive_product hE hF) hB hs hsub0

theorem normSq_code_ofNat (x y : PTm n) :
    Γ ⊢[PRAAx] normSq (code (ZT.ofNat x) (ZT.ofNat y)) ≐ x * x + y * y := by
  apply deriveNat
  simp only [ComplexLogarithmRemainder.normSq_code, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul,
    map_add, map_mul]
  ring

theorem normSq_code_ofNat_re (x : PTm n) :
    Γ ⊢[PRAAx] normSq (code (ZT.ofNat x) (ZT.ofNat zero)) ≐ x * x := by
  apply deriveNat
  simp only [ComplexLogarithmRemainder.normSq_code, ZT.toZ_ofNat, Q.mk_zero, Q.mk_mul,
    map_zero, map_mul]
  ring

theorem normSq_code_ofNat_im (y : PTm n) :
    Γ ⊢[PRAAx] normSq (code (ZT.ofNat zero) (ZT.ofNat y)) ≐ y * y := by
  apply deriveNat
  simp only [ComplexLogarithmRemainder.normSq_code, ZT.toZ_ofNat, Q.mk_zero, Q.mk_mul,
    map_zero, map_mul]
  ring

theorem normSq_code_neg_re (x y : ZT n) :
    Γ ⊢[PRAAx] normSq (code (-x) y) ≐ normSq (code x y) := by
  apply deriveNat
  simp only [ComplexLogarithmRemainder.normSq_code, ZT.toZ_neg]
  ring

theorem normSq_code_neg_im (x y : ZT n) :
    Γ ⊢[PRAAx] normSq (code x (-y)) ≐ normSq (code x y) := by
  apply deriveNat
  simp only [ComplexLogarithmRemainder.normSq_code, ZT.toZ_neg]
  ring

theorem normSq_scale_oneCode (t : PTm n) :
    Γ ⊢[PRAAx] normSq (scale t oneCode) ≐ t * t :=
  (normSq_scale t oneCode).eqTrans ((congrMul (.eqRefl _) normSq_one).eqTrans (Common.mul_one_right (t * t)))

theorem normSq_sub_zero_right (a : PTm n) :
    Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub a zeroCode) ≐ normSq a := by
  apply deriveNat
  rw [normSq_eval, normSq_eval]
  simp only [re_sub, im_sub, re_zero, im_zero]
  ring

theorem normSq_sub_zero_left (a : PTm n) :
    Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub zeroCode a) ≐ normSq a := by
  apply deriveNat
  rw [normSq_eval, normSq_eval]
  simp only [re_sub, im_sub, re_zero, im_zero]
  ring

theorem normSq_sub_scale_zero_right (a E : PTm n) :
    Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub a (scale E zeroCode)) ≐ normSq a := by
  apply deriveNat
  rw [normSq_eval, normSq_eval]
  simp only [re_sub, im_sub, re_scale, im_scale, re_zero, im_zero]
  ring

theorem normSq_sub_scale_zero_left (a E : PTm n) :
    Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub (scale E zeroCode) a) ≐ normSq a := by
  apply deriveNat
  rw [normSq_eval, normSq_eval]
  simp only [re_sub, im_sub, re_scale, im_scale, re_zero, im_zero]
  ring

/-! Private uniform `{n} {Γ}` MetaM adapters. -/

omit Γ in
private theorem gft_wk_nil {φ : Fm PTm n} :
    ∀ {Δ : List (Fm PTm n)}, (([] : List (Fm PTm n)) ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] φ)
  | [], h => h
  | _ :: _, h => (gft_wk_nil h).wk
private theorem gft_wk {φ : Fm PTm n} (ψ : Fm PTm n) (h : Γ ⊢[PRAAx] φ) :
    (ψ :: Γ) ⊢[PRAAx] φ := h.wk
private theorem gft_eq_refl {a : PTm n} : Γ ⊢[PRAAx] a ≐ a := .eqRefl a
private theorem gft_eq_symm {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] b ≐ a := h.eqSymm
private theorem gft_eq_trans {a b c : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] b ≐ c) :
    Γ ⊢[PRAAx] a ≐ c := h1.eqTrans h2
private theorem gft_congr_add {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a')
    (h2 : Γ ⊢[PRAAx] b ≐ b') : Γ ⊢[PRAAx] a + b ≐ a' + b' := congrAdd h1 h2
private theorem gft_congr_mul {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a')
    (h2 : Γ ⊢[PRAAx] b ≐ b') : Γ ⊢[PRAAx] a * b ≐ a' * b' := congrMul h1 h2
private theorem gft_and_i {φ ψ : Fm PTm n} (h1 : Γ ⊢[PRAAx] φ) (h2 : Γ ⊢[PRAAx] ψ) :
    Γ ⊢[PRAAx] φ ⋏ ψ := .andI h1 h2
private theorem gft_equal_refl (a : PTm n) : Γ ⊢[PRAAx] equal a a := equal_refl a
private theorem gft_pos_one : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl one
private theorem gft_pos_two : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
private theorem gft_pos_three :
    Γ ⊢[PRAAx] le one (GaussianCoefficientNameBounds.three : PTm n) := Common.one_le_succ two
private theorem gft_pos_succ (a : PTm n) : Γ ⊢[PRAAx] le one (succ a) := Common.one_le_succ a
private theorem gft_pos_num {k : ℕ} (hk : 1 ≤ k) : Γ ⊢[PRAAx] le one (num k : PTm n) :=
  OrderTactics.one_le_num hk
private theorem gft_pos_rawDen (q : PTm n) : Γ ⊢[PRAAx] le one (rawDen q) := raw_den_positive q
private theorem gft_pos_denOf (c : PTm n) : Γ ⊢[PRAAx] le one (denominatorOf c) :=
  RationalArgmin.denominator_positive c
private theorem gft_pos_remDen (a b c d : PTm n) :
    Γ ⊢[PRAAx] le one (GaussianRationalSyntheticDivision.remainingDen a b c d) :=
  GaussianRationalSyntheticDivision.remaining_den_positive a b c d
private theorem gft_pos_unit (s : PTm n) :
    Γ ⊢[PRAAx] le one (GaussianCoefficientNameBounds.unit s) :=
  GaussianCoefficientNameBounds.unit_positive s
private theorem gft_pos_prod {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) := RationalAlgebra.positive_product ha hb
private theorem gft_pos_add_l {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (a + b) := OrderTactics.one_le_add_right ha
private theorem gft_pos_add_r {a b : PTm n} (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a + b) := OrderTactics.one_le_add_left hb
private theorem gft_pos_pw {a k : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (pw a k) := pw_one_le ha k
private theorem gft_pos_of_lt {a x : PTm n} (h : Γ ⊢[PRAAx] lt a x) :
    Γ ⊢[PRAAx] le one x := le_trans (Common.one_le_succ a) h
private theorem gft_pos_of_eq_succ {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ succ y) :
    Γ ⊢[PRAAx] le one x := Order.zero_lt_of_eq_succ h
private theorem gft_pos_of_eq {x y : PTm n} (he : Γ ⊢[PRAAx] x ≐ y) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] le one x := le_congr (.eqRefl _) he.eqSymm hy
private theorem gft_pos_trans {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le one b := le_trans ha hab
private theorem gft_pos_norm_of_lower {q R : PTm n} (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] GaussianRationalReciprocal.normLower q R) :
    Γ ⊢[PRAAx] le one (normNumerator q) := norm_positive q R hR h
private theorem gft_pos_fact (x y : PTm n) : Γ ⊢[PRAAx] le one (ap2 factF x y) :=
  OrderTactics.factF_one_le x y
private theorem gft_wf_fst_of_can {q : PTm n} (hq : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] wellFormed (fstT q) := hq.andE₂.andE₁
private theorem gft_wf_snd_of_can {q : PTm n} (hq : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] wellFormed (sndT q) := hq.andE₂.andE₂

end KernelHelpers

/-! ## Section 2: Opaque-Safe MetaM Engine -/

section MetaEngine

open Lean Elab Tactic Meta

private def isDefEqFast (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a == b then return true
  withTransparency .reducible (withNewMCtxDepth (isDefEq a b))

private partial def zetaReduceFast (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e with
  | .fvar fv =>
    if let some val ← fv.getValue? then
      zetaReduceFast val
    else
      return e
  | .app f a => return mkApp (← zetaReduceFast f) (← zetaReduceFast a)
  | .proj nm idx s => return .proj nm idx (← zetaReduceFast s)
  | .letE _ _ val body _ => zetaReduceFast (body.instantiate1 val)
  | _ => return e

private def matchTermFast (a b : Expr) : MetaM Bool := do
  if ← isDefEqFast a b then return true
  let a' ← zetaReduceFast a
  let b' ← zetaReduceFast b
  if a' == b' then return true
  withTransparency .reducible (withNewMCtxDepth (isDefEq a' b'))

private def parsePrfExpr? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let tyW ← instantiateMVars (← withTransparency .reducible (whnf ty))
  match tyW.getAppFn.constName?, tyW.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
    if ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) then
      return some (n, Γ, ← instantiateMVars φ)
    return none
  | _, _ => return none

private def parsePrfGoal (goal : MVarId) : MetaM (Expr × Expr × Expr) :=
  goal.withContext do
    let ty ← instantiateMVars (← withTransparency .reducible (whnf (← goal.getType)))
    match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
      unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
        throwError "expected a `PRAAx` derivation goal, got theory `{ax}`"
      return (n, Γ, ← instantiateMVars φ)
    | _, _ => throwError "expected a `Prf` goal, got `{ty}`"

private def mkPrfTy (n Γ φ : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Prf
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
      some n, some Γ, some φ]

private partial def peelLetE : Expr → Expr
  | .letE _ _ val body _ => peelLetE (body.instantiate1 val)
  | e => e

private def matchFmEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.eq 4 then
    let a := φ.getAppArgs; some (a[2]!, a[3]!)
  else none

private def matchLe? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.le 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchLt? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.lt 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchCanonical? (φ : Expr) : Option Expr :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.canonical 2 then
    some φ.getAppArgs[1]!
  else none

private def matchWellFormed? (φ : Expr) : Option Expr :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalNormalForm.wellFormed 2 then
    some φ.getAppArgs[1]!
  else none

private def matchRepresents? (φ : Expr) : Option (Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.represents 4 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!)
  else none

private def matchScalarRepresents? (φ : Expr) : Option (Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.represents 4 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!)
  else none

private def matchEqual? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRootAlgebra.equal 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchZTEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.ZT.eq 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchBounded? (φ : Expr) : Option (Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded 4 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!)
  else none

private def matchDistanceBounded? (φ : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.distanceBounded 5 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

private def matchNormLower? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.normLower 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

private partial def natLitVal? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) k => (natLitVal? k).map (· + 1)
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then natLitVal? e.getAppArgs[1]!
    else none

private partial def ptmNumVal? (t : Expr) : Option Nat :=
  if t.isAppOfArity ``LeanProofs.IPRA.one 1 then some 1
  else if t.isAppOfArity ``LeanProofs.IPRA.two 1 then some 2
  else if t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.three 1 then some 3
  else if t.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then some 0
  else if t.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    (ptmNumVal? t.getAppArgs[1]!).map (· + 1)
  else if t.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    natLitVal? t.getAppArgs[1]!
  else none

private def userLsToSet (ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : MetaM NameSet := do
  let mut s : NameSet := {}
  for stx in ls do
    match stx with
    | `(Lean.Parser.Tactic.simpLemma| $id:ident) =>
      try
        let c ← resolveGlobalConstNoOverload id
        s := s.insert c
      catch _ =>
        s := s.insert id.getId
    | _ => pure ()
  return s

private def exprContainsConst (e : Expr) (c : Name) : Bool :=
  (e.find? (fun sub => sub.isConstOf c)).isSome

private partial def weakenSuffix? (e Γ' curΓ : Expr) (fuel : Nat := 12) :
    MetaM (Option Expr) := do
  if ← isDefEqFast Γ' curΓ then
    return some e
  if fuel == 0 then return none
  let ΓW ← withTransparency .reducible (whnf curΓ)
  if ΓW.isAppOfArity ``List.cons 3 then
    let args := ΓW.getAppArgs
    let ψ := args[1]!
    let tl := args[2]!
    if let some inner ← weakenSuffix? e Γ' tl (fuel - 1) then
      return some (← mkAppM ``gft_wk #[ψ, inner])
  return none

private def collectHypProofs? (e : Expr) (n Γ : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← inferType e)
  let some (n', Γ', φ) ← parsePrfExpr? ty | return none
  if !(← isDefEqFast n' n) then return none
  if let some res ← weakenSuffix? e Γ' Γ then
    return some res
  if Γ'.isAppOfArity ``List.nil 1 then
    return some (← mkAppOptM ``gft_wk_nil #[some n, some φ, some Γ, some e])
  return none

private def elabPrfTerm (label : MessageData) (stx : Term) (n Γ : Expr) : TacticM (Expr × Expr) := do
  let fmTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n]
  let φM ← mkFreshExprMVar fmTy
  let expected ← mkPrfTy n Γ φM
  let st ← saveState
  let h ← try
      (Term.withoutErrToSorry do
        let e ← Term.elabTerm stx (some expected)
        Term.synthesizeSyntheticMVarsNoPostponing
        return e : TermElabM Expr)
    catch _ =>
      restoreState st
      elabTerm stx none
  let h ← instantiateMVars h
  let ty ← instantiateMVars (← inferType h)
  let some (n', Γ', φ) ← parsePrfExpr? ty
    | throwError "{label} is not a `PRAAx` derivation (`Prf`), got `{ty}`"
  unless ← withTransparency .reducible (isDefEq n' n) do
    throwError "{label} has variable context `{n'}`, expected `{n}`"
  unless ← withTransparency .reducible (isDefEq Γ' Γ) do
    throwError "{label} has sequent context `{Γ'}`, expected `{Γ}`"
  return (h, ← instantiateMVars φ)

private partial def unpackAndHints (h hφ : Expr) (depth : Nat := 6) (budget : Nat := 24)
    (acc : Array (Expr × Expr) := #[]) : MetaM (Array (Expr × Expr)) := do
  let cur := acc.push (h, hφ)
  if depth == 0 || cur.size >= budget then return cur
  let w ← withTransparency .reducible (whnfCore hφ)
  if w.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let args := w.getAppArgs
    let h1 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₁ #[h]
    let h2 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₂ #[h]
    let cur1 ← unpackAndHints h1 args[2]! (depth - 1) budget cur
    if cur1.size >= budget then return cur1
    return ← unpackAndHints h2 args[3]! (depth - 1) budget cur1
  return cur

/-- Structured fact context harvested from sequent `Γ`, local context, and `with [...]`. -/
private structure GFTContext where
  n : Expr
  Γ : Expr
  allHints : Array (Expr × Expr) := #[]
  explicitHints : Array (Expr × Expr) := #[]
  leOne : Array (Expr × Expr) := #[]
  leAny : Array (Expr × Expr × Expr) := #[]
  ltAny : Array (Expr × Expr × Expr) := #[]
  eqSucc : Array (Expr × Expr × Expr) := #[]
  normLower : Array (Expr × Expr × Expr) := #[]
  eqHints : Array (Expr × Expr × Expr) := #[]
  explicitEqHints : Array (Expr × Expr × Expr) := #[]
  canonHints : Array (Expr × Expr) := #[]
  wfHints : Array (Expr × Expr) := #[]
  repHints : Array (Expr × Expr × Expr × Expr) := #[]         -- (q, a, E, pf)
  scalarRepHints : Array (Expr × Expr × Expr × Expr) := #[]   -- (c, a, A, pf)
  equalHints : Array (Expr × Expr × Expr) := #[]              -- (a, b, pf)
  ztEqHints : Array (Expr × Expr × Expr) := #[]               -- (u, v, pf)
  extras : Array Expr := #[]
  userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  userSet : NameSet := {}

/-- Also harvest sequent hypotheses `Γ = φ₁ :: φ₂ :: ...` as `Prf` terms via `hyp0`/`wk`. -/
private partial def harvestSequentHints (n Γ : Expr) (curΓ : Expr) (wrapWk : Expr → MetaM Expr)
    (fuel : Nat := 12) (acc : Array (Expr × Expr) := #[]) : MetaM (Array (Expr × Expr)) := do
  if fuel == 0 then return acc
  let w ← withTransparency .reducible (whnfCore curΓ)
  if w.isAppOfArity ``List.cons 3 then
    let args := w.getAppArgs
    let φ := args[1]!
    let tl := args[2]!
    let hyp0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
        some n, some tl, some φ]
    let pf ← wrapWk hyp0
    let acc1 := acc.push (pf, ← instantiateMVars φ)
    let wrapNext : Expr → MetaM Expr := fun e => do
      let e' ← mkAppM ``gft_wk #[φ, e]
      wrapWk e'
    harvestSequentHints n Γ tl wrapNext (fuel - 1) acc1
  else
    return acc

private def isKnownFormulaHead (φ : Expr) : Bool :=
  (matchLe? φ).isSome || (matchLt? φ).isSome || (matchFmEq? φ).isSome ||
  (matchCanonical? φ).isSome || (matchWellFormed? φ).isSome ||
  (matchRepresents? φ).isSome || (matchScalarRepresents? φ).isSome ||
  (matchEqual? φ).isSome || (matchZTEq? φ).isSome ||
  (matchBounded? φ).isSome || (matchDistanceBounded? φ).isSome ||
  (matchNormLower? φ).isSome

private def isFormulaConnective (φ : Expr) : Bool :=
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.imp 4 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.or 4 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.bot 2 ||
  φ.isAppOfArity ``LeanProofs.IPRA.neg 3

private partial def peelKnownFormula? (φ : Expr) (fuel : Nat := 3) : MetaM (Option Expr) := do
  let cur ← instantiateMVars φ
  if isKnownFormulaHead cur then return some cur
  if fuel == 0 || isFormulaConnective cur then return none
  let curW ← withTransparency .reducible (whnfCore cur)
  if curW != cur then
    return ← peelKnownFormula? curW (fuel - 1)
  if cur.isLet || cur.isFVar then
    let next? ← match cur with
      | .letE _ _ val body _ => pure (some (peelLetE (body.instantiate1 val)))
      | .fvar fv => fv.getValue?
      | _ => pure none
    if let some u := next? then
      return ← peelKnownFormula? u (fuel - 1)
    return none
  if let some c := cur.getAppFn.constName? then
    let env ← getEnv
    if let some (.defnInfo d) := env.find? c then
      let ok := match d.hints with | .opaque => false | _ => true
      if d.all.length == 1 && ok then
        if let some u ← Meta.unfoldDefinition? cur then
          return ← peelKnownFormula? (peelLetE u) (fuel - 1)
  return none

private def registerHint (ctx : GFTContext) (h hφ : Expr) (isExplicit : Bool) :
    MetaM GFTContext := do
  let mut c := ctx
  c := { c with allHints := c.allHints.push (h, hφ) }
  if isExplicit then
    c := { c with explicitHints := c.explicitHints.push (h, hφ) }
  let hφEff ←
    if isKnownFormulaHead hφ || isFormulaConnective hφ then
      pure hφ
    else
      pure ((← peelKnownFormula? hφ 3).getD hφ)
  if let some (a, b) := matchLe? hφEff then
    if ptmNumVal? a == some 1 then
      c := { c with leOne := c.leOne.push (b, h) }
    else
      c := { c with leAny := c.leAny.push (a, b, h) }
  else if let some (a, b) := matchLt? hφEff then
    c := { c with ltAny := c.ltAny.push (a, b, h) }
  else if let some (a, b) := matchFmEq? hφEff then
    c := { c with eqHints := c.eqHints.push (a, b, h) }
    if isExplicit then
      c := { c with explicitEqHints := c.explicitEqHints.push (a, b, h) }
    if b.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
      c := { c with eqSucc := c.eqSucc.push (a, b.getAppArgs[1]!, h) }
  else if let some q := matchCanonical? hφEff then
    let hfst ← mkAppOptM ``gft_wf_fst_of_can #[some ctx.n, some ctx.Γ, some q, some h]
    let hsnd ← mkAppOptM ``gft_wf_snd_of_can #[some ctx.n, some ctx.Γ, some q, some h]
    c := { c with
      canonHints := c.canonHints.push (q, h)
      wfHints := c.wfHints.push (← mkAppM ``LeanProofs.IPRA.fstT #[q], hfst)
        |>.push (← mkAppM ``LeanProofs.IPRA.sndT #[q], hsnd) }
  else if let some x := matchWellFormed? hφEff then
    c := { c with wfHints := c.wfHints.push (x, h) }
  else if let some (q, a, E) := matchRepresents? hφEff then
    c := { c with repHints := c.repHints.push (q, a, E, h) }
  else if let some (ch, a, A) := matchScalarRepresents? hφEff then
    c := { c with scalarRepHints := c.scalarRepHints.push (ch, a, A, h) }
  else if let some (a, b) := matchEqual? hφEff then
    c := { c with equalHints := c.equalHints.push (a, b, h) }
  else if let some (u, v) := matchZTEq? hφEff then
    c := { c with ztEqHints := c.ztEqHints.push (u, v, h) }
  else if let some (q, R) := matchNormLower? hφEff then
    c := { c with normLower := c.normLower.push (q, R, h) }
  return c

private def buildGFTContext (goal : MVarId) (withTerms? : Option (Array Term))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM GFTContext := do
  let (n, Γ, _) ← parsePrfGoal goal
  let userSet ← userLsToSet userLs
  let mut ctx : GFTContext := { n, Γ, userLs, userSet }
  -- 1. Explicit `with [...]` terms first (highest priority).
  if let some terms := withTerms? then
    for tStx in terms do
      let (h, hφ) ← goal.withContext (elabPrfTerm m!"hypothesis `{tStx}`" tStx n Γ)
      ctx := { ctx with extras := ctx.extras.push h }
      let unpacked ← goal.withContext (unpackAndHints h hφ)
      for (uh, uhφ) in unpacked do
        ctx ← goal.withContext (registerHint ctx uh uhφ true)
  -- 2. Sequent hypotheses in `Γ`.
  let seqRaw ← goal.withContext (harvestSequentHints n Γ Γ pure)
  for (sh, shφ) in seqRaw do
    let unpacked ← goal.withContext (unpackAndHints sh shφ)
    for (uh, uhφ) in unpacked do
      ctx ← goal.withContext (registerHint ctx uh uhφ false)
  -- 3. Local context declarations.
  let lctx ← goal.withContext getLCtx
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      let matched? ← goal.withContext (collectHypProofs? ldecl.toExpr n Γ)
      if let some mh := matched? then
        let some (_, _, mhφ) ← goal.withContext do parsePrfExpr? (← inferType mh) | pure ()
        let unpacked ← goal.withContext (unpackAndHints mh mhφ)
        for (uh, uhφ) in unpacked do
          ctx ← goal.withContext (registerHint ctx uh uhφ false)
  return ctx

/-! ### Bounded Constructor Peeling & Stop Sets -/

private def gaussRatStopList : List Name := [
  ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero,
  ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd,
  ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul,
  ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.ofGaussian,
  ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.horner,
  ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.evaluate,
  ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative,
  ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub,
  ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnormSq,
  ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.qone,
  ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qone,
  ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.reciprocal,
  ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.power,
  ``LeanProofs.IPRA.Analysis.GaussianReciprocalHorner.tail,
  ``LeanProofs.IPRA.pairT,
  ``LeanProofs.IPRA.fstT,
  ``LeanProofs.IPRA.sndT,
  ``LeanProofs.IPRA.ap1,
  ``LeanProofs.IPRA.ap2,
  ``LeanProofs.IPRA.ap3,
  ``LeanProofs.ConciseIPRA.PTm.zero,
  ``LeanProofs.ConciseIPRA.PTm.succ,
  ``LeanProofs.IPRA.PTm.num
]

private def gaussRatStopSet : NameSet :=
  gaussRatStopList.foldl (·.insert ·) {}

private def isConjPair? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
    let c1 := e.getAppArgs[1]!
    let c2 := e.getAppArgs[2]!
    if c1.isAppOfArity ``LeanProofs.IPRA.fstT 2 &&
       c2.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.negative 2 then
      let q1 := c1.getAppArgs[1]!
      let s2 := c2.getAppArgs[1]!
      if s2.isAppOfArity ``LeanProofs.IPRA.sndT 2 then
        let q2 := s2.getAppArgs[1]!
        if q1 == q2 then some q1 else none
      else none
    else none
  else none

private def isZeroCodeNorm? (e : Expr) : MetaM Bool := do
  let e' ← withTransparency .reducible (whnf e)
  let checkZeroNorm (x : Expr) : Bool :=
    if x.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalIntegerNormalization.normalize 3 then
      let a := x.getAppArgs[1]!
      let d := x.getAppArgs[2]!
      (a.isAppOfArity ``LeanProofs.IPRA.ZT.ofNat 2 &&
        a.getAppArgs[1]!.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 &&
        ptmNumVal? d == some 1)
    else false
  if checkZeroNorm e' then return true
  if e'.getAppFn.constName?.isSome && !gaussRatStopSet.contains e'.getAppFn.constName?.get! then
    if let some u ← Meta.unfoldDefinition? e' then
      return checkZeroNorm (peelLetE u)
  return false

private def isEmbedPair? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
    let c1 := e.getAppArgs[1]!
    let c2 := e.getAppArgs[2]!
    if c1.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.recode 2 then
      if ← isZeroCodeNorm? c2 then
        return some c1.getAppArgs[1]!
  return none

private def isNatScaleOfGaussian? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.ofGaussian 3 then
    let a := e.getAppArgs[1]!
    let d := e.getAppArgs[2]!
    if a.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.scale 3 &&
       d.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalL1.rawDen 2 then
      let t := a.getAppArgs[1]!
      let g := a.getAppArgs[2]!
      let q := d.getAppArgs[1]!
      if g.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalL1.rawGaussian 2 &&
         g.getAppArgs[1]! == q then
        some (t, q)
      else none
    else none
  else none

private def isRecognizedGaussRat? (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.qone 1 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qone 1 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul 3 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.ofGaussian 3 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.horner 4 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.evaluate 3 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.reciprocal 2 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.power 3 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianReciprocalHorner.tail 5 then
    return true
  if (isConjPair? e).isSome then return true
  if (← isEmbedPair? e).isSome then return true
  return false

private partial def unfoldNonRecStep? (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  match e with
  | .letE _ _ val body _ => return some (peelLetE (body.instantiate1 val))
  | .fvar fv => return ← fv.getValue?
  | .proj nm idx st =>
    let rw1 ← withTransparency .reducible (whnfCore (.proj nm idx st))
    if rw1 != e then return some rw1
    if let some st' ← unfoldNonRecStep? st then
      return some (← withTransparency .reducible (whnfCore (.proj nm idx st')))
    return none
  | .app .. =>
    if let some c := e.getAppFn.constName? then
      if gaussRatStopSet.contains c then return none
      let env ← getEnv
      match env.find? c with
      | some (.defnInfo d) =>
        let ok := match d.hints with | .opaque => false | _ => true
        unless d.all.length == 1 && ok do return none
        -- Avoid unfolding recursive core helpers
        if let some u ← Meta.unfoldDefinition? e then
          return some (peelLetE u)
        return none
      | _ => return none
    return none
  | _ => return none

/-- Unfold wrappers up to `fuel` steps, committing ONLY if peeling reaches a recognized
Gaussian-rational constructor or unfolds a symbol explicitly listed in `userSet`. -/
private partial def peelToGaussRat? (e : Expr) (userSet : NameSet) (fuel : Nat := 8) :
    MetaM (Option Expr) := do
  let cur ← instantiateMVars e
  if ← isRecognizedGaussRat? cur then return none
  let rec loop (x : Expr) (f : Nat) (sawUser : Bool) : MetaM (Option Expr) := do
    if f == 0 then
      if sawUser then return some x else return none
    let headName? := x.getAppFn.constName?
    let userForced := match headName? with | some c => userSet.contains c | none => false
    if let some x' ← unfoldNonRecStep? x then
      let hit ← isRecognizedGaussRat? x'
      if hit then return some x'
      if x'.isLet || x'.isFVar || x'.isProj then
        if let some r ← loop x' (f - 1) (sawUser || userForced) then
          return some r
        else if userForced then
          return some x'
        else
          return none
      else
        if let some r ← loop x' (f - 1) (sawUser || userForced) then
          return some r
        else if userForced then
          return some x'
        else
          return none
    else
      if sawUser then return some x else return none
  loop cur fuel false

/-- Also unfold user-forced constants when peeling formulas like `canonical`, `equal`, `bounded`. -/
private partial def peelFormula (φ : Expr) (userSet : NameSet) (fuel : Nat := 6) : MetaM Expr := do
  let cur ← instantiateMVars φ
  if fuel == 0 then return cur
  let curW ← withTransparency .reducible (whnfCore cur)
  if curW != cur then
    return ← peelFormula curW userSet (fuel - 1)
  if let some c := cur.getAppFn.constName? then
    if userSet.contains c then
      if let some u ← Meta.unfoldDefinition? cur then
        return ← peelFormula (peelLetE u) userSet (fuel - 1)
  if cur.isLet || cur.isFVar then
    if let some u ← unfoldNonRecStep? cur then
      return ← peelFormula u userSet (fuel - 1)
  if !isKnownFormulaHead cur && !isFormulaConnective cur then
    if let some u ← peelKnownFormula? cur 3 then
      return u
  return cur

private def mkPMul (a b : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[a, b]
private def mkPAdd (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]

private def gaussIntStopList : List Name := [
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.add,
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.mul,
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.neg,
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.scale,
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.zeroCode,
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.oneCode,
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.code,
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq,
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.power,
  ``LeanProofs.IPRA.Analysis.GaussianRootAlgebra.sub,
  ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.conjugate,
  ``LeanProofs.IPRA.Analysis.GaussianRationalL1.rawGaussian,
  ``LeanProofs.IPRA.Analysis.GaussianRationalL1.rawDen,
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.re,
  ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.im,
  ``LeanProofs.IPRA.ZT.toZ,
  ``LeanProofs.IPRA.Groth.ι,
  ``LeanProofs.IPRA.ZT.ofNat,
  ``LeanProofs.IPRA.ZT.natLit,
  ``LeanProofs.IPRA.pairT,
  ``LeanProofs.IPRA.fstT,
  ``LeanProofs.IPRA.sndT,
  ``LeanProofs.IPRA.ap1,
  ``LeanProofs.IPRA.ap2,
  ``LeanProofs.IPRA.ap3,
  ``LeanProofs.ConciseIPRA.PTm.zero,
  ``LeanProofs.ConciseIPRA.PTm.succ,
  ``LeanProofs.IPRA.PTm.num
]

private def gaussIntStopSet : NameSet :=
  gaussIntStopList.foldl (·.insert ·) {}

private def gaussIntTargetHeads : NameSet :=
  [
    ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.add,
    ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.mul,
    ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.neg,
    ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.scale,
    ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.zeroCode,
    ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.oneCode,
    ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.code,
    ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq,
    ``LeanProofs.IPRA.Analysis.GaussianRootAlgebra.sub,
    ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.conjugate
  ].foldl (·.insert ·) {}

private partial def ztAbsMag? (z : Expr) : Option (Bool × Expr) :=
  if z.isAppOfArity ``LeanProofs.IPRA.ZT.ofNat 2 then
    some (false, z.getAppArgs[1]!)
  else if z.isAppOfArity ``LeanProofs.IPRA.ZT.mk 3 then
    let p := z.getAppArgs[1]!
    let q := z.getAppArgs[2]!
    if q.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
      some (false, p)
    else if p.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
      some (true, q)
    else none
  else if z.isAppOfArity ``Neg.neg 3 then
    (ztAbsMag? z.getAppArgs[2]!).map fun (neg, t) => (!neg, t)
  else none

/-- Recursively simplify clean `normSq` subterms using kernel `normSq_*` identities without expanding `normSq`. -/
private partial def simplifyNormSqTerm? (ctx : GFTContext) (e : Expr) (fuel : Nat := 8) :
    TacticM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  let e ← instantiateMVars e
  let (n, Γ) := (ctx.n, ctx.Γ)
  let mkR (e' pf : Expr) : Option (Expr × Expr) := some (e', pf)
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq 2 then
    let a := e.getAppArgs[1]!
    if a.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.zeroCode 1 then
      let z := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) n
      let pf ← mkAppOptM ``normSq_zero #[some n, some Γ]
      return mkR z pf
    if a.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.oneCode 1 then
      let p1 := mkApp (mkConst ``LeanProofs.IPRA.one) n
      let pf ← mkAppOptM ``normSq_one #[some n, some Γ]
      return mkR p1 pf
    if a.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.neg 2 then
      let b := a.getAppArgs[1]!
      let pf0 ← mkAppOptM ``normSq_neg #[some n, some Γ, some b]
      let inner := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq) #[n, b]
      if let some (e', pf1) ← simplifyNormSqTerm? ctx inner (fuel - 1) then
        let pf ← mkAppOptM ``gft_eq_trans #[some n, some Γ, some e, some inner, some e', some pf0, some pf1]
        return mkR e' pf
      return mkR inner pf0
    if a.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.conjugate 2 then
      let b := a.getAppArgs[1]!
      let pf0 ← mkAppOptM ``norm_conjugate #[some n, some Γ, some b]
      let inner := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq) #[n, b]
      if let some (e', pf1) ← simplifyNormSqTerm? ctx inner (fuel - 1) then
        let pf ← mkAppOptM ``gft_eq_trans #[some n, some Γ, some e, some inner, some e', some pf0, some pf1]
        return mkR e' pf
      return mkR inner pf0
    if a.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.scale 3 then
      let (t, b) := (a.getAppArgs[1]!, a.getAppArgs[2]!)
      if b.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.oneCode 1 then
        let tt ← mkPMul t t
        let pf ← mkAppOptM ``normSq_scale_oneCode #[some n, some Γ, some t]
        return mkR tt pf
      let pf0 ← mkAppOptM ``normSq_scale #[some n, some Γ, some t, some b]
      let inner := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq) #[n, b]
      let tt ← mkPMul t t
      if let some (b', pf1) ← simplifyNormSqTerm? ctx inner (fuel - 1) then
        let rhs ← mkPMul tt b'
        let c1 ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some tt]
        let pfMul ← mkAppOptM ``gft_congr_mul #[some n, some Γ, some tt, some tt, some inner, some b', some c1, some pf1]
        let pf ← mkAppOptM ``gft_eq_trans #[some n, some Γ, some e, some (← mkPMul tt inner), some rhs, some pf0, some pfMul]
        return mkR rhs pf
      return mkR (← mkPMul tt inner) pf0
    if a.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.mul 3 then
      let (b1, b2) := (a.getAppArgs[1]!, a.getAppArgs[2]!)
      let pf0 ← mkAppOptM ``normSq_mul #[some n, some Γ, some b1, some b2]
      let i1 := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq) #[n, b1]
      let i2 := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq) #[n, b2]
      let (r1, p1) ← match ← simplifyNormSqTerm? ctx i1 (fuel - 1) with
        | some res => pure res
        | none => pure (i1, ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some i1])
      let (r2, p2) ← match ← simplifyNormSqTerm? ctx i2 (fuel - 1) with
        | some res => pure res
        | none => pure (i2, ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some i2])
      let rhs ← mkPMul r1 r2
      let pfMul ← mkAppOptM ``gft_congr_mul #[some n, some Γ, some i1, some r1, some i2, some r2, some p1, some p2]
      let pf ← mkAppOptM ``gft_eq_trans #[some n, some Γ, some e, some (← mkPMul i1 i2), some rhs, some pf0, some pfMul]
      return mkR rhs pf
    if a.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.code 3 then
      let (x, y) := (a.getAppArgs[1]!, a.getAppArgs[2]!)
      if let (some (xNeg, rx), some (yNeg, ry)) := (ztAbsMag? x, ztAbsMag? y) then
        let xPos := mkAppN (mkConst ``LeanProofs.IPRA.ZT.ofNat) #[n, rx]
        let yPos := mkAppN (mkConst ``LeanProofs.IPRA.ZT.ofNat) #[n, ry]
        let (rhs, pfBase) ←
          if ry.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
            pure (← mkPMul rx rx, ← mkAppOptM ``normSq_code_ofNat_re #[some n, some Γ, some rx])
          else if rx.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
            pure (← mkPMul ry ry, ← mkAppOptM ``normSq_code_ofNat_im #[some n, some Γ, some ry])
          else
            pure (← mkPAdd (← mkPMul rx rx) (← mkPMul ry ry),
              ← mkAppOptM ``normSq_code_ofNat #[some n, some Γ, some rx, some ry])
        let baseNorm := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq)
          #[n, mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.code) #[n, xPos, yPos]]
        if !xNeg && !yNeg then
          return mkR rhs pfBase
        else if !xNeg && yNeg then
          let negY ← mkAppM ``Neg.neg #[yPos]
          let midNorm := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq)
            #[n, mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.code) #[n, xPos, negY]]
          let pfNegY ← mkAppOptM ``normSq_code_neg_im #[some n, some Γ, some xPos, some yPos]
          let pf ← mkAppOptM ``gft_eq_trans #[some n, some Γ, some midNorm, some baseNorm, some rhs, some pfNegY, some pfBase]
          return mkR rhs pf
        else if xNeg && !yNeg then
          let negX ← mkAppM ``Neg.neg #[xPos]
          let midNorm := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq)
            #[n, mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.code) #[n, negX, yPos]]
          let pfNegX ← mkAppOptM ``normSq_code_neg_re #[some n, some Γ, some xPos, some yPos]
          let pf ← mkAppOptM ``gft_eq_trans #[some n, some Γ, some midNorm, some baseNorm, some rhs, some pfNegX, some pfBase]
          return mkR rhs pf
        else
          let negX ← mkAppM ``Neg.neg #[xPos]
          let negY ← mkAppM ``Neg.neg #[yPos]
          let midNorm := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq)
            #[n, mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.code) #[n, xPos, negY]]
          let topNorm := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq)
            #[n, mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.code) #[n, negX, negY]]
          let pfNegY ← mkAppOptM ``normSq_code_neg_im #[some n, some Γ, some xPos, some yPos]
          let pfNegX ← mkAppOptM ``normSq_code_neg_re #[some n, some Γ, some xPos, some negY]
          let pf1 ← mkAppOptM ``gft_eq_trans #[some n, some Γ, some topNorm, some midNorm, some baseNorm, some pfNegX, some pfNegY]
          let pf ← mkAppOptM ``gft_eq_trans #[some n, some Γ, some topNorm, some baseNorm, some rhs, some pf1, some pfBase]
          return mkR rhs pf
    if a.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRootAlgebra.sub 3 then
      let (b1, b2) := (a.getAppArgs[1]!, a.getAppArgs[2]!)
      let tryZeroDrop (keep : Expr) (pf0 : Expr) : TacticM (Option (Expr × Expr)) := do
        let inner := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq) #[n, keep]
        if let some (e', pf1) ← simplifyNormSqTerm? ctx inner (fuel - 1) then
          let pf ← mkAppOptM ``gft_eq_trans #[some n, some Γ, some e, some inner, some e', some pf0, some pf1]
          return mkR e' pf
        return mkR inner pf0
      if b2.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.zeroCode 1 then
        let pf0 ← mkAppOptM ``normSq_sub_zero_right #[some n, some Γ, some b1]
        return ← tryZeroDrop b1 pf0
      if b1.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.zeroCode 1 then
        let pf0 ← mkAppOptM ``normSq_sub_zero_left #[some n, some Γ, some b2]
        return ← tryZeroDrop b2 pf0
      if b2.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.scale 3 then
        if b2.getAppArgs[2]!.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.zeroCode 1 then
          let pf0 ← mkAppOptM ``normSq_sub_scale_zero_right #[some n, some Γ, some b1, some b2.getAppArgs[1]!]
          return ← tryZeroDrop b1 pf0
      if b1.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.scale 3 then
        if b1.getAppArgs[2]!.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.zeroCode 1 then
          let pf0 ← mkAppOptM ``normSq_sub_scale_zero_left #[some n, some Γ, some b2, some b1.getAppArgs[1]!]
          return ← tryZeroDrop b2 pf0
    let canPeel : Bool :=
      match a.getAppFn.constName? with
      | some c => !gaussIntStopSet.contains c
      | none => a.isLet || a.isFVar
    if canPeel then
      if let some a' ← unfoldNonRecStep? a then
        let inner := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq) #[n, a']
        if let some (e', pf) ← simplifyNormSqTerm? ctx inner (fuel - 1) then
          return mkR e' pf
    return none
  if e.isAppOfArity ``HMul.hMul 6 then
    let (a, b) := (e.getAppArgs[4]!, e.getAppArgs[5]!)
    let sa? ← simplifyNormSqTerm? ctx a (fuel - 1)
    let sb? ← simplifyNormSqTerm? ctx b (fuel - 1)
    if sa?.isNone && sb?.isNone then return none
    let (a', pa) := sa?.getD (a, ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some a])
    let (b', pb) := sb?.getD (b, ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some b])
    let rhs ← mkPMul a' b'
    let pf ← mkAppOptM ``gft_congr_mul #[some n, some Γ, some a, some a', some b, some b', some pa, some pb]
    return mkR rhs pf
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let (a, b) := (e.getAppArgs[4]!, e.getAppArgs[5]!)
    let sa? ← simplifyNormSqTerm? ctx a (fuel - 1)
    let sb? ← simplifyNormSqTerm? ctx b (fuel - 1)
    if sa?.isNone && sb?.isNone then return none
    let (a', pa) := sa?.getD (a, ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some a])
    let (b', pb) := sb?.getD (b, ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some b])
    let rhs ← mkPAdd a' b'
    let pf ← mkAppOptM ``gft_congr_add #[some n, some Γ, some a, some a', some b, some b', some pa, some pb]
    return mkR rhs pf
  return none

/-! ### Positivity Solver (`provePos?`) -/

private def mkPosProd (n Γ a b pa pb : Expr) : MetaM Expr :=
  mkAppOptM ``gft_pos_prod #[some n, some Γ, some a, some b, some pa, some pb]

private partial def provePos? (ctx : GFTContext) (target : Expr)
    (visited : Array Expr := #[]) (fuel : Nat := 16) : TacticM (Option Expr) := do
  let t ← instantiateMVars target
  if fuel == 0 then return none
  if visited.any (· == t) then return none
  let vis := visited.push t
  let (n, Γ) := (ctx.n, ctx.Γ)

  -- 1. Direct `le one _` hints.
  for (b, pf) in ctx.leOne do
    if ← matchTermFast b t then return some pf

  -- 2. Primitive atoms and literals.
  if let some k := ptmNumVal? t then
    if k == 1 && t.isAppOfArity ``LeanProofs.IPRA.one 1 then
      return some (← mkAppOptM ``gft_pos_one #[some n, some Γ])
    if k == 2 && t.isAppOfArity ``LeanProofs.IPRA.two 1 then
      return some (← mkAppOptM ``gft_pos_two #[some n, some Γ])
    if k == 3 && t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.three 1 then
      return some (← mkAppOptM ``gft_pos_three #[some n, some Γ])
    if k ≥ 1 && t.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
      let hk ← mkAppOptM ``Nat.le_of_ble_eq_true
        #[some (mkNatLit 1), some (mkNatLit k), some (← mkEqRefl (mkConst ``Bool.true))]
      return some (← mkAppOptM ``gft_pos_num #[some n, some Γ, some (mkNatLit k), some hk])
  if t.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    return some (← mkAppOptM ``gft_pos_succ #[some n, some Γ, some t.getAppArgs[1]!])
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalL1.rawDen 2 then
    return some (← mkAppOptM ``gft_pos_rawDen #[some n, some Γ, some t.getAppArgs[1]!])
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalSupMetric.denominatorOf 2 then
    return some (← mkAppOptM ``gft_pos_denOf #[some n, some Γ, some t.getAppArgs[1]!])
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.remainingDen 5 then
    let a := t.getAppArgs
    return some (← mkAppOptM ``gft_pos_remDen #[some n, some Γ, some a[1]!, some a[2]!, some a[3]!, some a[4]!])
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit 2 then
    return some (← mkAppOptM ``gft_pos_unit #[some n, some Γ, some t.getAppArgs[1]!])
  if t.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let a := t.getAppArgs
    if a[1]!.isConstOf ``LeanProofs.IPRA.factF then
      return some (← mkAppOptM ``gft_pos_fact #[some n, some Γ, some a[2]!, some a[3]!])
    if a[1]!.isConstOf ``LeanProofs.IPRA.powF then
      if let some pa ← provePos? ctx a[3]! vis (fuel - 1) then
        return some (← mkAppOptM ``gft_pos_pw #[some n, some Γ, some a[3]!, some a[2]!, some pa])

  -- 3. `normNumerator q` from `normLower q R` + `le one R`.
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.normNumerator 2 then
    let q := t.getAppArgs[1]!
    for (q', R, hnl) in ctx.normLower do
      if ← matchTermFast q q' then
        if let some hR ← provePos? ctx R vis (fuel - 1) then
          return some (← mkAppOptM ``gft_pos_norm_of_lower #[some n, some Γ, some q', some R, some hR, some hnl])

  -- 3b. `normSq a`: simplify via `simplifyNormSqTerm?` and recurse on the simplified RHS.
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq 2 then
    if let some (rhs, hEq) ← simplifyNormSqTerm? ctx t then
      if !vis.any (· == rhs) then
        if let some hRhs ← provePos? ctx rhs vis (fuel - 1) then
          return some (← mkAppOptM ``gft_pos_of_eq #[some n, some Γ, some t, some rhs, some hEq, some hRhs])

  -- 4. Indirect hints.
  for (a, b, pf) in ctx.ltAny do
    if ← matchTermFast b t then
      return some (← mkAppOptM ``gft_pos_of_lt #[some n, some Γ, some a, some t, some pf])
  for (a, y, pf) in ctx.eqSucc do
    if ← matchTermFast a t then
      return some (← mkAppOptM ``gft_pos_of_eq_succ #[some n, some Γ, some t, some y, some pf])

  -- 5. Structural recursion on `*`, `+`, `pw`.
  if t.isAppOfArity ``HMul.hMul 6 then
    let (a, b) := (t.getAppArgs[4]!, t.getAppArgs[5]!)
    if let some pa ← provePos? ctx a vis (fuel - 1) then
      if let some pb ← provePos? ctx b vis (fuel - 1) then
        return some (← mkPosProd n Γ a b pa pb)
  if t.isAppOfArity ``HAdd.hAdd 6 then
    let (a, b) := (t.getAppArgs[4]!, t.getAppArgs[5]!)
    if let some pa ← provePos? ctx a vis (fuel - 1) then
      return some (← mkAppOptM ``gft_pos_add_l #[some n, some Γ, some a, some b, some pa])
    if let some pb ← provePos? ctx b vis (fuel - 1) then
      return some (← mkAppOptM ``gft_pos_add_r #[some n, some Γ, some a, some b, some pb])
  if t.isAppOfArity ``LeanProofs.IPRA.pw 3 then
    let (a, k) := (t.getAppArgs[1]!, t.getAppArgs[2]!)
    if let some pa ← provePos? ctx a vis (fuel - 1) then
      return some (← mkAppOptM ``gft_pos_pw #[some n, some Γ, some a, some k, some pa])

  -- 6. Transitive `le a t` and equalities.
  for (a, b, pf) in ctx.leAny do
    if ← matchTermFast b t then
      if let some pa ← provePos? ctx a vis (fuel - 1) then
        return some (← mkAppOptM ``gft_pos_trans #[some n, some Γ, some a, some t, some pa, some pf])
  for (a, b, pf) in ctx.eqHints do
    if ← matchTermFast a t then
      if !vis.any (· == b) then
        if let some pb ← provePos? ctx b vis (fuel - 1) then
          return some (← mkAppOptM ``gft_pos_of_eq #[some n, some Γ, some t, some b, some pf, some pb])
    else if ← matchTermFast b t then
      if !vis.any (· == a) then
        if let some pa ← provePos? ctx a vis (fuel - 1) then
          let sym ← mkAppOptM ``gft_eq_symm #[some n, some Γ, some a, some t, some pf]
          return some (← mkAppOptM ``gft_pos_of_eq #[some n, some Γ, some t, some a, some sym, some pa])

  -- 7. Fallback to `ipra_metric_pos` on a synthetic goal.
  let posTy ← mkPrfTy n Γ (← mkAppOptM ``LeanProofs.IPRA.le #[some n, some (mkApp (mkConst ``LeanProofs.IPRA.one) n), some t])
  let m ← mkFreshExprMVar posTy
  let origGoals ← getGoals
  let st ← saveState
  try
    setGoals [m.mvarId!]
    if ctx.userLs.isEmpty then
      evalTactic (← `(tactic| ipra_metric_pos))
    else
      let ls := ctx.userLs
      evalTactic (← `(tactic| ipra_metric_pos using [$ls,*]))
    if (← getGoals).isEmpty then
      let res ← instantiateMVars m
      setGoals origGoals
      return some res
    restoreState st
    return none
  catch _ =>
    restoreState st
    return none

/-! ### Scalar `wellFormed` & `canonical` Solver -/

private partial def proveWellFormed? (ctx : GFTContext) (c : Expr)
    (visited : Array Expr := #[]) (fuel : Nat := 10) : TacticM (Option Expr) := do
  let cur ← instantiateMVars c
  if fuel == 0 then return none
  if visited.any (· == cur) then return none
  let vis := visited.push cur
  let (n, Γ) := (ctx.n, ctx.Γ)
  for (x, pf) in ctx.wfHints do
    if ← matchTermFast x cur then return some pf
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalIntegerNormalization.normalize 3 then
    if let some hD ← provePos? ctx cur.getAppArgs[2]! then
      return some (← mkAppOptM ``normalize_well_formed #[some n, some Γ, some cur.getAppArgs[1]!, some cur.getAppArgs[2]!, some hD])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.recode 2 then
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalArithmetic.recode_guard #[some n, some Γ, some cur.getAppArgs[1]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.add 3 then
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalArithmetic.add_guard #[some n, some Γ, some cur.getAppArgs[1]!, some cur.getAppArgs[2]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.multiply 3 then
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalArithmetic.multiply_guard #[some n, some Γ, some cur.getAppArgs[1]!, some cur.getAppArgs[2]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.negative 2 then
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalArithmetic.negative_guard #[some n, some Γ, some cur.getAppArgs[1]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.maximum 3 then
    return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalArithmetic.maximum_guard #[some n, some Γ, some cur.getAppArgs[1]!, some cur.getAppArgs[2]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnormSq 2 then
    return some (← mkAppOptM ``qnormSq_canonical #[some n, some Γ, some cur.getAppArgs[1]!])
  for (u, v, pf) in ctx.eqHints do
    if ← matchTermFast u cur then
      if let some pv ← proveWellFormed? ctx v vis (fuel - 1) then
        return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalArithmetic.guard_congr #[some n, some Γ, some v, some cur, some (← mkAppOptM ``gft_eq_symm #[some n, some Γ, some u, some v, some pf]), some pv])
    if ← matchTermFast v cur then
      if let some pu ← proveWellFormed? ctx u vis (fuel - 1) then
        return some (← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalArithmetic.guard_congr #[some n, some Γ, some u, some cur, some pf, some pu])
  if let some cur' ← unfoldNonRecStep? cur then
    return ← proveWellFormed? ctx cur' vis (fuel - 1)
  return none

private partial def proveCanonical? (ctx : GFTContext) (q : Expr)
    (visited : Array Expr := #[]) (fuel : Nat := 12) : TacticM (Option Expr) := do
  let cur ← instantiateMVars q
  if fuel == 0 then return none
  if visited.any (· == cur) then return none
  let vis := visited.push cur
  let (n, Γ) := (ctx.n, ctx.Γ)

  for (q', pf) in ctx.canonHints do
    if ← matchTermFast q' cur then return some pf

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 then
    return some (← mkAppOptM ``qzero_canonical #[some n, some Γ])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.qone 1 then
    return some (← mkAppOptM ``qone_recip_canonical #[some n, some Γ])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qone 1 then
    return some (← mkAppOptM ``qone_synth_canonical #[some n, some Γ])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 then
    return some (← mkAppOptM ``qadd_canonical #[some n, some Γ, some cur.getAppArgs[1]!, some cur.getAppArgs[2]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul 3 then
    return some (← mkAppOptM ``qmul_canonical #[some n, some Γ, some cur.getAppArgs[1]!, some cur.getAppArgs[2]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 then
    return some (← mkAppOptM ``qnegative_canonical #[some n, some Γ, some cur.getAppArgs[1]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then
    return some (← mkAppOptM ``qsub_canonical #[some n, some Γ, some cur.getAppArgs[1]!, some cur.getAppArgs[2]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.reciprocal 2 then
    return some (← mkAppOptM ``reciprocal_canonical #[some n, some Γ, some cur.getAppArgs[1]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.power 3 then
    return some (← mkAppOptM ``power_canonical #[some n, some Γ, some cur.getAppArgs[1]!, some cur.getAppArgs[2]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.horner 4 then
    let a := cur.getAppArgs
    return some (← mkAppOptM ``horner_canonical #[some n, some Γ, some a[1]!, some a[2]!, some a[3]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.evaluate 3 then
    let a := cur.getAppArgs
    return some (← mkAppOptM ``evaluate_canonical #[some n, some Γ, some a[1]!, some a[2]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianReciprocalHorner.tail 5 then
    let a := cur.getAppArgs
    return some (← mkAppOptM ``tail_canonical #[some n, some Γ, some a[1]!, some a[2]!, some a[3]!, some a[4]!])
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.ofGaussian 3 then
    let a := cur.getAppArgs
    if let some hD ← provePos? ctx a[2]! then
      return some (← mkAppOptM ``ofGaussian_canonical #[some n, some Γ, some a[1]!, some a[2]!, some hD])
  if cur.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
    let (c, d) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    if let some hc ← proveWellFormed? ctx c then
      if let some hd ← proveWellFormed? ctx d then
        return some (← mkAppOptM ``canonical_pair #[some n, some Γ, some c, some d, some hc, some hd])

  -- Bounded wrapper peeling preserving definitional equality.
  if let some cur' ← peelToGaussRat? cur ctx.userSet then
    if let some pf ← proveCanonical? ctx cur' vis (fuel - 1) then
      return some pf

  -- Equality transport via `canonical_congr`.
  for (u, v, eqPf) in ctx.eqHints do
    if ← matchTermFast u cur then
      if !vis.any (· == v) then
        if let some pv ← proveCanonical? ctx v vis (fuel - 1) then
          return some (← mkAppOptM ``canonical_congr #[some n, some Γ, some cur, some v, some eqPf, some pv])
    if ← matchTermFast v cur then
      if !vis.any (· == u) then
        if let some pu ← proveCanonical? ctx u vis (fuel - 1) then
          let sym ← mkAppOptM ``gft_eq_symm #[some n, some Γ, some u, some cur, some eqPf]
          return some (← mkAppOptM ``canonical_congr #[some n, some Γ, some cur, some u, some sym, some pu])

  return none

/-! ### Bottom-Up Representation Synthesizer (`synthesizeRep?`) -/

private structure SynthRep where
  q : Expr
  a : Expr
  E : Expr
  pos : Expr
  rep : Expr
  isRaw : Bool := false

private def mkScale (n C a : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.scale #[some n, some C, some a]

private def mkCode (n x y : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.code #[some n, some x, some y]

private def mkGAdd (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.add #[some n, some a, some b]

private def mkGSub (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRootAlgebra.sub #[some n, some a, some b]

private def mkGMul (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.mul #[some n, some a, some b]

private def mkGNeg (n a : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.neg #[some n, some a]

private def mkGConj (n a : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.conjugate #[some n, some a]

private def mkNormSq (n a : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq #[some n, some a]

private def mkEqual (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRootAlgebra.equal #[some n, some a, some b]

private def mkRepresents (n q a E : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.represents #[some n, some q, some a, some E]

private def mkRawRep (n Γ q : Expr) : MetaM SynthRep := do
  let a ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalL1.rawGaussian #[some n, some q]
  let E ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalL1.rawDen #[some n, some q]
  let pos ← mkAppOptM ``gft_pos_rawDen #[some n, some Γ, some q]
  let rep ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalL1.raw_represents #[some n, some Γ, some q]
  return { q, a, E, pos, rep, isRaw := true }

private def synthesizeStruct? (ctx : GFTContext) (origQ cur : Expr)
    (synthFn : Expr → Nat → Array Expr → TacticM SynthRep)
    (fuel : Nat) (vis : Array Expr) : TacticM (Option SynthRep) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  let p1 := mkApp (mkConst ``LeanProofs.IPRA.one) n
  let zeroC := mkApp (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.zeroCode) n
  let oneC := mkApp (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.oneCode) n

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 then
    let pos ← mkAppOptM ``gft_pos_one #[some n, some Γ]
    let rep ← mkAppOptM ``qzero_represents_one #[some n, some Γ]
    return some { q := origQ, a := zeroC, E := p1, pos, rep, isRaw := false }

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.qone 1 then
    let pos ← mkAppOptM ``gft_pos_one #[some n, some Γ]
    let rep ← mkAppOptM ``qone_recip_represents #[some n, some Γ]
    return some { q := origQ, a := oneC, E := p1, pos, rep, isRaw := false }

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qone 1 then
    let pos ← mkAppOptM ``gft_pos_one #[some n, some Γ]
    let rep ← mkAppOptM ``qone_synth_represents #[some n, some Γ]
    return some { q := origQ, a := oneC, E := p1, pos, rep, isRaw := false }

  -- Zero-import `natScale` pattern: `ofGaussian (scale t (rawGaussian r)) (rawDen r)`
  if let some (t, r) := isNatScaleOfGaussian? cur then
    let sr ← synthFn r (fuel - 1) vis
    if !sr.isRaw then
      let rep ← mkAppOptM ``natScale_represents_of_rep
        #[some n, some Γ, some r, some sr.a, some sr.E, some t, some sr.pos, some sr.rep]
      return some { q := origQ, a := ← mkScale n t sr.a, E := sr.E, pos := sr.pos, rep, isRaw := false }

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.ofGaussian 3 then
    let (a, D) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    if let some hD ← provePos? ctx D then
      let rep ← mkAppOptM ``ofGaussian_represents #[some n, some Γ, some a, some D, some hD]
      return some { q := origQ, a, E := D, pos := hD, rep, isRaw := false }

  -- Zero-import conjugation pattern: `qadd qzero (pairT (fstT r) (negative (sndT r)))` (with optional 1-step peel of rhs)
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 then
    let (lhs, rhs) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 then
      let rhsP ← match isConjPair? rhs with
        | some r => pure (some r)
        | none =>
          if let some r1 ← unfoldNonRecStep? rhs then pure (isConjPair? r1)
          else pure none
      if let some r := rhsP then
        let sr ← synthFn r (fuel - 1) vis
        let rep ← mkAppOptM ``qadd_zero_pair_conj_represents
          #[some n, some Γ, some r, some sr.a, some sr.E, some sr.pos, some sr.rep]
        return some { q := origQ, a := ← mkGConj n sr.a, E := sr.E, pos := sr.pos, rep, isRaw := false }

  if let some r := isConjPair? cur then
    let sr ← synthFn r (fuel - 1) vis
    let rep ← mkAppOptM ``pair_conj_represents
      #[some n, some Γ, some r, some sr.a, some sr.E, some sr.rep]
    return some { q := origQ, a := ← mkGConj n sr.a, E := sr.E, pos := sr.pos, rep, isRaw := false }

  if let some c ← isEmbedPair? cur then
    for (ch, a, A, scPf) in ctx.scalarRepHints do
      if ← matchTermFast ch c then
        if let some hA ← provePos? ctx A then
          let rep ← mkAppOptM ``embed_pair_represents_of_scalar
            #[some n, some Γ, some c, some a, some A, some scPf]
          let z0 ← mkAppOptM ``LeanProofs.IPRA.ZT.ofNat #[some n, some (mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) n)]
          return some { q := origQ, a := ← mkCode n a z0, E := A, pos := hA, rep, isRaw := false }
    let z0 ← mkAppOptM ``LeanProofs.IPRA.ZT.ofNat #[some n, some (mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) n)]
    let numC ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalSupMetric.numeratorOf #[some n, some c]
    let denC ← mkAppOptM ``LeanProofs.IPRA.Analysis.RationalSupMetric.denominatorOf #[some n, some c]
    let pos ← mkAppOptM ``gft_pos_denOf #[some n, some Γ, some c]
    let rep ← mkAppOptM ``embed_pair_represents #[some n, some Γ, some c]
    return some { q := origQ, a := ← mkCode n numC z0, E := denC, pos, rep, isRaw := false }

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 then
    let r := cur.getAppArgs[1]!
    let sr ← synthFn r (fuel - 1) vis
    let rep ← mkAppOptM ``qnegative_represents
      #[some n, some Γ, some r, some sr.a, some sr.E, some sr.rep]
    return some { q := origQ, a := ← mkGNeg n sr.a, E := sr.E, pos := sr.pos, rep, isRaw := false }

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 then
    let (r1, r2) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    let s1 ← synthFn r1 (fuel - 1) vis
    let s2 ← synthFn r2 (fuel - 1) vis
    if ← isDefEqFast s1.E s2.E then
      let rep ← mkAppOptM ``qadd_represents
        #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s1.E, some s1.pos, some s1.rep, some s2.rep]
      return some { q := origQ, a := ← mkGAdd n s1.a s2.a, E := s1.E, pos := s1.pos, rep, isRaw := false }
    if ← isDefEqFast s1.E p1 then
      let rep ← mkAppOptM ``qadd_represents_one_left
        #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s2.E, some s2.pos, some s1.rep, some s2.rep]
      return some { q := origQ, a := ← mkGAdd n (← mkScale n s2.E s1.a) s2.a, E := s2.E, pos := s2.pos, rep, isRaw := false }
    if ← isDefEqFast s2.E p1 then
      let rep ← mkAppOptM ``qadd_represents_one_right
        #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s1.E, some s1.pos, some s1.rep, some s2.rep]
      return some { q := origQ, a := ← mkGAdd n s1.a (← mkScale n s1.E s2.a), E := s1.E, pos := s1.pos, rep, isRaw := false }
    let rep ← mkAppOptM ``qadd_represents_cross
      #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s1.E, some s2.E, some s1.pos, some s2.pos, some s1.rep, some s2.rep]
    let pos ← mkPosProd n Γ s1.E s2.E s1.pos s2.pos
    return some { q := origQ, a := ← mkGAdd n (← mkScale n s2.E s1.a) (← mkScale n s1.E s2.a), E := ← mkPMul s1.E s2.E, pos, rep, isRaw := false }

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then
    let (r1, r2) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    let s1 ← synthFn r1 (fuel - 1) vis
    let s2 ← synthFn r2 (fuel - 1) vis
    if ← isDefEqFast s1.E s2.E then
      let rep ← mkAppOptM ``qsub_represents
        #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s1.E, some s1.pos, some s1.rep, some s2.rep]
      return some { q := origQ, a := ← mkGSub n s1.a s2.a, E := s1.E, pos := s1.pos, rep, isRaw := false }
    if ← isDefEqFast s1.E p1 then
      let rep ← mkAppOptM ``qsub_represents_one_left
        #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s2.E, some s2.pos, some s1.rep, some s2.rep]
      return some { q := origQ, a := ← mkGSub n (← mkScale n s2.E s1.a) s2.a, E := s2.E, pos := s2.pos, rep, isRaw := false }
    if ← isDefEqFast s2.E p1 then
      let rep ← mkAppOptM ``qsub_represents_one_right
        #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s1.E, some s1.pos, some s1.rep, some s2.rep]
      return some { q := origQ, a := ← mkGSub n s1.a (← mkScale n s1.E s2.a), E := s1.E, pos := s1.pos, rep, isRaw := false }
    let rep ← mkAppOptM ``qsub_represents_cross
      #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s1.E, some s2.E, some s1.pos, some s2.pos, some s1.rep, some s2.rep]
    let pos ← mkPosProd n Γ s1.E s2.E s1.pos s2.pos
    return some { q := origQ, a := ← mkGSub n (← mkScale n s2.E s1.a) (← mkScale n s1.E s2.a), E := ← mkPMul s1.E s2.E, pos, rep, isRaw := false }

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul 3 then
    let (r1, r2) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    let s1 ← synthFn r1 (fuel - 1) vis
    let s2 ← synthFn r2 (fuel - 1) vis
    if ← isDefEqFast s1.E p1 then
      let rep ← mkAppOptM ``qmul_represents_one_left
        #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s2.E, some s2.pos, some s1.rep, some s2.rep]
      return some { q := origQ, a := ← mkGMul n s1.a s2.a, E := s2.E, pos := s2.pos, rep, isRaw := false }
    if ← isDefEqFast s2.E p1 then
      let rep ← mkAppOptM ``qmul_represents_one_right
        #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s1.E, some s1.pos, some s1.rep, some s2.rep]
      return some { q := origQ, a := ← mkGMul n s1.a s2.a, E := s1.E, pos := s1.pos, rep, isRaw := false }
    let rep ← mkAppOptM ``qmul_represents
      #[some n, some Γ, some r1, some r2, some s1.a, some s2.a, some s1.E, some s2.E, some s1.pos, some s2.pos, some s1.rep, some s2.rep]
    let pos ← mkPosProd n Γ s1.E s2.E s1.pos s2.pos
    return some { q := origQ, a := ← mkGMul n s1.a s2.a, E := ← mkPMul s1.E s2.E, pos, rep, isRaw := false }

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.power 3 then
    let (r, k) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    if let some m := ptmNumVal? k then
      if m == 0 && (k.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 || k.isAppOfArity ``LeanProofs.IPRA.PTm.num 2) then
        if k.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
          let pos ← mkAppOptM ``gft_pos_one #[some n, some Γ]
          let rep ← mkAppOptM ``power_zero_represents #[some n, some Γ, some r]
          return some { q := origQ, a := oneC, E := p1, pos, rep, isRaw := false }
      if m ≤ 8 && (k.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 ||
                    k.isAppOfArity ``LeanProofs.IPRA.one 1 ||
                    k.isAppOfArity ``LeanProofs.IPRA.two 1 ||
                    k.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.three 1 ||
                    k.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2) then
        let sr ← synthFn r (fuel - 1) vis
        let isUnitDen ← isDefEqFast sr.E p1
        let rec unrollPow (kk : Expr) : Nat → MetaM (Option SynthRep)
          | 0 => do
            let pos ← mkAppOptM ``gft_pos_one #[some n, some Γ]
            let rep ← mkAppOptM ``power_zero_represents #[some n, some Γ, some r]
            return some { q := origQ, a := oneC, E := p1, pos, rep, isRaw := false }
          | step' + 1 => do
            if step' == 0 && (kk.isAppOfArity ``LeanProofs.IPRA.one 1) then
              let rep ← mkAppOptM ``power_one_represents
                #[some n, some Γ, some r, some sr.a, some sr.E, some sr.pos, some sr.rep]
              return some { q := origQ, a := sr.a, E := sr.E, pos := sr.pos, rep, isRaw := false }
            else
              let some predK :=
                if kk.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then some kk.getAppArgs[1]!
                else if kk.isAppOfArity ``LeanProofs.IPRA.two 1 then some p1
                else if kk.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.three 1 then
                  some (mkApp (mkConst ``LeanProofs.IPRA.two) n)
                else if kk.isAppOfArity ``LeanProofs.IPRA.one 1 then
                  some (mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) n)
                else none | return none
              let some prev ← unrollPow predK step' | return none
              if isUnitDen then
                let rep ← mkAppOptM ``power_succ_represents_one
                  #[some n, some Γ, some r, some predK, some prev.a, some sr.a, some prev.rep, some sr.rep]
                return some { q := origQ, a := ← mkGMul n prev.a sr.a, E := p1, pos := sr.pos, rep, isRaw := false }
              else
                let rep ← mkAppOptM ``power_succ_represents
                  #[some n, some Γ, some r, some predK, some prev.a, some sr.a, some prev.E, some sr.E,
                    some prev.pos, some sr.pos, some prev.rep, some sr.rep]
                let pos ← mkPosProd n Γ prev.E sr.E prev.pos sr.pos
                return some { q := origQ, a := ← mkGMul n prev.a sr.a, E := ← mkPMul prev.E sr.E, pos, rep, isRaw := false }
        if let some res ← unrollPow k m then
          return some res
    let sr ← synthFn r (fuel - 1) vis
    let pa ← mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.power #[some n, some sr.a, some k]
    let pwE ← mkAppOptM ``LeanProofs.IPRA.pw #[some n, some sr.E, some k]
    let pos ← mkAppOptM ``gft_pos_pw #[some n, some Γ, some sr.E, some k, some sr.pos]
    let rep ← mkAppOptM ``power_represents #[some n, some Γ, some r, some sr.a, some sr.E, some k, some sr.pos, some sr.rep]
    return some { q := origQ, a := pa, E := pwE, pos, rep, isRaw := false }

  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.reciprocal 2 then
    let r := cur.getAppArgs[1]!
    let sr ← synthFn r (fuel - 1) vis
    let normNumR ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.normNumerator #[some n, some r]
    let normSqA ← mkNormSq n sr.a
    if !sr.isRaw then
      let hNs? ← do
        if let some hn ← provePos? ctx normSqA then
          pure (some hn)
        else if let some hnn ← provePos? ctx normNumR then
          pure (some (← mkAppOptM ``normSq_pos_of_rep
            #[some n, some Γ, some r, some sr.a, some sr.E, some sr.pos, some sr.rep, some hnn]))
        else
          pure none
      if let some hNs := hNs? then
        let num ← mkScale n sr.E (← mkGConj n sr.a)
        let rep ← mkAppOptM ``reciprocal_represents_of_rep
          #[some n, some Γ, some r, some sr.a, some sr.E, some sr.pos, some sr.rep, some hNs]
        return some { q := origQ, a := num, E := normSqA, pos := hNs, rep, isRaw := false }
    if let some hnn ← provePos? ctx normNumR then
      let num ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.inverseNumerator #[some n, some r]
      let rep ← mkAppOptM ``reciprocal_represents #[some n, some Γ, some r, some hnn]
      return some { q := origQ, a := num, E := normNumR, pos := hnn, rep, isRaw := false }

  return none

private partial def synthesizeRep? (ctx : GFTContext) (q : Expr) (fuel : Nat := 16)
    (visited : Array Expr := #[]) : TacticM SynthRep := do
  let cur ← instantiateMVars q
  let (n, Γ) := (ctx.n, ctx.Γ)
  if fuel == 0 || visited.any (· == cur) then
    return ← mkRawRep n Γ cur
  let vis := visited.push cur

  -- 1. Direct `represents` hypothesis match.
  for (q', a, E, pf) in ctx.repHints do
    if ← matchTermFast q' cur then
      if let some hE ← provePos? ctx E then
        return { q := cur, a, E, pos := hE, rep := pf, isRaw := false }

  -- 2. Structural synthesis on `cur` or peeled `cur`.
  let synthChild : Expr → Nat → Array Expr → TacticM SynthRep :=
    fun child f v => synthesizeRep? ctx child f v
  if let some sr ← synthesizeStruct? ctx cur cur synthChild fuel vis then
    return sr
  if let some peeled ← peelToGaussRat? cur ctx.userSet then
    if let some sr ← synthesizeStruct? ctx cur peeled synthChild fuel vis then
      return sr

  -- 3. Role A equality transport (`e₁ ≐ e₂`, guarded by `!isRaw`).
  for (u, v, eqPf) in ctx.eqHints do
    if ← matchTermFast u cur then
      if !vis.any (· == v) then
        let sv ← synthesizeRep? ctx v (fuel - 1) vis
        if !sv.isRaw then
          let sym ← mkAppOptM ``gft_eq_symm #[some n, some Γ, some u, some v, some eqPf]
          let eqR ← mkAppOptM ``gft_equal_refl #[some n, some Γ, some sv.a]
          let eqE ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some sv.E]
          let rep ← mkAppOptM ``represents_congr
            #[some n, some Γ, some v, some cur, some sv.a, some sv.a, some sv.E, some sv.E,
              some sym, some eqR, some eqE, some sv.rep]
          return { q := cur, a := sv.a, E := sv.E, pos := sv.pos, rep, isRaw := false }
    if ← matchTermFast v cur then
      if !vis.any (· == u) then
        let su ← synthesizeRep? ctx u (fuel - 1) vis
        if !su.isRaw then
          let eqR ← mkAppOptM ``gft_equal_refl #[some n, some Γ, some su.a]
          let eqE ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some su.E]
          let rep ← mkAppOptM ``represents_congr
            #[some n, some Γ, some u, some cur, some su.a, some su.a, some su.E, some su.E,
              some eqPf, some eqR, some eqE, some su.rep]
          return { q := cur, a := su.a, E := su.E, pos := su.pos, rep, isRaw := false }

  -- 4. Raw fallback (`raw_represents q`).
  mkRawRep n Γ cur

/-! ### Gaussian-Integer Value Equality Engine (`solveGaussValEq`) -/

private partial def collectGaussIntWrappers (exprs : Array Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let hintsReducible (h : ReducibilityHints) : Bool :=
    match h with | .opaque => false | _ => true
  let reachesGaussInt (c : Name) (e : Expr) : MetaM (Option Expr) := do
    if gaussIntStopSet.contains c then return none
    if let some (.defnInfo d) := env.find? c then
      if d.all.length == 1 && hintsReducible d.hints then
        if let some u ← Meta.unfoldDefinition? e then
          let u' := peelLetE u
          if let some h := u'.getAppFn.constName? then
            if gaussIntTargetHeads.contains h then return some u'
            if !gaussIntStopSet.contains h then
              if let some (.defnInfo d2) := env.find? h then
                if d2.all.length == 1 && hintsReducible d2.hints then
                  if let some u2 ← Meta.unfoldDefinition? u' then
                    let u2' := peelLetE u2
                    if let some h2 := u2'.getAppFn.constName? then
                      if gaussIntTargetHeads.contains h2 then return some u'
    return none
  let rec visitGI (e : Expr) (fuel : Nat) : StateT (NameSet × Array Name) MetaM Unit := do
    if fuel == 0 then return
    match e with
    | .app f a =>
      if let some c := e.getAppFn.constName? then
        let (vis, _) ← get
        if !vis.contains c then
          if let some u' ← liftM (reachesGaussInt c e) then
            modify fun (v, w) => (v.insert c, w.push c)
            visitGI u' (fuel - 1)
      visitGI f (fuel - 1)
      visitGI a (fuel - 1)
    | .const c _ =>
      let (vis, _) ← get
      if !vis.contains c then
        if let some u' ← liftM (reachesGaussInt c e) then
          modify fun (v, w) => (v.insert c, w.push c)
          visitGI u' (fuel - 1)
    | .letE _ _ v b _ => visitGI v (fuel - 1); visitGI b (fuel - 1)
    | .proj _ _ s => visitGI s (fuel - 1)
    | _ => pure ()
  let rec scanOuter (e : Expr) (fuel : Nat) : StateT (NameSet × Array Name) MetaM Unit := do
    if fuel == 0 then return
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.re 2 ||
       e.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.im 2 ||
       e.isAppOfArity ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq 2 then
      visitGI e.getAppArgs[1]! (fuel - 1)
      return
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.normNumerator 2 ||
       e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.inverseNumerator 2 then
      if let some c := e.getAppFn.constName? then
        modify fun (v, w) => if v.contains c then (v, w) else (v.insert c, w.push c)
      visitGI e.getAppArgs[1]! (fuel - 1)
      return
    if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRootAlgebra.equal 3 then
      visitGI e.getAppArgs[1]! (fuel - 1)
      visitGI e.getAppArgs[2]! (fuel - 1)
      return
    match e with
    | .app f a => scanOuter f (fuel - 1); scanOuter a (fuel - 1)
    | .letE _ _ v b _ => scanOuter v (fuel - 1); scanOuter b (fuel - 1)
    | .proj _ _ s => scanOuter s (fuel - 1)
    | _ => pure ()
  let (_, (_, wrappers)) ← (exprs.forM fun e => scanOuter e 16).run ({}, #[])
  return wrappers

private def isGaussIntExpr? (e : Expr) : MetaM Bool := do
  if let some c := e.getAppFn.constName? then
    if gaussIntTargetHeads.contains c then return true
    if !gaussIntStopSet.contains c then
      let env ← getEnv
      if let some (.defnInfo d) := env.find? c then
        let ok := match d.hints with | .opaque => false | _ => true
        if d.all.length == 1 && ok then
          if let some u ← Meta.unfoldDefinition? e then
            if let some h := (peelLetE u).getAppFn.constName? then
              return gaussIntTargetHeads.contains h
  return false

private def isGaussRatForHarvest? (ctx : GFTContext) (e : Expr) : TacticM Bool := do
  if ← isRecognizedGaussRat? e then return true
  if (← peelToGaussRat? e ctx.userSet).isSome then return true
  for (q', _, _, _) in ctx.repHints do
    if ← matchTermFast q' e then return true
  for (q', _) in ctx.canonHints do
    if ← matchTermFast q' e then return true
  return false

private def collectGrothEqs (ctx : GFTContext) (targetExprs : Array Expr)
    (includeRoleB : Bool := true) : TacticM (Array Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  let mut eqs : Array Expr := #[]

  -- 1. From `equal a b`: `equal_re`, `equal_im`
  for (a, b, pf) in ctx.equalHints do
    eqs := eqs.push (← mkAppOptM ``equal_re #[some n, some Γ, some a, some b, some pf])
    eqs := eqs.push (← mkAppOptM ``equal_im #[some n, some Γ, some a, some b, some pf])

  -- 2. From `ZT.eq u v`: `ZT.toZ_eq`
  for (u, v, pf) in ctx.ztEqHints do
    eqs := eqs.push (← mkAppOptM ``LeanProofs.IPRA.ZT.toZ_eq #[some n, some Γ, some u, some v, some pf])

  -- 3. From `s ≐ t`: `natEq`, optional `values_of_code`, and Role B `represents_cross_of_eq`
  let hasReIm : Bool :=
    targetExprs.any fun ex =>
      exprContainsConst ex ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.re ||
      exprContainsConst ex ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.im ||
      exprContainsConst ex ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq
  for (s, t, pf) in ctx.eqHints do
    eqs := eqs.push (← mkAppOptM ``LeanProofs.IPRA.natEq #[some n, some Γ, some s, some t, some pf])
    if (← isGaussIntExpr? s) || (← isGaussIntExpr? t) || hasReIm then
      let vc ← mkAppOptM ``values_of_code #[some n, some Γ, some s, some t, some pf]
      eqs := eqs.push (← mkAppM ``And.left #[vc])
      eqs := eqs.push (← mkAppM ``And.right #[vc])
    if includeRoleB then
      let isGR ← (isGaussRatForHarvest? ctx s) <||> (isGaussRatForHarvest? ctx t)
      if isGR then
        let ss ← synthesizeRep? ctx s
        let st ← synthesizeRep? ctx t
        let sameDen ← isDefEqFast ss.E st.E
        let sameNum ← if sameDen then isDefEqFast ss.a st.a else pure false
        if !sameNum then
          let eqVal ←
            if sameDen then
              mkAppOptM ``represents_same_of_eq
                #[some n, some Γ, some s, some t, some ss.a, some st.a, some ss.E,
                  some ss.rep, some st.rep, some pf]
            else
              mkAppOptM ``represents_cross_of_eq
                #[some n, some Γ, some s, some t, some ss.a, some st.a, some ss.E, some st.E,
                  some ss.rep, some st.rep, some pf]
          let eqValTy ← inferType eqVal
          if let some (_, _, eqValPhi) ← parsePrfExpr? eqValTy then
            if let some (va, vb) := matchEqual? eqValPhi then
              eqs := eqs.push (← mkAppOptM ``equal_re #[some n, some Γ, some va, some vb, some eqVal])
              eqs := eqs.push (← mkAppOptM ``equal_im #[some n, some Γ, some va, some vb, some eqVal])

  -- 4. From `represents q' a' E'` hints: relate `rawGaussian q'` and `a'` across denominators.
  if includeRoleB && !ctx.repHints.isEmpty then
    for (q', a', E', pf') in ctx.repHints do
      let rawG ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalL1.rawGaussian #[some n, some q']
      let rawD ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalL1.rawDen #[some n, some q']
      let sameDen ← isDefEqFast E' rawD
      let sameNum ← if sameDen then isDefEqFast a' rawG else pure false
      if !sameNum then
        let rawRep ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalL1.raw_represents #[some n, some Γ, some q']
        let reflQ ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some q']
        let eqVal ← mkAppOptM ``represents_cross_of_eq
          #[some n, some Γ, some q', some q', some rawG, some a', some rawD, some E',
            some rawRep, some pf', some reflQ]
        let eqValTy ← inferType eqVal
        if let some (_, _, eqValPhi) ← parsePrfExpr? eqValTy then
          if let some (va, vb) := matchEqual? eqValPhi then
            eqs := eqs.push (← mkAppOptM ``equal_re #[some n, some Γ, some va, some vb, some eqVal])
            eqs := eqs.push (← mkAppOptM ``equal_im #[some n, some Γ, some va, some vb, some eqVal])

  return eqs

private def gftEqIdentsOf (eqNames : Array Name) : TacticM (Array Ident) := do
  if (← getGoals).isEmpty then return #[]
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let mut idents : Array Ident := #[]
    for nm in eqNames do
      if (lctx.findFromUserName? nm).isSome then
        idents := idents.push (mkIdent nm)
    return idents

private def closeScalarGrothGoal (ctx : GFTContext) (extraEqs : Array Expr) : TacticM Unit := do
  let g :: _ ← getGoals | return
  let tgt ← g.withContext do instantiateMVars (← g.getType)
  let mut allExprs := #[tgt]
  let mut eqNames : Array Name := #[]
  let mut curG := g
  let mut idx : Nat := 0
  for eqPf in extraEqs do
    let ty ← curG.withContext do instantiateMVars (← inferType eqPf)
    allExprs := allExprs.push ty
    let lctx ← curG.withContext getLCtx
    let mut nm := Name.mkSimple s!"_gft_eq_{idx}"
    idx := idx + 1
    while (lctx.findFromUserName? nm).isSome do
      nm := Name.mkSimple s!"_gft_eq_{idx}"
      idx := idx + 1
    let g1 ← curG.assert nm ty eqPf
    let (_, g2) ← g1.intro1P
    curG := g2
    eqNames := eqNames.push nm
  setGoals [curG]
  let wrappers ← curG.withContext (collectGaussIntWrappers allExprs)
  let needNormSq := allExprs.any fun ex =>
    exprContainsConst ex ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq ||
    exprContainsConst ex ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.normNumerator
  let wrapIds : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    wrappers.mapM fun nm => `(Lean.Parser.Tactic.simpLemma| $(mkIdent nm):ident)
  let baseSimps : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[
    ← `(Lean.Parser.Tactic.simpLemma| ipra_defs),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.re_add),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.im_add),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.re_mul),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.im_mul),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.re_neg),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.im_neg),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.re_scale),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.im_scale),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.re_sub),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.im_sub),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.re_zero),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.im_zero),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.re_one),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRootAlgebra.im_one),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.re_conjugate),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.im_conjugate),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.eval_re_code),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.eval_im_code),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianFieldTactics.gft_toZ_mk),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.ZT.toZ_add),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.ZT.toZ_mul),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.ZT.toZ_neg),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.ZT.toZ_sub),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.ZT.toZ_sq),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.ZT.toZ_ofNat),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.ZT.toZ_natLit),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Q.mk_add),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Q.mk_mul),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Q.mk_succ),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Q.mk_zero),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Q.mk_one),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Q.mk_num),
    ← `(Lean.Parser.Tactic.simpLemma| map_add),
    ← `(Lean.Parser.Tactic.simpLemma| map_mul),
    ← `(Lean.Parser.Tactic.simpLemma| map_one),
    ← `(Lean.Parser.Tactic.simpLemma| map_zero),
    ← `(Lean.Parser.Tactic.simpLemma| map_natCast),
    ← `(Lean.Parser.Tactic.simpLemma| map_ofNat),
    ← `(Lean.Parser.Tactic.simpLemma| Nat.cast_ofNat),
    ← `(Lean.Parser.Tactic.simpLemma| Nat.cast_zero),
    ← `(Lean.Parser.Tactic.simpLemma| Nat.cast_one)
  ]
  let normSqLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    if needNormSq then
      pure #[← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.normSq_eval)]
    else pure #[]
  let allSimps := baseSimps ++ normSqLs ++ wrapIds ++ ctx.userLs
  let eqIds ← gftEqIdentsOf eqNames
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
    if eqIds.isEmpty then
      try evalTactic (← `(tactic| simp (config := { zetaDelta := true }) only [$allSimps,*])) catch _ => pure ()
    else
      try evalTactic (← `(tactic| simp (config := { zetaDelta := true }) only [$allSimps,*] at $eqIds* ⊢)) catch _ => pure ()
  if (← getGoals).isEmpty then return
  let stRfl ← saveState
  try
    evalTactic (← `(tactic| with_reducible rfl))
    if (← getGoals).isEmpty then return
  catch _ => pure ()
  restoreState stRfl
  let stRing ← saveState
  try
    evalTactic (← `(tactic| ring1))
    if (← getGoals).isEmpty then return
  catch _ => pure ()
  restoreState stRing
  let stAlg ← saveState
  try
    if ctx.userLs.isEmpty then
      evalTactic (← `(tactic| ipra_alg with [*]))
    else
      let ls := ctx.userLs
      evalTactic (← `(tactic| ipra_alg with [*] using [$ls,*]))
    if (← getGoals).isEmpty then return
  catch _ => pure ()
  restoreState stAlg
  -- Fallback: unfold `toZ_def`, `re`, `im` in case explicit `fstT`/`sndT`/`rawGaussian` equalities connect atoms.
  let fbSimps : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.toZ_def),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.re),
    ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.im)
  ] ++ allSimps
  let eqIds2 ← gftEqIdentsOf eqNames
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
    if eqIds2.isEmpty then
      try evalTactic (← `(tactic| simp (config := { zetaDelta := true }) only [$fbSimps,*])) catch _ => pure ()
    else
      try evalTactic (← `(tactic| simp (config := { zetaDelta := true }) only [$fbSimps,*] at $eqIds2* ⊢)) catch _ => pure ()
  if (← getGoals).isEmpty then return
  if ctx.userLs.isEmpty then
    evalTactic (← `(tactic| ipra_alg with [*]))
  else
    let ls := ctx.userLs
    evalTactic (← `(tactic| ipra_alg with [*] using [$ls,*]))

private partial def solveEqualGoal (ctx : GFTContext) (goal : MVarId)
    (extraEqs : Array Expr) : TacticM Unit := do
  let (n, Γ, φ) ← parsePrfGoal goal
  let peeled ← goal.withContext (peelFormula φ ctx.userSet)
  let w ← goal.withContext do withTransparency .reducible (whnfCore peeled)
  if w.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let args := w.getAppArgs
    let (g1, g2) ← goal.withContext do
      let g1 ← mkFreshExprMVar (← mkPrfTy n Γ args[2]!)
      let g2 ← mkFreshExprMVar (← mkPrfTy n Γ args[3]!)
      goal.assign (← mkAppOptM ``gft_and_i #[some n, some Γ, some args[2]!, some args[3]!, some g1, some g2])
      pure (g1, g2)
    solveEqualGoal ctx g1.mvarId! extraEqs
    solveEqualGoal ctx g2.mvarId! extraEqs
    return
  let some (a, b) := matchEqual? peeled
    | goal.withContext do throwError "ipra_gauss_val_eq: expected `GaussianRootAlgebra.equal` goal, got `{φ}`"
  if ← goal.withContext (matchTermFast a b) then
    goal.withContext do goal.assign (← mkAppOptM ``gft_equal_refl #[some n, some Γ, some a])
    return
  for (a', b', pf) in ctx.equalHints do
    if (← goal.withContext (matchTermFast a' a)) && (← goal.withContext (matchTermFast b' b)) then
      goal.assign pf
      return
  let (mRe, mIm) ← goal.withContext do
    let ra ← mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.re #[some n, some a]
    let rb ← mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.re #[some n, some b]
    let grothReTy ← mkEq (← mkAppOptM ``LeanProofs.IPRA.ZT.toZ #[some n, some Γ, some ra])
      (← mkAppOptM ``LeanProofs.IPRA.ZT.toZ #[some n, some Γ, some rb])
    let ia ← mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.im #[some n, some a]
    let ib ← mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.im #[some n, some b]
    let grothImTy ← mkEq (← mkAppOptM ``LeanProofs.IPRA.ZT.toZ #[some n, some Γ, some ia])
      (← mkAppOptM ``LeanProofs.IPRA.ZT.toZ #[some n, some Γ, some ib])
    let mRe ← mkFreshExprMVar grothReTy
    let mIm ← mkFreshExprMVar grothImTy
    goal.assign (← mkAppOptM ``equal_of_values #[some n, some Γ, some a, some b, some mRe, some mIm])
    pure (mRe, mIm)
  let origGoals ← getGoals
  setGoals [mRe.mvarId!]
  closeScalarGrothGoal ctx extraEqs
  setGoals [mIm.mvarId!]
  closeScalarGrothGoal ctx extraEqs
  setGoals origGoals

private def solveGaussValEq (ctx : GFTContext) (goal : MVarId) (a b : Expr)
    (extraEqs : Array Expr) : TacticM Unit := do
  let (n, Γ, _) ← parsePrfGoal goal
  if ← goal.withContext (matchTermFast a b) then
    goal.withContext do goal.assign (← mkAppOptM ``gft_equal_refl #[some n, some Γ, some a])
    return
  let (mRe, mIm) ← goal.withContext do
    let ra ← mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.re #[some n, some a]
    let rb ← mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.re #[some n, some b]
    let grothReTy ← mkEq (← mkAppOptM ``LeanProofs.IPRA.ZT.toZ #[some n, some Γ, some ra])
      (← mkAppOptM ``LeanProofs.IPRA.ZT.toZ #[some n, some Γ, some rb])
    let ia ← mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.im #[some n, some a]
    let ib ← mkAppOptM ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.im #[some n, some b]
    let grothImTy ← mkEq (← mkAppOptM ``LeanProofs.IPRA.ZT.toZ #[some n, some Γ, some ia])
      (← mkAppOptM ``LeanProofs.IPRA.ZT.toZ #[some n, some Γ, some ib])
    let mRe ← mkFreshExprMVar grothReTy
    let mIm ← mkFreshExprMVar grothImTy
    goal.assign (← mkAppOptM ``equal_of_values #[some n, some Γ, some a, some b, some mRe, some mIm])
    pure (mRe, mIm)
  let origGoals ← getGoals
  setGoals [mRe.mvarId!]
  closeScalarGrothGoal ctx extraEqs
  setGoals [mIm.mvarId!]
  closeScalarGrothGoal ctx extraEqs
  setGoals origGoals

/-! ### `ipra_gauss_canon`, `ipra_gauss_rep`, `ipra_gauss_eq`, `ipra_gauss_eval_dist` Core Solvers -/

private partial def solveCanonGoal (ctx : GFTContext) (goal : MVarId) : TacticM Unit := do
  let (n, Γ, φ) ← parsePrfGoal goal
  let peeled ← goal.withContext (peelFormula φ ctx.userSet)
  let w ← goal.withContext do withTransparency .reducible (whnfCore peeled)
  if w.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let args := w.getAppArgs
    let (g1, g2) ← goal.withContext do
      let g1 ← mkFreshExprMVar (← mkPrfTy n Γ args[2]!)
      let g2 ← mkFreshExprMVar (← mkPrfTy n Γ args[3]!)
      goal.assign (← mkAppOptM ``gft_and_i #[some n, some Γ, some args[2]!, some args[3]!, some g1, some g2])
      pure (g1, g2)
    solveCanonGoal ctx g1.mvarId!
    solveCanonGoal ctx g2.mvarId!
    return
  let some q := matchCanonical? peeled
    | goal.withContext do throwError "ipra_gauss_canon: expected `canonical _` goal, got `{φ}`"
  let some pf ← goal.withContext (proveCanonical? ctx q)
    | goal.withContext do throwError "ipra_gauss_canon: could not prove canonicality for `{q}`"
  goal.assign pf

private def solveRepGoal (ctx : GFTContext) (goal : MVarId) : TacticM Unit := do
  let (n, Γ, φ) ← parsePrfGoal goal
  let peeled ← goal.withContext (peelFormula φ ctx.userSet)
  let some (q, a, D) := matchRepresents? peeled
    | goal.withContext do throwError "ipra_gauss_rep: expected `represents _ _ _` goal, got `{φ}`"
  let sr ← goal.withContext (synthesizeRep? ctx q)
  let extraEqs ← goal.withContext (collectGrothEqs ctx #[q, a, D, sr.a, sr.E] true)
  if ← goal.withContext (matchTermFast sr.E D) then
    if ← goal.withContext (matchTermFast sr.a a) then
      goal.assign sr.rep
      return
    let eqM ← goal.withContext do mkFreshExprMVar (← mkPrfTy n Γ (← mkEqual n sr.a a))
    let origGoals ← getGoals
    setGoals [eqM.mvarId!]
    solveGaussValEq ctx eqM.mvarId! sr.a a extraEqs
    setGoals origGoals
    goal.withContext do
      let eqRef ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some q]
      let eqD ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some D]
      goal.assign (← mkAppOptM ``represents_congr
        #[some n, some Γ, some q, some q, some sr.a, some a, some sr.E, some D,
          some eqRef, some eqM, some eqD, some sr.rep])
  else
    let lhs ← goal.withContext (mkScale n D sr.a)
    let rhs ← goal.withContext (mkScale n sr.E a)
    let eqM ← goal.withContext do mkFreshExprMVar (← mkPrfTy n Γ (← mkEqual n lhs rhs))
    let origGoals ← getGoals
    setGoals [eqM.mvarId!]
    solveGaussValEq ctx eqM.mvarId! lhs rhs extraEqs
    setGoals origGoals
    goal.withContext do
      goal.assign (← mkAppOptM ``represents_of_cross
        #[some n, some Γ, some q, some sr.a, some sr.E, some a, some D,
          some sr.pos, some sr.rep, some eqM])

private partial def solveGaussEqGoal (ctx : GFTContext) (goal : MVarId) : TacticM Unit := do
  let (n, Γ, φ) ← parsePrfGoal goal
  let peeled ← goal.withContext (peelFormula φ ctx.userSet)
  let w ← goal.withContext do withTransparency .reducible (whnfCore peeled)
  if w.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let args := w.getAppArgs
    let (g1, g2) ← goal.withContext do
      let g1 ← mkFreshExprMVar (← mkPrfTy n Γ args[2]!)
      let g2 ← mkFreshExprMVar (← mkPrfTy n Γ args[3]!)
      goal.assign (← mkAppOptM ``gft_and_i #[some n, some Γ, some args[2]!, some args[3]!, some g1, some g2])
      pure (g1, g2)
    solveGaussEqGoal ctx g1.mvarId!
    solveGaussEqGoal ctx g2.mvarId!
    return
  let some (lhs, rhs) := matchFmEq? peeled
    | goal.withContext do throwError "ipra_gauss_eq: expected `lhs ≐ rhs` goal, got `{φ}`"
  if ← goal.withContext (matchTermFast lhs rhs) then
    goal.withContext do goal.assign (← mkAppOptM ``gft_eq_refl #[some n, some Γ, some lhs])
    return
  let sl ← goal.withContext (synthesizeRep? ctx lhs)
  let sr ← goal.withContext (synthesizeRep? ctx rhs)
  let some lCan ← goal.withContext (proveCanonical? ctx lhs)
    | goal.withContext do throwError "ipra_gauss_eq: could not prove `canonical` for LHS `{lhs}`"
  let some rCan ← goal.withContext (proveCanonical? ctx rhs)
    | goal.withContext do throwError "ipra_gauss_eq: could not prove `canonical` for RHS `{rhs}`"
  let extraEqs ← goal.withContext (collectGrothEqs ctx #[lhs, rhs, sl.a, sr.a, sl.E, sr.E] true)
  if ← goal.withContext (matchTermFast sl.E sr.E) then
    let eqM ← goal.withContext do mkFreshExprMVar (← mkPrfTy n Γ (← mkEqual n sl.a sr.a))
    let origGoals ← getGoals
    setGoals [eqM.mvarId!]
    solveGaussValEq ctx eqM.mvarId! sl.a sr.a extraEqs
    setGoals origGoals
    goal.withContext do
      goal.assign (← mkAppOptM ``eq_of_reps_same
        #[some n, some Γ, some lhs, some rhs, some sl.a, some sr.a, some sl.E,
          some lCan, some rCan, some sl.pos, some sl.rep, some sr.rep, some eqM])
  else
    let scaledL ← goal.withContext (mkScale n sr.E sl.a)
    let scaledR ← goal.withContext (mkScale n sl.E sr.a)
    let eqM ← goal.withContext do mkFreshExprMVar (← mkPrfTy n Γ (← mkEqual n scaledL scaledR))
    let origGoals ← getGoals
    setGoals [eqM.mvarId!]
    solveGaussValEq ctx eqM.mvarId! scaledL scaledR extraEqs
    setGoals origGoals
    goal.withContext do
      goal.assign (← mkAppOptM ``eq_of_reps
        #[some n, some Γ, some lhs, some rhs, some sl.a, some sr.a, some sl.E, some sr.E,
          some lCan, some rCan, some sl.pos, some sr.pos, some sl.rep, some sr.rep, some eqM])

private def tryAutoCloseClearedLe (ctx : GFTContext) (mg : MVarId)
    (extraPos : Array Expr := #[]) : TacticM Bool := do
  let (n, Γ, φ) ← parsePrfGoal mg
  let some (lhs, rhs) := matchLe? φ | return false
  let origGoals ← getGoals
  let st ← saveState
  -- 1. Try `ipra_le!` with `extraPos`, `ctx.explicitHints`, and `ctx.userLs`.
  try
    let mut curMg := mg
    let mut idx : Nat := 0
    for pf in extraPos ++ ctx.explicitHints.map Prod.fst do
      let ty ← curMg.withContext do instantiateMVars (← inferType pf)
      let lctx ← curMg.withContext getLCtx
      let mut nm := Name.mkSimple s!"_gft_le_{idx}"
      idx := idx + 1
      while (lctx.findFromUserName? nm).isSome do
        nm := Name.mkSimple s!"_gft_le_{idx}"
        idx := idx + 1
      let g1 ← curMg.assert nm ty pf
      let (_, g2) ← g1.intro1P
      curMg := g2
    setGoals [curMg]
    if ctx.userLs.isEmpty then
      evalTactic (← `(tactic| ipra_le!))
    else
      let ls := ctx.userLs
      evalTactic (← `(tactic| ipra_le! using [$ls,*]))
    if (← getGoals).isEmpty then
      setGoals origGoals
      return true
  catch _ => pure ()
  restoreState st
  -- 2. Try closing when `lhs ≐ rhs` holds over `Groth (Q Γ)` (using `normSq_eval` and harvested Gaussian equations).
  try
    setGoals [mg]
    let eqPhi ← mg.withContext (mkAppOptM ``LeanProofs.ConciseIPRA.Fm.eq #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n, some lhs, some rhs])
    let eqM ← mg.withContext do mkFreshExprMVar (← mkPrfTy n Γ eqPhi)
    let grothEqTy ← mg.withContext do
      let qL ← mkAppOptM ``LeanProofs.IPRA.Q.mk #[some n, some Γ, some lhs]
      let qR ← mkAppOptM ``LeanProofs.IPRA.Q.mk #[some n, some Γ, some rhs]
      mkEq (← mkAppOptM ``LeanProofs.IPRA.Groth.ι #[none, none, some qL])
        (← mkAppOptM ``LeanProofs.IPRA.Groth.ι #[none, none, some qR])
    let gM ← mg.withContext (mkFreshExprMVar grothEqTy)
    let extraEqs ← mg.withContext (collectGrothEqs ctx #[lhs, rhs] true)
    setGoals [gM.mvarId!]
    closeScalarGrothGoal ctx extraEqs
    mg.withContext do
      eqM.mvarId!.assign (← mkAppOptM ``LeanProofs.IPRA.deriveNat #[some n, some Γ, some lhs, some rhs, some gM])
      let hReflR ← mkAppOptM ``LeanProofs.IPRA.le_refl #[some n, some Γ, some rhs]
      let hReflR2 ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some rhs]
      let symEq ← mkAppOptM ``gft_eq_symm #[some n, some Γ, some lhs, some rhs, some eqM]
      mg.assign (← mkAppOptM ``LeanProofs.IPRA.le_congr
        #[some n, some Γ, some rhs, some lhs, some rhs, some rhs, some symEq, some hReflR2, some hReflR])
    setGoals origGoals
    return true
  catch _ =>
    restoreState st
    return false

private def solveEvalDistGoal (ctx : GFTContext) (goal : MVarId) : TacticM (Array MVarId) := do
  let (n, Γ, φ) ← parsePrfGoal goal
  let peeled ← goal.withContext (peelFormula φ ctx.userSet)

  -- Handle `distanceBounded q r A B`.
  if let some (q, r, A, B) := matchDistanceBounded? peeled then
    let some hB ← goal.withContext (provePos? ctx B)
      | goal.withContext do throwError "ipra_gauss_eval_dist: could not prove positivity `le one {B}`"
    let sq ← goal.withContext (synthesizeRep? ctx q)
    let sr ← goal.withContext (synthesizeRep? ctx r)
    -- Fast path: exact-zero distance (works even when `A = zero`).
    let extraEqs ← goal.withContext (collectGrothEqs ctx #[q, r, A, B, sq.a, sr.a, sq.E, sr.E] true)
    let origGoals ← getGoals
    let stFast ← saveState
    try
      if ← goal.withContext (matchTermFast sq.E sr.E) then
        let eqM ← goal.withContext do mkFreshExprMVar (← mkPrfTy n Γ (← mkEqual n sq.a sr.a))
        setGoals [eqM.mvarId!]
        solveGaussValEq ctx eqM.mvarId! sq.a sr.a extraEqs
        setGoals origGoals
        goal.withContext do
          goal.assign (← mkAppOptM ``distanceBounded_of_same_rep
            #[some n, some Γ, some q, some r, some sq.a, some sr.a, some sq.E, some A, some B,
              some sq.pos, some hB, some sq.rep, some sr.rep, some eqM])
        return #[]
      else
        let sL ← goal.withContext (mkScale n sr.E sq.a)
        let sR ← goal.withContext (mkScale n sq.E sr.a)
        let eqM ← goal.withContext do mkFreshExprMVar (← mkPrfTy n Γ (← mkEqual n sL sR))
        setGoals [eqM.mvarId!]
        solveGaussValEq ctx eqM.mvarId! sL sR extraEqs
        setGoals origGoals
        goal.withContext do
          goal.assign (← mkAppOptM ``distanceBounded_of_cross_eq
            #[some n, some Γ, some q, some r, some sq.a, some sr.a, some sq.E, some sr.E, some A, some B,
              some sq.pos, some sr.pos, some hB, some sq.rep, some sr.rep, some eqM])
        return #[]
    catch _ =>
      restoreState stFast
    -- Path 2: reduce `distanceBounded q r A B` (= `bounded (qsub q r) A B`) by synthesizing `qsub q r`.
    let qsubExpr ← goal.withContext (mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub #[some n, some q, some r])
    let sd ← goal.withContext (synthesizeRep? ctx qsubExpr)
    let leGoal ← goal.withContext do
      if ← matchTermFast sd.E B then
        let gTy ← mkPrfTy n Γ (← mkAppOptM ``LeanProofs.IPRA.le #[some n, some (← mkNormSq n sd.a), some (← mkPMul A A)])
        let mg ← mkFreshExprMVar gTy
        goal.assign (← mkAppOptM ``bounded_of_same_denominator
          #[some n, some Γ, some qsubExpr, some sd.a, some A, some B, some hB, some sd.rep, some mg])
        pure mg.mvarId!
      else
        let lhsE ← mkPMul (← mkPMul B B) (← mkNormSq n sd.a)
        let rhsE ← mkPMul (← mkPMul A A) (← mkPMul sd.E sd.E)
        let gTy ← mkPrfTy n Γ (← mkAppOptM ``LeanProofs.IPRA.le #[some n, some lhsE, some rhsE])
        let mg ← mkFreshExprMVar gTy
        goal.assign (← mkAppOptM ``bounded_of_cleared
          #[some n, some Γ, some qsubExpr, some sd.a, some sd.E, some A, some B,
            some sd.pos, some hB, some sd.rep, some mg])
        pure mg.mvarId!
    -- Simplify `normSq` terms when possible cleanly, then attempt auto-closure.
    let cleanMg ← leGoal.withContext do
      let (_, _, lφ) ← parsePrfGoal leGoal
      let some (lL, lR) := matchLe? lφ | return leGoal
      if let some (lL', hL) ← simplifyNormSqTerm? ctx lL then
        let mg' ← mkFreshExprMVar (← mkPrfTy n Γ (← mkAppOptM ``LeanProofs.IPRA.le #[some n, some lL', some lR]))
        let hLsym ← mkAppOptM ``gft_eq_symm #[some n, some Γ, some lL, some lL', some hL]
        let hRrefl ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some lR]
        leGoal.assign (← mkAppOptM ``LeanProofs.IPRA.le_congr
          #[some n, some Γ, some lL', some lL, some lR, some lR, some hLsym, some hRrefl, some mg'])
        return mg'.mvarId!
      return leGoal
    if ← tryAutoCloseClearedLe ctx cleanMg #[sd.pos, hB] then
      return #[]
    return #[cleanMg]

  -- Handle `bounded q A B`.
  if let some (q, A, B) := matchBounded? peeled then
    let some hB ← goal.withContext (provePos? ctx B)
      | goal.withContext do throwError "ipra_gauss_eval_dist: could not prove positivity `le one {B}`"
    let sq ← goal.withContext (synthesizeRep? ctx q)
    let zeroC := mkApp (mkConst ``LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder.zeroCode) n
    let extraEqs ← goal.withContext (collectGrothEqs ctx #[q, A, B, sq.a, sq.E] true)
    let origGoals ← getGoals
    let stFast ← saveState
    try
      let eqM ← goal.withContext do mkFreshExprMVar (← mkPrfTy n Γ (← mkEqual n sq.a zeroC))
      setGoals [eqM.mvarId!]
      solveGaussValEq ctx eqM.mvarId! sq.a zeroC extraEqs
      setGoals origGoals
      goal.withContext do
        goal.assign (← mkAppOptM ``bounded_of_zero_rep
          #[some n, some Γ, some q, some sq.a, some sq.E, some A, some B,
            some sq.pos, some hB, some sq.rep, some eqM])
      return #[]
    catch _ =>
      restoreState stFast
    let leGoal ← goal.withContext do
      if ← matchTermFast sq.E B then
        let gTy ← mkPrfTy n Γ (← mkAppOptM ``LeanProofs.IPRA.le #[some n, some (← mkNormSq n sq.a), some (← mkPMul A A)])
        let mg ← mkFreshExprMVar gTy
        goal.assign (← mkAppOptM ``bounded_of_same_denominator
          #[some n, some Γ, some q, some sq.a, some A, some B, some hB, some sq.rep, some mg])
        pure mg.mvarId!
      else
        let lhsE ← mkPMul (← mkPMul B B) (← mkNormSq n sq.a)
        let rhsE ← mkPMul (← mkPMul A A) (← mkPMul sq.E sq.E)
        let gTy ← mkPrfTy n Γ (← mkAppOptM ``LeanProofs.IPRA.le #[some n, some lhsE, some rhsE])
        let mg ← mkFreshExprMVar gTy
        goal.assign (← mkAppOptM ``bounded_of_cleared
          #[some n, some Γ, some q, some sq.a, some sq.E, some A, some B,
            some sq.pos, some hB, some sq.rep, some mg])
        pure mg.mvarId!
    let cleanMg ← leGoal.withContext do
      let (_, _, lφ) ← parsePrfGoal leGoal
      let some (lL, lR) := matchLe? lφ | return leGoal
      if let some (lL', hL) ← simplifyNormSqTerm? ctx lL then
        let mg' ← mkFreshExprMVar (← mkPrfTy n Γ (← mkAppOptM ``LeanProofs.IPRA.le #[some n, some lL', some lR]))
        let hLsym ← mkAppOptM ``gft_eq_symm #[some n, some Γ, some lL, some lL', some hL]
        let hRrefl ← mkAppOptM ``gft_eq_refl #[some n, some Γ, some lR]
        leGoal.assign (← mkAppOptM ``LeanProofs.IPRA.le_congr
          #[some n, some Γ, some lL', some lL, some lR, some lR, some hLsym, some hRrefl, some mg'])
        return mg'.mvarId!
      return leGoal
    if ← tryAutoCloseClearedLe ctx cleanMg #[sq.pos, hB] then
      return #[]
    return #[cleanMg]

  goal.withContext do throwError "ipra_gauss_eval_dist: expected `distanceBounded` or `bounded` goal, got `{φ}`"

end MetaEngine

end LeanProofs.IPRA.Analysis.GaussianFieldTactics

/-! ## Section 3: Public User-Facing Tactics -/

open Lean Elab Tactic Meta
open LeanProofs.IPRA.Analysis.GaussianFieldTactics

/-- `ipra_gauss_canon (with [h₁, …])? (using [d₁, …])?`:
prove `Γ ⊢[PRAAx] canonical q` (and conjunctions) over Gaussian-rational constructors,
both `qone` definitions, pairs, wrapper definitions, and `≐` equalities. -/
syntax "ipra_gauss_canon" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_gauss_val_eq (with [h₁, …])? (using [d₁, …])?`:
prove `Γ ⊢[PRAAx] GaussianRootAlgebra.equal a b` (and conjunctions) by reducing real/imaginary
coordinates to `Groth (Q Γ)` polynomial identities with atomic `ZT.toZ Γ (re _)`/`im _`,
harvested `equal`/`ZT.eq`/`≐` equations, and Gröbner closure via `ipra_alg`. -/
syntax "ipra_gauss_val_eq" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_gauss_rep (with [h₁, …])? (using [d₁, …])?`:
prove `Γ ⊢[PRAAx] represents q a D` by bottom-up representation synthesis over Gaussian
arithmetic, conjugation, real-axis embedding, `natScale`, `power`, `reciprocal`, and
cross-multiplication (`represents_of_cross`). -/
syntax "ipra_gauss_rep" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_gauss_eq (with [h₁, …])? (using [d₁, …])?`:
prove `Γ ⊢[PRAAx] lhs ≐ rhs` (and conjunctions) for canonical Gaussian rationals by
canonicality checking, bottom-up representation synthesis, unit-circle/inverse equation
harvesting, and `ipra_gauss_val_eq`. -/
syntax "ipra_gauss_eq" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_gauss_eval_dist (with [h₁, …])? (using [d₁, …])?` (alias `ipra_gauss_bound`):
discharge `distanceBounded q r A B` or `bounded q A B` when the represented values are equal
(even for `A = zero`), or clear denominators cleanly to a simplified `le` obligation closed by
`ipra_le!` / `normSq_eval` when possible. -/
syntax "ipra_gauss_eval_dist" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
syntax "ipra_gauss_bound" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

private partial def splitMetaAndGoals (goal : MVarId) : MetaM (Array MVarId) := do
  let ty ← goal.withContext do
    instantiateMVars (← withTransparency .reducible (whnf (← goal.getType)))
  if ty.isAppOfArity ``And 2 then
    let args := ty.getAppArgs
    let (g1, g2) ← goal.withContext do
      let g1 ← mkFreshExprMVar args[0]!
      let g2 ← mkFreshExprMVar args[1]!
      goal.assign (← mkAppOptM ``And.intro #[some args[0]!, some args[1]!, some g1, some g2])
      pure (g1, g2)
    return (← splitMetaAndGoals g1.mvarId!) ++ (← splitMetaAndGoals g2.mvarId!)
  return #[goal]

elab_rules : tactic
  | `(tactic| ipra_gauss_canon $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let leaves ← splitMetaAndGoals goal
    for g in leaves do
      let ctx ← buildGFTContext g w simpLs
      solveCanonGoal ctx g
    setGoals rest

  | `(tactic| ipra_gauss_val_eq $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let leaves ← splitMetaAndGoals goal
    for g in leaves do
      let ctx ← buildGFTContext g w simpLs
      let (_, _, φ) ← parsePrfGoal g
      let extraEqs ← g.withContext (collectGrothEqs ctx #[φ] true)
      solveEqualGoal ctx g extraEqs
    setGoals rest

  | `(tactic| ipra_gauss_rep $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let ctx ← buildGFTContext goal w simpLs
    solveRepGoal ctx goal
    setGoals rest

  | `(tactic| ipra_gauss_eq $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let leaves ← splitMetaAndGoals goal
    for g in leaves do
      let ctx ← buildGFTContext g w simpLs
      solveGaussEqGoal ctx g
    setGoals rest

  | `(tactic| ipra_gauss_eval_dist $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let ctx ← buildGFTContext goal w simpLs
    let rem ← solveEvalDistGoal ctx goal
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_gauss_bound $[with [$hs,*]]? $[using [$ls,*]]?) => do
    evalTactic (← `(tactic| ipra_gauss_eval_dist $[with [$hs,*]]? $[using [$ls,*]]?))
