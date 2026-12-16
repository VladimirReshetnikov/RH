import IPRADerivations.Algebra.FiniteSeries.HenselIdempotentsAndTowers
import IPRADerivations.Algebra.FiniteSeries.JetMap

/-! # Polynomial ring arithmetic, Euclidean division, and Hensel factorization

General algebraic infrastructure for truncated polynomials of bounded degree inside
`R[T] / (T^N)` (with coefficient ring `(q, F, R, S)` satisfying `[Coefficients]`,
`[ModularCoefficients]`, `[UnitalCoefficients]` and zero `GRH` imports):

- **Section 1 (`PolyRingAndDivision`)**: Polynomial normalization, negation/subtraction,
  coefficient actions, monomials, quantifier-free degree truncation (`polyTrunc`) and monicity
  (`polyMonic`), product degree bounds, uniqueness of monic Euclidean division, and constructive
  monic division (`polyDivQ`, `polyDivR`) with linearity under coefficient actions.
- **Section 2 (`HenselFactorLift`)**: Constructive quadratic Newton-Hensel factorization
  (`henselFactorG`, `henselFactorH`, `henselFactorU`, `henselFactorV`) lifting a coprime
  factorization `P ≡ G0 · H0 (mod z)`, `U0 · G0 + V0 · H0 ≡ 1 (mod z)` to an exact
  factorization `P = G · H`, `U · G + V · H = 1` whenever `z^K = 0`, together with exact
  uniqueness (`hensel_factor_unique_at`, `hensel_factor_unique`).
- **Section 3 (`HenselFactorApplications`)**: Monic cofactors, transport along `coeffHom` /
  `jetMap` (`hom_preserves_hensel_factor`, `hom_hensel_factor_eq_unique`), `p`-adic and
  uniformizer/parameter polynomial Hensel factorization, multiplicativity of `towerEval`, the
  polynomial remainder theorem, and extraction of roots from linear Hensel factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Truncated Polynomial Ring Arithmetic, Degree Bounds, and Monic Division -/

section PolyRingAndDivision

private theorem coeff_sub_zero_of_red [Coefficients] [ModularCoefficients] (q F A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffSub q F A (coeffZero q F) ≐ A :=
  (sum_congr q F (.eqRefl A) (scalar_zero_vec q F (pred q))).eqTrans
    (coeff_add_zero_of_red q F A hq hA)

private theorem coeff_zero_sub_of_red [Coefficients] [ModularCoefficients] (q F A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffSub q F (coeffZero q F) A ≐ coeffNeg q F A :=
  coeff_zero_add_of_red q F (coeffNeg q F A) hq (coeff_neg_red q F A hq)

private theorem coeff_neg_zero_of_red [Coefficients] (q F : PTm n) :
    Γ ⊢[PRAAx] coeffNeg q F (coeffZero q F) ≐ coeffZero q F :=
  scalar_zero_vec q F (pred q)

private theorem monus_add_cancel_right (a k : PTm n) :
    Γ ⊢[PRAAx] monus (k + a) k ≐ a :=
  (congrMonus (add_comm k a) (.eqRefl k)).eqTrans (add_monus a k)

variable [Coefficients]

/-- A `coeffSum` whose summand at `k < N` is reduced and whose other summands vanish equals the
`k`-th summand. -/
theorem coeff_sum_single_hit (f : PTm 2) (q F N k x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] lt k N)
    (hred : Γ ⊢[PRAAx] coeffScale q F one (inst2 f k x) ≐ inst2 f k x)
    (hother : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      neg (var 0 ≐ Syn.shift k) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] coeffSum f q F N x ≐ inst2 f k x := by
  have inv : Γ ⊢[PRAAx]
      (lt k N ⟶ coeffSum f q F N x ≐ inst2 f k x) ⋏
        (le N k ⟶ coeffSum f q F N x ≐ coeffZero q F) := by
    ipra_induct_upto N using [subst_coeffSum, subst_inst2, subst_coeffZero]
    · refine .andI (.impI ?_) (.impI ?_)
      · exact le_lt_absurd _ (zero_le _) Prf.hyp0
      · exact coeff_sum_zero _ _ _ _
    · ipra_step [ih, hi] with [hq, hred] using [subst_coeffSum, subst_inst2, subst_coeffZero]
      ipra_scope t sh Δ shifting [q, F, N, k, x]
      have ht_at : Δ ⊢[PRAAx] neg (t ≐ k') ⟶ inst2 f t x' ≐ coeffZero q' F' :=
        hother.allOpen.wk.wk.impE hi
      refine .andI (.impI ?_) (.impI ?_)
      · refine .orE (Order.lt_succ_cases (Prf.hyp0 : (lt k' (succ t) :: Δ) ⊢[PRAAx] lt k' (succ t))) ?_ ?_
        · let Δ1 := lt k' t :: lt k' (succ t) :: Δ
          have hs := ih.wk.wk.andE₁.impE (Prf.hyp0 : Δ1 ⊢[PRAAx] lt k' t)
          have hne := Order.ne_symm (Common.ne_of_lt (Prf.hyp0 : Δ1 ⊢[PRAAx] lt k' t))
          have ht0 := ht_at.wk.wk.impE hne
          exact (coeff_sum_succ _ _ _ _ _).eqTrans
            ((sum_congr _ _ hs ht0).eqTrans (coeff_add_zero_of_red _ _ _ hq.wk.wk hred.wk.wk))
        · let Δ2 := (k' ≐ t) :: lt k' (succ t) :: Δ
          have htk : Δ2 ⊢[PRAAx] t ≐ k' := (Prf.hyp0 : Δ2 ⊢[PRAAx] k' ≐ t).eqSymm
          have hle : Δ2 ⊢[PRAAx] le t k' := le_congr (.eqRefl t) htk (le_refl t)
          have hs := ih.wk.wk.andE₂.impE hle
          have hterm : Δ2 ⊢[PRAAx] inst2 f t x' ≐ inst2 f k' x' := congrInst2 f htk (.eqRefl x')
          have hterm_red : Δ2 ⊢[PRAAx] coeffScale q' F' one (inst2 f t x') ≐ inst2 f t x' :=
            (scalar_right_congr _ _ _ hterm).eqTrans (hred.wk.wk.eqTrans hterm.eqSymm)
          exact (coeff_sum_succ _ _ _ _ _).eqTrans
            ((sum_congr _ _ hs (.eqRefl _)).eqTrans
              ((coeff_zero_add_of_red _ _ _ hq.wk.wk hterm_red).eqTrans hterm))
      · let Δ3 := le (succ t) k' :: Δ
        have hle : Δ3 ⊢[PRAAx] le t k' := le_of_lt (Prf.hyp0 : Δ3 ⊢[PRAAx] le (succ t) k')
        have hne : Δ3 ⊢[PRAAx] neg (t ≐ k') := Common.ne_of_lt Prf.hyp0
        exact (coeff_sum_succ _ _ _ _ _).eqTrans
          ((sum_congr _ _ (ih.wk.andE₂.impE hle) (ht_at.wk.impE hne)).eqTrans (empty_add_empty _ _))
  exact inv.andE₁.impE hk

/-- Every entry `< N` of a `1`-reduced table is coefficient-reduced. -/
theorem polyRed_at (q F N A i : PTm n) (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coeffScale q F one (entry A i) ≐ entry A i :=
  (jet_scale_at q F N one A i hi).eqSymm.eqTrans (entry_congr hA (.eqRefl i))

/-- Bounded entrywise extensionality for `1`-reduced polynomials of length `N`. -/
theorem poly_eq_of_entries (q F N A B : PTm n)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hent : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] A ≐ B := by
  have hS : Γ ⊢[PRAAx] jetScale q F N one A ≐ jetScale q F N one B := by
    apply sequence_congr_bounded jetScaleBody jetScaleBody
    ipra_enter [hi] using [subst_jetScaleData]
    refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
    exact scalar_right_congr _ _ _ (hent.allOpen.wk.impE hi)
  exact hA.eqSymm.eqTrans (hS.eqTrans hB)

/-- Any scaled polynomial table is `1`-reduced. -/
theorem poly_scale_red (q F N c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (jetScale q F N c A) ≐ jetScale q F N c A := by
  refine sequence_congr_bounded jetScaleBody jetScaleBody _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetScaleData, subst_jetScale]
  ipra_scope i sh Δ shifting [q, F, N, c, A]
  exact (jet_scale_body q' F' one (jetScale q' F' N' c' A') i).eqTrans
    ((scalar_right_congr q' F' one (jet_scale_at q' F' N' c' A' i hi)).eqTrans
      ((coeff_scale_one_scale q' F' c' (entry A' i) hq).eqTrans
        (jet_scale_body q' F' c' A' i).eqSymm))

/-- The zero polynomial table is `1`-reduced. -/
theorem poly_zero_red (q F N : PTm n) :
    Γ ⊢[PRAAx] jetScale q F N one (jetZero q F N) ≐ jetZero q F N := by
  refine sequence_congr_bounded jetScaleBody (var 1) _ _ _ ?_
  ipra_enter [hi] using [subst_jetScaleData, subst_jetZero, subst_coeffZero]
  refine (jet_scale_body _ _ _ _ _).eqTrans ?_
  exact (scalar_right_congr _ _ _ (jet_zero_at _ _ _ _ hi)).eqTrans (scalar_zero_vec _ _ _)

/-- Any polynomial product is `1`-reduced. -/
theorem poly_mul_red (q F R S N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (jetMul q F R S N A B) ≐ jetMul q F R S N A B := by
  refine sequence_congr_bounded jetScaleBody (productBody jetEntry jetEntry) _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_jetScaleData, subst_jetMul, subst_productData]
  ipra_scope m sh Δ shifting [q, F, R, S, N, A, B]
  refine (jet_scale_body _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  unfold cauchy
  have hf := fold_scale (crossBody jetEntry jetEntry) (crossBody jetEntry jetEntry)
    q' F' one (succ m) (crossData q' F' R' S' A' B' m) (crossData q' F' R' S' A' B' m) hq ?_
  · exact hf.eqTrans (product_at jetEntry jetEntry q' F' R' S' A' B' m).eqSymm
  · ipra_enter [_hi] with [hq] using [subst_crossData]
    exact (scalar_right_congr _ _ _ (cross_at _ _ _ _ _ _ _ _ _ _)).eqTrans
      ((one_product _ _ _ _ _ _ hq).eqTrans (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)

/-- Any polynomial action table is `1`-reduced. -/
theorem poly_act_red (q F R S N X A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (jetAct q F R S N X A) ≐ jetAct q F R S N X A := by
  refine sequence_congr_bounded jetScaleBody jetActBody _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetScaleData, subst_jetAct, subst_jetActData]
  ipra_scope i sh Δ shifting [q, F, R, S, N, X, A]
  refine (jet_scale_body _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  exact (one_product _ _ _ _ _ _ hq).eqTrans (jet_act_body _ _ _ _ _ _ _).eqSymm

/-- The sum of two `1`-reduced polynomials is `1`-reduced. -/
theorem poly_add_red (q F N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] jetScale q F N one (jetAdd q F N A B) ≐ jetAdd q F N A B := by
  refine sequence_congr_bounded jetScaleBody jetAddBody _ _ _ ?_
  ipra_enter [hi] with [hq, hA, hB] using [subst_jetScaleData, subst_jetAdd, subst_jetAddData]
  ipra_scope i sh Δ shifting [q, F, N, A, B]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact (scalar_right_congr _ _ _ (jet_add_at _ _ _ _ _ _ hi)).eqTrans
    (coeff_scale_one_add q' F' (entry A' i) (entry B' i) hq
      (polyRed_at q' F' N' A' i hA hi) (polyRed_at q' F' N' B' i hB hi))

/-- Zero is a left additive identity for `1`-reduced polynomials. -/
theorem poly_zero_add (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) A ≐ A := by
  refine poly_eq_of_entries q F N _ _ (poly_add_red q F N _ _ hq (poly_zero_red q F N) hA) hA ?_
  ipra_enter [hi] with [hq, hA] using [subst_jetAdd, subst_jetZero]
  ipra_scope i sh Δ shifting [q, F, N, A]
  exact (jet_add_at q' F' N' (jetZero q' F' N') A' i hi).eqTrans
    ((sum_congr q' F' (jet_zero_at q' F' N' i hi) (.eqRefl _)).eqTrans
      (coeff_zero_add_of_red q' F' (entry A' i) hq (polyRed_at q' F' N' A' i hA hi)))

/-- Zero is a right additive identity for `1`-reduced polynomials. -/
theorem poly_add_zero (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] jetAdd q F N A (jetZero q F N) ≐ A :=
  (jet_add_comm q F N A (jetZero q F N)).eqTrans (poly_zero_add q F N A hq hA)

/-- Left multiplication by the unit polynomial equals scaling by `1`. -/
theorem poly_unit_mul [UnitalCoefficients] (q F R S N A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetUnit q F R S N) A ≐ jetScale q F N one A := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_const_mul q F R S N (coeffUnit q F R S) A pos).eqTrans ?_
  refine sequence_congr_bounded jetActBody jetScaleBody _ _ _ ?_
  ipra_enter [_hi] with [hq, hF, hR] using [subst_jetActData, subst_coeffUnit, subst_jetScaleData, pw]
  ipra_scope i sh Δ shifting [q, F, R, S, A]
  exact (jet_act_body q' F' R' S' (coeffUnit q' F' R' S') A' i).eqTrans
    ((UnitalCoefficients.unit_action q' F' R' S' (entry A' i) hq hF hR).eqTrans
      (jet_scale_body q' F' one A' i).eqSymm)

/-- Left multiplication by `jetUnit` fixes any `1`-reduced polynomial. -/
theorem poly_unit_mul_of_red [UnitalCoefficients] (q F R S N A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetUnit q F R S N) A ≐ A :=
  (poly_unit_mul q F R S N A hq hF hR).eqTrans hA

/-- Right multiplication by `jetUnit` fixes any `1`-reduced polynomial. -/
theorem poly_mul_unit_of_red [UnitalCoefficients] (q F R S N A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A :=
  (jet_mul_comm q F R S N A (jetUnit q F R S N) (le_trans Common.one_le_two hq) hF).eqTrans
    (poly_unit_mul_of_red q F R S N A hq hF hR hA)

/-- Modular negation of a truncated polynomial: entrywise `(q ∸ 1) • A_i`. -/
def polyNeg (q F N A : PTm n) : PTm n := jetScale q F N (pred q) A
omit [Coefficients] in
ipra_subst polyNeg [subst_jetScale]

/-- Modular difference `A - B` of truncated polynomials. -/
def polySub (q F N A B : PTm n) : PTm n := jetAdd q F N A (polyNeg q F N B)
omit [Coefficients] in
ipra_subst polySub [subst_jetAdd, subst_polyNeg]

theorem poly_neg_at (q F N A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (polyNeg q F N A) i ≐ coeffNeg q F (entry A i) :=
  jet_scale_at q F N (pred q) A i hi

theorem poly_sub_at (q F N A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (polySub q F N A B) i ≐ coeffSub q F (entry A i) (entry B i) :=
  (jet_add_at q F N A (polyNeg q F N B) i hi).eqTrans
    (sum_congr q F (.eqRefl _) (poly_neg_at q F N B i hi))

theorem poly_neg_congr (q F N : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] polyNeg q F N A ≐ polyNeg q F N B := by
  ipra_rw [h] using [subst_polyNeg]

theorem poly_sub_congr (q F N : PTm n) {A A' B B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] polySub q F N A B ≐ polySub q F N A' B' := by
  ipra_rw [hA, hB] using [subst_polySub]

theorem poly_neg_red (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (polyNeg q F N A) ≐ polyNeg q F N A :=
  poly_scale_red q F N (pred q) A hq

theorem poly_sub_red (q F N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] jetScale q F N one (polySub q F N A B) ≐ polySub q F N A B :=
  poly_add_red q F N A (polyNeg q F N B) hq hA (poly_neg_red q F N B hq)

section PolyModularLaws

variable [ModularCoefficients]

theorem poly_add_neg (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] jetAdd q F N A (polyNeg q F N A) ≐ jetZero q F N := by
  refine poly_eq_of_entries q F N _ _
    (poly_add_red q F N A (polyNeg q F N A) hq hA (poly_neg_red q F N A hq))
    (poly_zero_red q F N) ?_
  ipra_enter [hi] with [hq, hA] using [subst_jetAdd, subst_polyNeg, subst_jetZero]
  ipra_scope i sh Δ shifting [q, F, N, A]
  exact ((jet_add_at q' F' N' A' (polyNeg q' F' N' A') i hi).eqTrans
    ((sum_congr q' F' (.eqRefl _) (poly_neg_at q' F' N' A' i hi)).eqTrans
      (coeff_add_inverse q' F' (entry A' i) hq (polyRed_at q' F' N' A' i hA hi)))).eqTrans
    (jet_zero_at q' F' N' i hi).eqSymm

theorem poly_sub_self (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] polySub q F N A A ≐ jetZero q F N :=
  poly_add_neg q F N A hq hA

omit [ModularCoefficients] in
theorem poly_neg_zero (q F N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyNeg q F N (jetZero q F N) ≐ jetZero q F N := by
  refine poly_eq_of_entries q F N _ _ (poly_neg_red q F N _ hq) (poly_zero_red q F N) ?_
  ipra_enter [hi] using [subst_polyNeg, subst_jetZero]
  exact (poly_neg_at _ _ _ _ _ hi).eqTrans
    ((scalar_right_congr _ _ _ (jet_zero_at _ _ _ _ hi)).eqTrans
      ((scalar_zero_vec _ _ _).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm))

omit [ModularCoefficients] in
theorem poly_sub_zero (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] polySub q F N A (jetZero q F N) ≐ A :=
  (jet_add_congr q F N (.eqRefl A) (poly_neg_zero q F N hq)).eqTrans
    (poly_add_zero q F N A hq hA)

omit [ModularCoefficients] in
theorem poly_zero_sub (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polySub q F N (jetZero q F N) A ≐ polyNeg q F N A :=
  poly_zero_add q F N (polyNeg q F N A) hq (poly_neg_red q F N A hq)

theorem poly_neg_neg (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] polyNeg q F N (polyNeg q F N A) ≐ A := by
  refine poly_eq_of_entries q F N _ _ (poly_neg_red q F N _ hq) hA ?_
  ipra_enter [hi] with [hq, hA] using [subst_polyNeg]
  ipra_scope i sh Δ shifting [q, F, N, A]
  exact (poly_neg_at q' F' N' (polyNeg q' F' N' A') i hi).eqTrans
    ((coeffNeg_congr q' F' (poly_neg_at q' F' N' A' i hi)).eqTrans
      (coeff_neg_neg_of_red q' F' (entry A' i) hq (polyRed_at q' F' N' A' i hA hi)))

omit [ModularCoefficients] in
theorem poly_neg_add (q F N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyNeg q F N (jetAdd q F N A B) ≐
      jetAdd q F N (polyNeg q F N A) (polyNeg q F N B) := by
  refine poly_eq_of_entries q F N _ _
    (poly_neg_red q F N _ hq)
    (poly_add_red q F N _ _ hq (poly_neg_red q F N A hq) (poly_neg_red q F N B hq)) ?_
  ipra_enter [hi] with [hq] using [subst_polyNeg, subst_jetAdd]
  ipra_scope i sh Δ shifting [q, F, N, A, B]
  refine (poly_neg_at q' F' N' (jetAdd q' F' N' A' B') i hi).eqTrans (Prf.eqTrans ?_
    (jet_add_at q' F' N' (polyNeg q' F' N' A') (polyNeg q' F' N' B') i hi).eqSymm)
  exact (coeffNeg_congr q' F' (jet_add_at q' F' N' A' B' i hi)).eqTrans
    ((coeff_neg_add q' F' (entry A' i) (entry B' i) hq).eqTrans
      (sum_congr q' F' (poly_neg_at q' F' N' A' i hi).eqSymm
        (poly_neg_at q' F' N' B' i hi).eqSymm))

theorem poly_neg_sub (q F N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] polyNeg q F N (polySub q F N A B) ≐ polySub q F N B A :=
  (poly_neg_add q F N A (polyNeg q F N B) hq).eqTrans
    ((jet_add_congr q F N (.eqRefl _) (poly_neg_neg q F N B hq hB)).eqTrans
      (jet_add_comm q F N (polyNeg q F N A) B))

theorem poly_sub_add_cancel (q F N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] jetAdd q F N (polySub q F N A B) B ≐ A :=
  (jet_add_assoc q F N A (polyNeg q F N B) B hq).eqTrans
    ((jet_add_congr q F N (.eqRefl A)
        ((jet_add_comm q F N (polyNeg q F N B) B).eqTrans (poly_add_neg q F N B hq hB))).eqTrans
      (poly_add_zero q F N A hq hA))

theorem poly_add_sub_cancel (q F N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] polySub q F N (jetAdd q F N A B) B ≐ A :=
  (jet_add_assoc q F N A B (polyNeg q F N B) hq).eqTrans
    ((jet_add_congr q F N (.eqRefl A) (poly_add_neg q F N B hq hB)).eqTrans
      (poly_add_zero q F N A hq hA))

theorem poly_eq_of_sub_zero (q F N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (h : Γ ⊢[PRAAx] polySub q F N A B ≐ jetZero q F N) :
    Γ ⊢[PRAAx] A ≐ B :=
  (poly_sub_add_cancel q F N A B hq hA hB).eqSymm.eqTrans
    ((jet_add_congr q F N h (.eqRefl B)).eqTrans (poly_zero_add q F N B hq hB))

end PolyModularLaws

theorem poly_mul_neg_left (q F R S N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (polyNeg q F N A) B ≐ polyNeg q F N (jetMul q F R S N A B) :=
  jet_scale_mul q F R S N (pred q) A B hq

theorem poly_mul_neg_right (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetMul q F R S N A (polyNeg q F N B) ≐ polyNeg q F N (jetMul q F R S N A B) :=
  (jet_mul_comm q F R S N A (polyNeg q F N B) hq hF).eqTrans
    ((poly_mul_neg_left q F R S N B A hq).eqTrans
      (poly_neg_congr q F N (jet_mul_comm q F R S N B A hq hF)))

theorem poly_mul_sub_left (q F R S N A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (polySub q F N A B) C ≐
      polySub q F N (jetMul q F R S N A C) (jetMul q F R S N B C) :=
  (jet_add_mul q F R S N A (polyNeg q F N B) C hq).eqTrans
    (jet_add_congr q F N (.eqRefl _) (poly_mul_neg_left q F R S N B C hq))

theorem poly_mul_sub_right (q F R S N A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetMul q F R S N A (polySub q F N B C) ≐
      polySub q F N (jetMul q F R S N A B) (jetMul q F R S N A C) :=
  (jet_mul_add q F R S N A B (polyNeg q F N C) hq).eqTrans
    (jet_add_congr q F N (.eqRefl _) (poly_mul_neg_right q F R S N A C hq hF))

/-- Polynomial action by the zero coefficient vanishes. -/
theorem poly_act_zero_coeff (q F R S N A : PTm n) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffZero q F) A ≐ jetZero q F N := by
  refine sequence_congr_bounded jetActBody (var 1) _ _ _ ?_
  ipra_enter [_hi] using [subst_jetActData, subst_coeffZero]
  exact (jet_act_body _ _ _ _ _ _ _).eqTrans (empty_left_product _ _ _ _ _)

/-- Polynomial action on the zero polynomial vanishes. -/
theorem poly_act_zero_poly (q F R S N X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N X (jetZero q F N) ≐ jetZero q F N :=
  (jet_const_mul q F R S N X (jetZero q F N) hq).eqSymm.eqTrans (jet_mul_zero q F R S N _)

/-- Polynomial action by `coeffUnit` equals `1`-scaling. -/
theorem poly_act_unit_coeff [UnitalCoefficients] (q F R S N A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) A ≐ jetScale q F N one A := by
  refine sequence_congr_bounded jetActBody jetScaleBody _ _ _ ?_
  ipra_enter [_hi] with [hq, hF, hR] using [subst_jetActData, subst_coeffUnit, subst_jetScaleData, pw]
  ipra_scope i sh Δ shifting [q, F, R, S, A]
  exact (jet_act_body _ _ _ _ _ _ _).eqTrans
    ((UnitalCoefficients.unit_action q' F' R' S' (entry A' i) hq hF hR).eqTrans
      (jet_scale_body _ _ _ _ _).eqSymm)

/-- Polynomial action distributes over polynomial addition. -/
theorem poly_act_add_poly (q F R S N X A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N X (jetAdd q F N A B) ≐
      jetAdd q F N (jetAct q F R S N X A) (jetAct q F R S N X B) := by
  refine (jet_const_mul q F R S N X _ hq).eqSymm.eqTrans ?_
  refine (jet_mul_add q F R S N (jetConst q F N X) A B hq).eqTrans ?_
  exact jet_add_congr q F N (jet_const_mul q F R S N X A hq) (jet_const_mul q F R S N X B hq)

/-- Polynomial action commutes with polynomial negation. -/
theorem poly_act_neg_poly (q F R S N X A : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetAct q F R S N X (polyNeg q F N A) ≐ polyNeg q F N (jetAct q F R S N X A) := by
  refine (jet_const_mul q F R S N X _ hq).eqSymm.eqTrans ?_
  refine (poly_mul_neg_right q F R S N (jetConst q F N X) A hq hF).eqTrans ?_
  exact poly_neg_congr q F N (jet_const_mul q F R S N X A hq)

/-- Polynomial action distributes over polynomial subtraction. -/
theorem poly_act_sub_poly (q F R S N X A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetAct q F R S N X (polySub q F N A B) ≐
      polySub q F N (jetAct q F R S N X A) (jetAct q F R S N X B) :=
  (poly_act_add_poly q F R S N X A (polyNeg q F N B) hq).eqTrans
    (jet_add_congr q F N (.eqRefl _) (poly_act_neg_poly q F R S N X B hq hF))

/-- Polynomial action distributes over addition of coefficient scalars. -/
theorem poly_act_add_coeff (q F R S N x y A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffAdd q F x y) A ≐
      jetAdd q F N (jetAct q F R S N x A) (jetAct q F R S N y A) := by
  refine sequence_congr_bounded jetActBody jetAddBody _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetActData, subst_coeffAdd, subst_jetAddData]
  ipra_scope i sh Δ shifting [q, F, R, S, N, x, y, A]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact (add_mul_vec q' F' R' S' x' y' (entry A' i) hq).eqTrans
    (sum_congr q' F' (jet_act_at q' F' R' S' N' x' A' i hi).eqSymm
      (jet_act_at q' F' R' S' N' y' A' i hi).eqSymm)

/-- Multiplying on the right by an acted polynomial factors the action out. -/
theorem poly_act_mul_right (q F R S N A X B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetAct q F R S N X B) ≐
      jetAct q F R S N X (jetMul q F R S N A B) := by
  have pos := le_trans Common.one_le_two hq
  exact (jet_mul_comm q F R S N A _ pos hF).eqTrans
    ((jet_act_mul q F R S N X B A hq hF hR).eqTrans
      (jet_act_congr q F R S N (.eqRefl X) (jet_mul_comm q F R S N B A pos hF)))

/-- Acting by a scaled unit `p • 1` equals scalar multiplication `jetScale p`. -/
theorem poly_act_scale_unit [UnitalCoefficients] (q F R S N p A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffScale q F p (coeffUnit q F R S)) A ≐
      jetScale q F N p A := by
  refine sequence_congr_bounded jetActBody jetScaleBody _ _ _ ?_
  ipra_enter [_hi] with [hq, hF, hR] using
    [subst_jetActData, subst_coeffScale, subst_coeffUnit, subst_jetScaleData, pw]
  ipra_scope i sh Δ shifting [q, F, R, S, p, A]
  exact (jet_act_body q' F' R' S' (coeffScale q' F' p' (coeffUnit q' F' R' S')) A' i).eqTrans
    ((coeff_scale_eq_mul_scaled_unit q' F' R' S' p' (entry A' i) hq hF hR).eqSymm.eqTrans
      (jet_scale_body q' F' p' A' i).eqSymm)

/-- Body of `polyMonomial`: `c` (reduced) at degree `k` and `coeffZero` elsewhere. -/
def polyMonomialBody : PTm 2 :=
  let qF := fstT (var 1)
  let kc := sndT (var 1)
  coeffScale (fstT qF) (sndT qF) (eqb (var 0) (fstT kc)) (sndT kc)

/-- Monomial polynomial `c · T^k` in `R[T]/(T^N)`. -/
def polyMonomial (q F N k c : PTm n) : PTm n :=
  sequence polyMonomialBody N (pairT (pairT q F) (pairT k c))
omit [Coefficients] in
ipra_subst polyMonomial [subst_sequence]

theorem poly_monomial_at (q F N k c i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (polyMonomial q F N k c) i ≐ coeffScale q F (eqb i k) c := by
  refine (sequence_decode polyMonomialBody hi).eqTrans ?_
  ipra_eval [polyMonomialBody, subst_coeffScale, subst_eqb]

theorem poly_monomial_hit (q F N k c : PTm n) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] entry (polyMonomial q F N k c) k ≐ coeffScale q F one c :=
  (poly_monomial_at q F N k c k hk).eqTrans
    (coeff_scale_congr_scalar q F c (eqb_of_eq (.eqRefl k)))

theorem poly_monomial_miss [ModularCoefficients] (q F N k c i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i N) (hne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] entry (polyMonomial q F N k c) i ≐ coeffZero q F :=
  (poly_monomial_at q F N k c i hi).eqTrans
    ((coeff_scale_congr_scalar q F c (eqb_of_ne hne)).eqTrans (coeff_scale_zero q F c hq))

theorem poly_monomial_red (q F N k c : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (polyMonomial q F N k c) ≐ polyMonomial q F N k c := by
  refine sequence_congr_bounded jetScaleBody polyMonomialBody _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetScaleData, subst_polyMonomial]
  ipra_scope i sh Δ shifting [q, F, N, k, c]
  refine (jet_scale_body q' F' one (polyMonomial q' F' N' k' c') i).eqTrans ?_
  refine (scalar_right_congr q' F' one (poly_monomial_at q' F' N' k' c' i hi)).eqTrans ?_
  exact (coeff_scale_one_scale q' F' (eqb i k') c' hq).eqTrans
    ((poly_monomial_at q' F' N' k' c' i hi).eqSymm.eqTrans
      (sequence_decode polyMonomialBody hi))

theorem poly_monomial_congr (q F N : PTm n) {k k' c c' : PTm n}
    (hk : Γ ⊢[PRAAx] k ≐ k') (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] polyMonomial q F N k c ≐ polyMonomial q F N k' c' := by
  ipra_rw [hk, hc] using [subst_polyMonomial]

/-- Body of `polyTrunc`: keeps reduced entries with `i < d`, sets `i ≥ d` to zero. -/
def polyTruncBody : PTm 2 :=
  let qF := fstT (var 1)
  let dA := sndT (var 1)
  coeffScale (fstT qF) (sndT qF) (sg (monus (fstT dA) (var 0))) (entry (sndT dA) (var 0))

/-- Truncate polynomial `A` to coefficients `< d` (in `R[T]/(T^N)`). -/
def polyTrunc (q F N A d : PTm n) : PTm n :=
  sequence polyTruncBody N (pairT (pairT q F) (pairT d A))
omit [Coefficients] in
ipra_subst polyTrunc [subst_sequence]

theorem poly_trunc_at (q F N A d i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (polyTrunc q F N A d) i ≐ coeffScale q F (sg (monus d i)) (entry A i) := by
  refine (sequence_decode polyTruncBody hi).eqTrans ?_
  ipra_eval [polyTruncBody, subst_coeffScale, subst_entry]

theorem poly_trunc_low (q F N A d i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hd : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (polyTrunc q F N A d) i ≐ coeffScale q F one (entry A i) :=
  (poly_trunc_at q F N A d i hi).eqTrans
    (coeff_scale_congr_scalar q F (entry A i) (sg_lt hd))

theorem poly_trunc_high [ModularCoefficients] (q F N A d i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i N) (hd : Γ ⊢[PRAAx] le d i) :
    Γ ⊢[PRAAx] entry (polyTrunc q F N A d) i ≐ coeffZero q F :=
  (poly_trunc_at q F N A d i hi).eqTrans
    ((coeff_scale_congr_scalar q F (entry A i) (sg_le hd)).eqTrans
      (coeff_scale_zero q F (entry A i) hq))

theorem poly_trunc_red (q F N A d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (polyTrunc q F N A d) ≐ polyTrunc q F N A d := by
  refine sequence_congr_bounded jetScaleBody polyTruncBody _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetScaleData, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, N, A, d]
  exact (jet_scale_body q' F' one (polyTrunc q' F' N' A' d') i).eqTrans
    ((scalar_right_congr q' F' one (poly_trunc_at q' F' N' A' d' i hi)).eqTrans
      ((coeff_scale_one_scale q' F' (sg (monus d' i)) (entry A' i) hq).eqTrans
        ((poly_trunc_at q' F' N' A' d' i hi).eqSymm.eqTrans
          (sequence_decode polyTruncBody hi))))

theorem poly_trunc_idemp [ModularCoefficients] (q F N A d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyTrunc q F N A d) d ≐ polyTrunc q F N A d := by
  refine poly_eq_of_entries q F N _ _ (poly_trunc_red q F N _ d hq) (poly_trunc_red q F N A d hq) ?_
  ipra_enter [hi] with [hq] using [subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, N, A, d]
  ipra_cases (lt_or_le i d') as [hlo, hhi] with [hq, hi]
  · exact (poly_trunc_low q' F' N' (polyTrunc q' F' N' A' d') d' i hi hlo).eqTrans
      ((scalar_right_congr q' F' one (poly_trunc_low q' F' N' A' d' i hi hlo)).eqTrans
        ((coeff_scale_one_scale q' F' one (entry A' i) hq).eqTrans
          (poly_trunc_low q' F' N' A' d' i hi hlo).eqSymm))
  · exact (poly_trunc_high q' F' N' (polyTrunc q' F' N' A' d') d' i hq hi hhi).eqTrans
      (poly_trunc_high q' F' N' A' d' i hq hi hhi).eqSymm

theorem poly_trunc_congr (q F N : PTm n) {A A' d d' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] polyTrunc q F N A d ≐ polyTrunc q F N A' d' := by
  ipra_rw [hA, hd] using [subst_polyTrunc]

/-- Degree-`< d` predicate inside `R[T]/(T^N)`. -/
def polyDegLt (q F N A d : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift d) (var 0) ⟶
    entry (Syn.shift A) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst polyDegLt [subst_entry, subst_coeffZero, Syn.subst_shift, Syn.shift_subst]

/-- Fixed by `polyTrunc` implies `1`-reduced. -/
theorem poly_red_of_trunc (q F N A d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ht : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A) :
    Γ ⊢[PRAAx] jetScale q F N one A ≐ A :=
  (jet_scale_congr q F N (.eqRefl one) ht.eqSymm).eqTrans
    ((poly_trunc_red q F N A d hq).eqTrans ht)

/-- Fixed by `polyTrunc A d` implies zero at every `d ≤ i < N`. -/
theorem poly_entry_zero_of_trunc [ModularCoefficients] (q F N A d i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ht : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A)
    (hi : Γ ⊢[PRAAx] lt i N) (hd : Γ ⊢[PRAAx] le d i) :
    Γ ⊢[PRAAx] entry A i ≐ coeffZero q F :=
  (entry_congr ht.eqSymm (.eqRefl i)).eqTrans (poly_trunc_high q F N A d i hq hi hd)

theorem poly_deg_lt_of_trunc [ModularCoefficients] (q F N A d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ht : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A) :
    Γ ⊢[PRAAx] polyDegLt q F N A d := by
  unfold polyDegLt
  ipra_enter [hi, hd] with [hq, ht] using [subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, N, A, d]
  exact poly_entry_zero_of_trunc q' F' N' A' d' i hq ht hi hd

theorem poly_trunc_of_red_deg [ModularCoefficients] (q F N A d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hred : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hdeg : Γ ⊢[PRAAx] polyDegLt q F N A d) :
    Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A := by
  refine poly_eq_of_entries q F N _ _ (poly_trunc_red q F N A d hq) hred ?_
  ipra_enter [hi] with [hq, hred, hdeg] using [subst_polyTrunc, subst_polyDegLt]
  ipra_scope i sh Δ shifting [q, F, N, A, d]
  ipra_cases (lt_or_le i d') as [hlo, hhi] with [hq, hred, hdeg, hi]
  · exact (poly_trunc_low q' F' N' A' d' i hi hlo).eqTrans (polyRed_at q' F' N' A' i hred hi)
  · ipra_specialize hdeg at i as hdeg_at with [hi, hhi] using [polyDegLt, subst_entry, subst_coeffZero]
    exact (poly_trunc_high q' F' N' A' d' i hq hi hhi).eqTrans hdeg_at.eqSymm

/-- Quantifier-free monicity predicate: `d < N`, `deg G ≤ d`, and `G_d = 1`. -/
def polyMonic (q F R S N G d : PTm n) : Fm PTm n :=
  lt d N ⋏ (polyTrunc q F N G (succ d) ≐ G) ⋏ (entry G d ≐ coeffUnit q F R S)
omit [Coefficients] in
ipra_subst polyMonic [subst_polyTrunc, subst_entry, subst_coeffUnit]

theorem poly_monic_congr (q F R S N d : PTm n) {G G' : PTm n}
    (h : Γ ⊢[PRAAx] G ≐ G') (hm : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMonic q F R S N G' d := by
  ipra_rw [h] at hm using [subst_polyMonic]
  exact hm

/-- Monotonicity of truncation bounds: `a ≤ b` and `polyTrunc A a ≐ A` implies `polyTrunc A b ≐ A`. -/
theorem poly_trunc_mono [ModularCoefficients] (q F N A a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A a ≐ A) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] polyTrunc q F N A b ≐ A := by
  refine poly_trunc_of_red_deg q F N A b hq (poly_red_of_trunc q F N A a hq hA) ?_
  unfold polyDegLt
  ipra_enter [hi, hb] with [hq, hA, hab] using [subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, N, A, a, b]
  exact poly_entry_zero_of_trunc q' F' N' A' a' i hq hA hi (le_trans hab hb)

theorem poly_trunc_zero [ModularCoefficients] (q F N d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetZero q F N) d ≐ jetZero q F N := by
  refine poly_trunc_of_red_deg q F N _ d hq (poly_zero_red q F N) ?_
  unfold polyDegLt
  ipra_enter [hi, _hd] using [subst_jetZero, subst_coeffZero]
  exact jet_zero_at _ _ _ _ hi

theorem poly_trunc_unit [ModularCoefficients] (q F R S N d : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetUnit q F R S N) d ≐ jetUnit q F R S N := by
  have pos := le_trans Common.one_le_two hq
  refine poly_trunc_of_red_deg q F N _ d pos (jet_unit_one q F R S N hq hF hR) ?_
  unfold polyDegLt
  ipra_enter [hi, hdi] with [hd] using [subst_jetUnit, subst_constantData, subst_coeffZero]
  have h1i := Common.pos_of_one_le (le_trans hd hdi)
  refine (entry_congr (.eqRefl _) h1i).eqTrans ?_
  exact (sequence_decode constantBody (lt_congr h1i (.eqRefl _) hi)).eqTrans (constant_succ _ _ _ _)
theorem poly_const_red (q F N X : PTm n) (_hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] coeffScale q F one X ≐ X) :
    Γ ⊢[PRAAx] jetScale q F N one (jetConst q F N X) ≐ jetConst q F N X := by
  refine sequence_congr_bounded jetScaleBody constantBody _ _ _ ?_
  ipra_enter [hi] with [hX] using [subst_jetScaleData, subst_jetConst, subst_constantData]
  ipra_scope i sh Δ shifting [q, F, N, X]
  refine (jet_scale_body _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ (sequence_decode constantBody hi)).eqTrans ?_
  ipra_cases (zero_or_succ i) as [hz, hs] with [hX, hi]
  · exact (scalar_right_congr q' F' one
        ((congrInst2 constantBody hz (.eqRefl _)).eqTrans (constant_zero q' F' X'))).eqTrans
      (hX.eqTrans ((constant_zero q' F' X').eqSymm.eqTrans
        (congrInst2 constantBody hz.eqSymm (.eqRefl _))))
  · exact (scalar_right_congr q' F' one
        ((congrInst2 constantBody hs (.eqRefl _)).eqTrans (constant_succ q' F' X' (pred i)))).eqTrans
      ((scalar_zero_vec q' F' one).eqTrans ((constant_succ q' F' X' (pred i)).eqSymm.eqTrans
        (congrInst2 constantBody hs.eqSymm (.eqRefl _))))

theorem poly_trunc_const [ModularCoefficients] (q F N X d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] coeffScale q F one X ≐ X) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetConst q F N X) d ≐ jetConst q F N X := by
  refine poly_trunc_of_red_deg q F N _ d hq (poly_const_red q F N X hq hX) ?_
  unfold polyDegLt
  ipra_enter [hi, hdi] with [hd] using [subst_jetConst, subst_constantData, subst_coeffZero]
  have h1i := Common.pos_of_one_le (le_trans hd hdi)
  refine (entry_congr (.eqRefl _) h1i).eqTrans ?_
  exact (sequence_decode constantBody (lt_congr h1i (.eqRefl _) hi)).eqTrans (constant_succ _ _ _ _)

theorem poly_trunc_monomial [ModularCoefficients] (q F N k c d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hkd : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyMonomial q F N k c) d ≐ polyMonomial q F N k c := by
  refine poly_trunc_of_red_deg q F N _ d hq (poly_monomial_red q F N k c hq) ?_
  unfold polyDegLt
  ipra_enter [hi, hdi] with [hq, hkd] using [subst_polyMonomial, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, N, k, c, d]
  have hki : Δ ⊢[PRAAx] lt k' i := lt_of_lt_of_le hkd hdi
  exact poly_monomial_miss q' F' N' k' c' i hq hi (Order.ne_symm (Common.ne_of_lt hki))

theorem poly_trunc_add [ModularCoefficients] (q F N A B d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B d ≐ B) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetAdd q F N A B) d ≐ jetAdd q F N A B := by
  have hred := poly_add_red q F N A B hq
    (poly_red_of_trunc q F N A d hq hA) (poly_red_of_trunc q F N B d hq hB)
  refine poly_trunc_of_red_deg q F N _ d hq hred ?_
  unfold polyDegLt
  ipra_enter [hi, hd] with [hq, hA, hB] using [subst_jetAdd, subst_polyTrunc, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, N, A, B, d]
  exact (jet_add_at q' F' N' A' B' i hi).eqTrans
    ((sum_congr q' F'
        (poly_entry_zero_of_trunc q' F' N' A' d' i hq hA hi hd)
        (poly_entry_zero_of_trunc q' F' N' B' d' i hq hB hi hd)).eqTrans
      (empty_add_empty q' F'))

theorem poly_trunc_scale [ModularCoefficients] (q F N c A d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetScale q F N c A) d ≐ jetScale q F N c A := by
  refine poly_trunc_of_red_deg q F N _ d hq (poly_scale_red q F N c A hq) ?_
  unfold polyDegLt
  ipra_enter [hi, hd] with [hq, hA] using [subst_jetScale, subst_polyTrunc, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, N, c, A, d]
  exact (jet_scale_at q' F' N' c' A' i hi).eqTrans
    ((scalar_right_congr q' F' c'
        (poly_entry_zero_of_trunc q' F' N' A' d' i hq hA hi hd)).eqTrans
      (scalar_zero_vec q' F' c'))

theorem poly_trunc_neg [ModularCoefficients] (q F N A d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyNeg q F N A) d ≐ polyNeg q F N A :=
  poly_trunc_scale q F N (pred q) A d hq hA

theorem poly_trunc_sub [ModularCoefficients] (q F N A B d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B d ≐ B) :
    Γ ⊢[PRAAx] polyTrunc q F N (polySub q F N A B) d ≐ polySub q F N A B :=
  poly_trunc_add q F N A (polyNeg q F N B) d hq hA (poly_trunc_neg q F N B d hq hB)

theorem poly_trunc_act [ModularCoefficients] (q F R S N X A d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N X A) d ≐ jetAct q F R S N X A := by
  refine poly_trunc_of_red_deg q F N _ d hq (poly_act_red q F R S N X A hq) ?_
  unfold polyDegLt
  ipra_enter [hi, hd] with [hq, hA] using [subst_jetAct, subst_polyTrunc, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, R, S, N, X, A, d]
  exact (jet_act_at q' F' R' S' N' X' A' i hi).eqTrans
    ((mul_pair_congr q' F' R' S' (.eqRefl X')
        (poly_entry_zero_of_trunc q' F' N' A' d' i hq hA hi hd)).eqTrans
      (empty_product q' F' R' S' X'))

theorem poly_zero_of_trunc_zero [ModularCoefficients] (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A zero ≐ A) :
    Γ ⊢[PRAAx] A ≐ jetZero q F N := by
  refine poly_eq_of_entries q F N A (jetZero q F N)
    (poly_red_of_trunc q F N A zero hq hA) (poly_zero_red q F N) ?_
  ipra_enter [hi] with [hq, hA] using [subst_polyTrunc, subst_jetZero]
  exact (poly_entry_zero_of_trunc _ _ _ _ zero _ hq hA hi (zero_le _)).eqTrans
    (jet_zero_at _ _ _ _ hi).eqSymm

theorem poly_trunc_pred_of_entry_zero [ModularCoefficients] (q F N A k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ k) ≐ A)
    (_hk : Γ ⊢[PRAAx] lt k N) (hz : Γ ⊢[PRAAx] entry A k ≐ coeffZero q F) :
    Γ ⊢[PRAAx] polyTrunc q F N A k ≐ A := by
  refine poly_trunc_of_red_deg q F N A k hq (poly_red_of_trunc q F N A (succ k) hq hA) ?_
  unfold polyDegLt
  ipra_enter [hi, hki] with [hq, hA, hz] using [subst_polyTrunc, subst_entry, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, N, A, k]
  ipra_cases (lt_or_eq_of_le hki) as [hlt, heq] with [hq, hA, hz, hi]
  · exact poly_entry_zero_of_trunc q' F' N' A' (succ k') i hq hA hi hlt
  · exact (entry_congr (.eqRefl A') heq.eqSymm).eqTrans hz

theorem poly_act_trunc_of_trunc [ModularCoefficients] (q F R S N z A d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N z A) d ≐ jetAct q F R S N z A) :
    Γ ⊢[PRAAx] jetAct q F R S N z (polyTrunc q F N A d) ≐ jetAct q F R S N z A := by
  refine poly_eq_of_entries q F N _ _ (poly_act_red q F R S N z _ hq)
    (poly_red_of_trunc q F N _ d hq h) ?_
  ipra_enter [hi] with [hq, hF, h] using [subst_jetAct, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, R, S, N, z, A, d]
  ipra_cases (lt_or_le i d') as [hlo, hhi] with [hq, hF, h, hi]
  · exact (jet_act_at q' F' R' S' N' z' (polyTrunc q' F' N' A' d') i hi).eqTrans
      ((mul_pair_congr q' F' R' S' (.eqRefl z') (poly_trunc_low q' F' N' A' d' i hi hlo)).eqTrans
        ((coeff_scalar_right q' F' R' S' one z' (entry A' i) hq hF).eqTrans
          ((one_product q' F' R' S' z' (entry A' i) hq).eqTrans
            (jet_act_at q' F' R' S' N' z' A' i hi).eqSymm)))
  · exact (jet_act_at q' F' R' S' N' z' (polyTrunc q' F' N' A' d') i hi).eqTrans
      ((mul_pair_congr q' F' R' S' (.eqRefl z')
          (poly_trunc_high q' F' N' A' d' i hq hi hhi)).eqTrans
        ((empty_product q' F' R' S' z').eqTrans
          (poly_entry_zero_of_trunc q' F' N' (jetAct q' F' R' S' N' z' A') d' i hq h hi hhi).eqSymm))
theorem poly_split_top [ModularCoefficients] (q F N A k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ k) ≐ A) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] A ≐ jetAdd q F N (polyTrunc q F N A k) (polyMonomial q F N k (entry A k)) := by
  have hredA := poly_red_of_trunc q F N A (succ k) hq hA
  have hredRHS := poly_add_red q F N (polyTrunc q F N A k) (polyMonomial q F N k (entry A k)) hq
    (poly_trunc_red q F N A k hq) (poly_monomial_red q F N k (entry A k) hq)
  refine poly_eq_of_entries q F N A _ hredA hredRHS ?_
  ipra_enter [hi] with [hq, hA, hk, hredA] using
    [subst_jetAdd, subst_polyTrunc, subst_polyMonomial, subst_entry]
  ipra_scope i sh Δ shifting [q, F, N, A, k]
  refine Prf.eqTrans ?_ (jet_add_at q' F' N' (polyTrunc q' F' N' A' k')
    (polyMonomial q' F' N' k' (entry A' k')) i hi).eqSymm
  ipra_cases (lt_or_le i k') as [hlo, hhi] with [hq, hA, hk, hredA, hi]
  · have htl := poly_trunc_low q' F' N' A' k' i hi hlo
    have hmm := poly_monomial_miss q' F' N' k' (entry A' k') i hq hi (Common.ne_of_lt hlo)
    have hAi := polyRed_at q' F' N' A' i hredA hi
    exact hAi.eqSymm.eqTrans
      ((coeff_add_zero_of_red q' F' _ hq (coeff_scale_one_scale q' F' one (entry A' i) hq)).eqSymm.eqTrans
        (sum_congr q' F' htl.eqSymm hmm.eqSymm))
  · ipra_cases (lt_or_eq_of_le hhi) as [hgt, heq] with [hq, hA, hk, hredA, hi, hhi]
    · have hA0 := poly_entry_zero_of_trunc q' F' N' A' (succ k') i hq hA hi hgt
      have hth := poly_trunc_high q' F' N' A' k' i hq hi hhi
      have hmm := poly_monomial_miss q' F' N' k' (entry A' k') i hq hi
        (Order.ne_symm (Common.ne_of_lt hgt))
      exact hA0.eqTrans ((empty_add_empty q' F').eqSymm.eqTrans (sum_congr q' F' hth.eqSymm hmm.eqSymm))
    · have hth := poly_trunc_high q' F' N' A' k' i hq hi hhi
      have hAk := polyRed_at q' F' N' A' k' hredA hk
      have hmh : _ ⊢[PRAAx] entry (polyMonomial q' F' N' k' (entry A' k')) i ≐
          coeffScale q' F' one (entry A' k') :=
        (entry_congr (.eqRefl _) heq.eqSymm).eqTrans (poly_monomial_hit q' F' N' k' (entry A' k') hk)
      have hAik : _ ⊢[PRAAx] entry A' i ≐ entry A' k' := entry_congr (.eqRefl A') heq.eqSymm
      exact hAik.eqTrans (hAk.eqSymm.eqTrans
        ((coeff_zero_add_of_red q' F' _ hq (coeff_scale_one_scale q' F' one (entry A' k') hq)).eqSymm.eqTrans
          (sum_congr q' F' hth.eqSymm hmh.eqSymm)))

private def mulTruncInner (b cut i : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶ lt (Syn.shift i + var 0) (Syn.shift cut))
omit [Coefficients] in
ipra_subst mulTruncInner [Syn.subst_shift, Syn.shift_subst]

private def mulTruncImp (a b cut : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift a) ⟶ mulTruncInner (Syn.shift b) (Syn.shift cut) (var 0))
omit [Coefficients] in
ipra_subst mulTruncImp [subst_mulTruncInner, Syn.subst_shift, Syn.shift_subst]

/-- General product truncation helper: if `i < a` and `j < b` always satisfy `i + j < cut`, then
`polyTrunc (A * B) cut ≐ A * B`. -/
theorem poly_mul_trunc_of_imp [ModularCoefficients] (q F R S N A B a b cut : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A a ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B b ≐ B)
    (himp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift a) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift b)) ⟶
        lt (var 1 + var 0) (Syn.shift (Syn.shift cut))))) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N A B) cut ≐ jetMul q F R S N A B := by
  change Γ ⊢[PRAAx] mulTruncImp a b cut at himp
  refine poly_trunc_of_red_deg q F N _ cut hq (poly_mul_red q F R S N A B hq) ?_
  unfold polyDegLt
  ipra_enter [hm, hcut] with [hq, hA, hB, himp] using
    [subst_jetMul, subst_polyTrunc, subst_coeffZero, subst_mulTruncImp]
  ipra_scope m sh Δ shifting [q, F, R, S, N, A, B, a, b, cut]
  refine (jet_mul_at q' F' R' S' N' A' B' m hm).eqTrans ?_
  unfold cauchy
  refine fold_zero _ _ _ _ _ ?_
  ipra_enter [hi] with [hq, hA, hB, himp, hm, hcut] using [subst_crossData, subst_mulTruncImp]
  ipra_scope i sh1 Δ1 shifting [q', F', R', S', N', A', B', a', b', cut', m]
  refine (cross_at jetEntry jetEntry q'' F'' R'' S'' A'' B'' m' i).eqTrans ?_
  refine (mul_pair_congr q'' F'' R'' S'' (jet_entry _ _) (jet_entry _ _)).eqTrans ?_
  have hiN : Δ1 ⊢[PRAAx] lt i N'' := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have him : Δ1 ⊢[PRAAx] le i m' := Common.le_of_lt_succ hi
  have hjN : Δ1 ⊢[PRAAx] lt (monus m' i) N'' := lt_of_le_of_lt (Common.monus_le_self m' i) hm
  ipra_cases (lt_or_le i a'') as [hia, hai] with [hq, hA, hB, himp, hm, hcut, hiN, him, hjN]
  · ipra_cases (lt_or_le (monus m' i) b'') as [hjb, hbj] with [hq, hA, hB, himp, hcut, him, hia, hjN]
    · ipra_specialize himp at i as h1 with [hia] using [mulTruncImp, subst_mulTruncInner]
      ipra_specialize h1 at (monus m' i) as hlt_sum with [hjb] using [mulTruncInner]
      exact le_lt_absurd _ hcut
        (lt_congr (eq_add_of_le him).eqSymm (.eqRefl cut'') hlt_sum)
    · exact (mul_pair_congr q'' F'' R'' S'' (.eqRefl _)
        (poly_entry_zero_of_trunc q'' F'' N'' B'' b'' (monus m' i) hq hB hjN hbj)).eqTrans
        (empty_product q'' F'' R'' S'' _)
  · exact (mul_pair_congr q'' F'' R'' S''
        (poly_entry_zero_of_trunc q'' F'' N'' A'' a'' i hq hA hiN hai) (.eqRefl _)).eqTrans
      (empty_left_product q'' F'' R'' S'' _)

theorem poly_trunc_mul [ModularCoefficients] (q F R S N A B a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A a ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B b ≐ B) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N A B) (a + b) ≐ jetMul q F R S N A B := by
  refine poly_mul_trunc_of_imp q F R S N A B a b (a + b) hq hA hB ?_
  ipra_enter [hi]
  ipra_scope i sh0 Δ0 shifting [a, b]
  ipra_enter [hj] with [hi]
  ipra_scope j sh1 Δ1 shifting [a', b', i]
  have h1 : Δ1 ⊢[PRAAx] le (succ i' + j) (succ i' + succ j) :=
    add_le_add_left (succ i') (le_succ_self j)
  exact le_congr (succ_add i' j) (.eqRefl _)
    (le_trans h1 (Common.add_le_add hi hj))

theorem poly_trunc_mul_succ_right [ModularCoefficients] (q F R S N A B a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A a ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B (succ b) ≐ B) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N A B) (a + b) ≐ jetMul q F R S N A B := by
  refine poly_mul_trunc_of_imp q F R S N A B a (succ b) (a + b) hq hA hB ?_
  ipra_enter [hi]
  ipra_scope i sh0 Δ0 shifting [a, b]
  ipra_enter [hj] with [hi]
  ipra_scope j sh1 Δ1 shifting [a', b', i]
  exact le_congr (succ_add i' j) (.eqRefl _)
    (Common.add_le_add hi (Common.le_of_lt_succ hj))

theorem poly_trunc_mul_succ_left [ModularCoefficients] (q F R S N A B a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ a) ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B b ≐ B) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N A B) (a + b) ≐ jetMul q F R S N A B := by
  refine poly_mul_trunc_of_imp q F R S N A B (succ a) b (a + b) hq hA hB ?_
  ipra_enter [hi]
  ipra_scope i sh0 Δ0 shifting [a, b]
  ipra_enter [hj] with [hi]
  ipra_scope j sh1 Δ1 shifting [a', b', i]
  exact le_congr (add_succ i' j) (.eqRefl _)
    (Common.add_le_add (Common.le_of_lt_succ hi) hj)

theorem poly_trunc_mul_succ_both [ModularCoefficients] (q F R S N A B a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ a) ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B (succ b) ≐ B) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N A B) (succ (a + b)) ≐ jetMul q F R S N A B := by
  refine poly_mul_trunc_of_imp q F R S N A B (succ a) (succ b) (succ (a + b)) hq hA hB ?_
  ipra_enter [hi]
  ipra_scope i sh0 Δ0 shifting [a, b]
  ipra_enter [hj] with [hi]
  ipra_scope j sh1 Δ1 shifting [a', b', i]
  exact Common.lt_succ_of_le (Common.add_le_add (Common.le_of_lt_succ hi) (Common.le_of_lt_succ hj))

theorem poly_monomial_mul_low [ModularCoefficients] (q F R S N k c B m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] lt m N) (hlt : Γ ⊢[PRAAx] lt m k) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N (polyMonomial q F N k c) B) m ≐ coeffZero q F := by
  refine (jet_mul_at q F R S N (polyMonomial q F N k c) B m hm).eqTrans ?_
  unfold cauchy
  refine fold_zero _ _ _ _ _ ?_
  ipra_enter [hi] with [hq, hm, hlt] using [subst_crossData, subst_polyMonomial]
  ipra_scope i sh Δ shifting [q, F, R, S, N, k, c, B, m]
  have hiN : Δ ⊢[PRAAx] lt i N' := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have hik : Δ ⊢[PRAAx] lt i k' := lt_of_le_of_lt (Common.le_of_lt_succ hi) hlt
  refine (cross_at jetEntry jetEntry q' F' R' S' (polyMonomial q' F' N' k' c') B' m' i).eqTrans ?_
  refine (mul_pair_congr q' F' R' S'
      ((jet_entry _ _).eqTrans (poly_monomial_miss q' F' N' k' c' i hq hiN (Common.ne_of_lt hik)))
      (.eqRefl _)).eqTrans ?_
  exact empty_left_product q' F' R' S' _

theorem poly_monomial_mul_at [ModularCoefficients] (q F R S N k c B m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] lt m N) (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N (polyMonomial q F N k c) B) m ≐
      coeffMul q F R S c (entry B (monus m k)) := by
  refine (jet_mul_at q F R S N (polyMonomial q F N k c) B m hm).eqTrans ?_
  unfold cauchy
  have hkm : Γ ⊢[PRAAx] lt k (succ m) := Common.lt_succ_of_le hk
  have hkN : Γ ⊢[PRAAx] lt k N := lt_of_le_of_lt hk hm
  have hred : Γ ⊢[PRAAx] coeffScale q F one (inst2 (crossBody jetEntry jetEntry) k
      (crossData q F R S (polyMonomial q F N k c) B m)) ≐
      inst2 (crossBody jetEntry jetEntry) k (crossData q F R S (polyMonomial q F N k c) B m) :=
    (scalar_right_congr q F one (cross_at _ _ _ _ _ _ _ _ _ _)).eqTrans
      ((one_product _ _ _ _ _ _ hq).eqTrans (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  have hsingle := coeff_sum_single_hit (crossBody jetEntry jetEntry) q F (succ m) k
    (crossData q F R S (polyMonomial q F N k c) B m) hq hkm hred ?_
  · refine hsingle.eqTrans ((cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
    refine (mul_pair_congr q F R S
        ((jet_entry _ _).eqTrans (poly_monomial_hit q F N k c hkN)) (jet_entry _ _)).eqTrans ?_
    exact (coeff_scalar_left q F R S one c _ hq).eqTrans (one_product q F R S c _ hq)
  · ipra_enter [hi, hne] with [hq, hm] using [subst_crossData, subst_polyMonomial, subst_coeffZero]
    ipra_scope i sh Δ shifting [q, F, R, S, N, k, c, B, m]
    have hiN : Δ ⊢[PRAAx] lt i N' := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
    exact (cross_at jetEntry jetEntry q' F' R' S' (polyMonomial q' F' N' k' c') B' m' i).eqTrans
      ((mul_pair_congr q' F' R' S'
          ((jet_entry _ _).eqTrans (poly_monomial_miss q' F' N' k' c' i hq hiN hne))
          (.eqRefl _)).eqTrans
        (empty_left_product q' F' R' S' _))

/-- Leading coefficient of `Q * G` at degree `k + d` equals `Q_k` when `G` is monic of degree
`d` and `polyTrunc Q (succ k) ≐ Q`. -/
theorem poly_mul_leading_at [ModularCoefficients] [UnitalCoefficients] (q F R S N Q G k d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hQ : Γ ⊢[PRAAx] polyTrunc q F N Q (succ k) ≐ Q)
    (hkd : Γ ⊢[PRAAx] lt (k + d) N) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N Q G) (k + d) ≐ entry Q k := by
  have pos := le_trans Common.one_le_two hq
  have hkN : Γ ⊢[PRAAx] lt k N := lt_of_le_of_lt (le_add_right k d) hkd
  have hQred := polyRed_at q F N Q k (poly_red_of_trunc q F N Q (succ k) pos hQ) hkN
  refine (jet_mul_at q F R S N Q G (k + d) hkd).eqTrans ?_
  unfold cauchy
  have hks : Γ ⊢[PRAAx] lt k (succ (k + d)) := Common.lt_succ_of_le (le_add_right k d)
  have hred : Γ ⊢[PRAAx] coeffScale q F one (inst2 (crossBody jetEntry jetEntry) k
      (crossData q F R S Q G (k + d))) ≐
      inst2 (crossBody jetEntry jetEntry) k (crossData q F R S Q G (k + d)) :=
    (scalar_right_congr q F one (cross_at _ _ _ _ _ _ _ _ _ _)).eqTrans
      ((one_product _ _ _ _ _ _ pos).eqTrans (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  have hsingle := coeff_sum_single_hit (crossBody jetEntry jetEntry) q F (succ (k + d)) k
    (crossData q F R S Q G (k + d)) pos hks hred ?_
  · refine hsingle.eqTrans ((cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
    have hGd : Γ ⊢[PRAAx] entry G (monus (k + d) k) ≐ coeffUnit q F R S :=
      (entry_congr (.eqRefl G) (monus_add_cancel_right d k)).eqTrans hG.andE₂.andE₂
    exact (mul_pair_congr q F R S (jet_entry Q k) ((jet_entry G _).eqTrans hGd)).eqTrans
      ((coeff_mul_comm q F R S _ _ pos hF).eqTrans
        ((UnitalCoefficients.unit_action q F R S (entry Q k) hq hF hR).eqTrans hQred))
  · ipra_enter [hi, hne] with [pos, hG, hQ, hkd] using
      [subst_crossData, subst_polyMonic, subst_polyTrunc, subst_coeffZero]
    ipra_scope i sh Δ shifting [q, F, R, S, N, Q, G, k, d]
    have hiN : Δ ⊢[PRAAx] lt i N' := lt_of_le_of_lt (Common.le_of_lt_succ hi) hkd
    have hjN : Δ ⊢[PRAAx] lt (monus (k' + d') i) N' :=
      lt_of_le_of_lt (Common.monus_le_self _ _) hkd
    refine (cross_at jetEntry jetEntry q' F' R' S' Q' G' (k' + d') i).eqTrans ?_
    refine (mul_pair_congr q' F' R' S' (jet_entry _ _) (jet_entry _ _)).eqTrans ?_
    ipra_cases (lt_or_le k' i) as [hki, hik] with [pos, hG, hQ, hkd, hiN, hjN, hne]
    · exact (mul_pair_congr q' F' R' S'
          (poly_entry_zero_of_trunc q' F' N' Q' (succ k') i pos hQ hiN hki) (.eqRefl _)).eqTrans
        (empty_left_product q' F' R' S' _)
    · have hik_strict := Order.lt_of_le_of_ne hik hne
      have hsub_ge := by
        have hsum_k := eq_add_of_le hik_strict
        have hm := Common.monus_of_eq (a := k' + d') (b := i)
          (d := succ (monus k' (succ i) + d'))
          ((congrAdd hsum_k (.eqRefl d')).eqTrans (by ipra_ring))
        exact le_congr (.eqRefl _) hm.eqSymm
          (Common.succ_le_succ (le_congr (zero_add d') (.eqRefl _)
            (add_le_add_right d' (zero_le (monus k' (succ i))))))
      exact (mul_pair_congr q' F' R' S' (.eqRefl _)
          (poly_entry_zero_of_trunc q' F' N' G' (succ d') _ pos hG.andE₂.andE₁ hjN hsub_ge)).eqTrans
        (empty_product q' F' R' S' _)

/-- Uniqueness of division by a monic polynomial (zero form): `D * G + E = 0` with `deg D < k`,
`deg E < d`, `k + d ≤ N`, `polyMonic G d` forces `D = 0` and `E = 0`. -/
theorem poly_div_unique_zero [ModularCoefficients] [UnitalCoefficients] (q F R S N D G E k d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hD : Γ ⊢[PRAAx] polyTrunc q F N D k ≐ D)
    (hE : Γ ⊢[PRAAx] polyTrunc q F N E d ≐ E)
    (hkN : Γ ⊢[PRAAx] le (k + d) N)
    (heq : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N D G) E ≐ jetZero q F N) :
    Γ ⊢[PRAAx] D ≐ jetZero q F N ⋏ E ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have hD_ind : Γ ⊢[PRAAx]
      le (k + d) N ⟶ polyTrunc q F N D k ≐ D ⟶ D ≐ jetZero q F N := by
    ipra_induct k using [subst_polyTrunc, subst_jetZero]
    · refine .impI (.impI ?_)
      exact poly_zero_of_trunc_zero _ _ _ _ pos.wk.wk Prf.hyp0
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hE, heq] using
        [subst_polyMonic, subst_polyTrunc, subst_jetAdd, subst_jetMul, subst_jetZero, pw]
      ipra_scope k1 sh Δ shifting [q, F, R, S, N, D, G, E, d]
      refine .impI (.impI ?_)
      let Δ1 := (polyTrunc q' F' N' D' (succ k1) ≐ D') :: (le (succ k1 + d') N') :: Δ
      have hkd_lt : Δ1 ⊢[PRAAx] lt (k1 + d') N' :=
        le_congr (succ_add k1 d') (.eqRefl N') (Prf.hyp1 : Δ1 ⊢[PRAAx] le (succ k1 + d') N')
      have hk1d_le : Δ1 ⊢[PRAAx] le (k1 + d') N' := le_of_lt hkd_lt
      have hk1_lt : Δ1 ⊢[PRAAx] lt k1 N' := lt_of_le_of_lt (le_add_right k1 d') hkd_lt
      have hd_le : Δ1 ⊢[PRAAx] le d' (k1 + d') :=
        le_congr (zero_add d') (.eqRefl _) (add_le_add_right d' (zero_le k1))
      have hD_succ : Δ1 ⊢[PRAAx] polyTrunc q' F' N' D' (succ k1) ≐ D' := Prf.hyp0
      have hD_red : Δ1 ⊢[PRAAx] coeffScale q' F' one (entry D' k1) ≐ entry D' k1 :=
        polyRed_at q' F' N' D' k1 (poly_red_of_trunc q' F' N' D' (succ k1) pos.wk.wk hD_succ) hk1_lt
      have hE0 : Δ1 ⊢[PRAAx] entry E' (k1 + d') ≐ coeffZero q' F' :=
        poly_entry_zero_of_trunc q' F' N' E' d' (k1 + d') pos.wk.wk hE.wk.wk hkd_lt hd_le
      have hlead := poly_mul_leading_at q' F' R' S' N' D' G' k1 d'
        hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk hD_succ hkd_lt
      have hent_zero : Δ1 ⊢[PRAAx] entry D' k1 ≐ coeffZero q' F' :=
        (coeff_add_zero_of_red q' F' _ pos.wk.wk hD_red).eqSymm.eqTrans
          ((sum_congr q' F' hlead.eqSymm hE0.eqSymm).eqTrans
            ((jet_add_at q' F' N' _ E' (k1 + d') hkd_lt).eqSymm.eqTrans
              ((entry_congr heq.wk.wk (.eqRefl _)).eqTrans (jet_zero_at q' F' N' (k1 + d') hkd_lt))))
      have hD_k1 := poly_trunc_pred_of_entry_zero q' F' N' D' k1 pos.wk.wk hD_succ hk1_lt hent_zero
      exact (ih.wk.wk.impE hk1d_le).impE hD_k1
  have hD0 : Γ ⊢[PRAAx] D ≐ jetZero q F N := (hD_ind.impE hkN).impE hD
  have hE_red := poly_red_of_trunc q F N E d pos hE
  have hDG0 : Γ ⊢[PRAAx] jetMul q F R S N D G ≐ jetZero q F N :=
    (jet_mul_congr q F R S N hD0 (.eqRefl G)).eqTrans
      ((jet_mul_comm q F R S N (jetZero q F N) G pos hF).eqTrans (jet_mul_zero q F R S N G))
  have hE0 : Γ ⊢[PRAAx] E ≐ jetZero q F N :=
    (poly_zero_add q F N E pos hE_red).eqSymm.eqTrans
      ((jet_add_congr q F N hDG0.eqSymm (.eqRefl E)).eqTrans heq)
  exact .andI hD0 hE0

/-- Uniqueness of monic Euclidean division in `R[T]/(T^N)`. -/
theorem poly_div_unique [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G Q1 R1 Q2 R2 k d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hQ1 : Γ ⊢[PRAAx] polyTrunc q F N Q1 k ≐ Q1)
    (hQ2 : Γ ⊢[PRAAx] polyTrunc q F N Q2 k ≐ Q2)
    (hR1 : Γ ⊢[PRAAx] polyTrunc q F N R1 d ≐ R1)
    (hR2 : Γ ⊢[PRAAx] polyTrunc q F N R2 d ≐ R2)
    (hkN : Γ ⊢[PRAAx] le (k + d) N)
    (heq : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N Q1 G) R1 ≐
      jetAdd q F N (jetMul q F R S N Q2 G) R2) :
    Γ ⊢[PRAAx] Q1 ≐ Q2 ⋏ R1 ≐ R2 := by
  have pos := le_trans Common.one_le_two hq
  let D := polySub q F N Q1 Q2
  let E := polySub q F N R1 R2
  have hD := poly_trunc_sub q F N Q1 Q2 k pos hQ1 hQ2
  have hE := poly_trunc_sub q F N R1 R2 d pos hR1 hR2
  have hLHS : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N D G) E ≐ jetZero q F N := by
    have hmul : Γ ⊢[PRAAx] jetMul q F R S N D G ≐
        polySub q F N (jetMul q F R S N Q1 G) (jetMul q F R S N Q2 G) :=
      poly_mul_sub_left q F R S N Q1 Q2 G pos
    have hadd_sub : Γ ⊢[PRAAx] jetAdd q F N
        (polySub q F N (jetMul q F R S N Q1 G) (jetMul q F R S N Q2 G))
        (polySub q F N R1 R2) ≐
        polySub q F N (jetAdd q F N (jetMul q F R S N Q1 G) R1)
          (jetAdd q F N (jetMul q F R S N Q2 G) R2) := by
      -- Rearrange `(X - Y) + (Z - W) = (X + Z) - (Y + W)` via associativity and commutativity.
      let X := jetMul q F R S N Q1 G
      let Y := jetMul q F R S N Q2 G
      refine (jet_add_assoc q F N X (polyNeg q F N Y) (polySub q F N R1 R2) pos).eqTrans ?_
      refine (jet_add_congr q F N (.eqRefl X)
        ((jet_add_assoc q F N (polyNeg q F N Y) R1 (polyNeg q F N R2) pos).eqSymm.eqTrans
          ((jet_add_congr q F N (jet_add_comm q F N (polyNeg q F N Y) R1) (.eqRefl _)).eqTrans
            (jet_add_assoc q F N R1 (polyNeg q F N Y) (polyNeg q F N R2) pos)))).eqTrans ?_
      refine (jet_add_assoc q F N X R1 (jetAdd q F N (polyNeg q F N Y) (polyNeg q F N R2)) pos).eqSymm.eqTrans ?_
      exact jet_add_congr q F N (.eqRefl _)
        ((jet_add_comm q F N (polyNeg q F N Y) (polyNeg q F N R2)).eqTrans
          ((jet_add_comm q F N (polyNeg q F N R2) (polyNeg q F N Y)).eqTrans
            (poly_neg_add q F N Y R2 pos).eqSymm))
    have hsub_zero := poly_sub_self q F N (jetAdd q F N (jetMul q F R S N Q2 G) R2) pos
      (poly_add_red q F N _ _ pos (poly_mul_red q F R S N Q2 G pos) (poly_red_of_trunc q F N R2 d pos hR2))
    exact (jet_add_congr q F N hmul (.eqRefl E)).eqTrans
      (hadd_sub.eqTrans ((poly_sub_congr q F N heq (.eqRefl _)).eqTrans hsub_zero))
  have hz := poly_div_unique_zero q F R S N D G E k d hq hF hR hG hD hE hkN hLHS
  exact .andI
    (poly_eq_of_sub_zero q F N Q1 Q2 pos
      (poly_red_of_trunc q F N Q1 k pos hQ1) (poly_red_of_trunc q F N Q2 k pos hQ2) hz.andE₁)
    (poly_eq_of_sub_zero q F N R1 R2 pos
      (poly_red_of_trunc q F N R1 d pos hR1) (poly_red_of_trunc q F N R2 d pos hR2) hz.andE₂)

/-- Packed parameters for monic Euclidean division `polyDivPair`. -/
def polyDivData (q F R S N G d A s : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT N (pairT G d))) (pairT A s)
omit [Coefficients] in
ipra_subst polyDivData

/-- Quotient accumulator update for monic division at iteration `j` out of `s`. -/
def polyDivStepQ (q F N d s j Q R : PTm n) : PTm n :=
  let idx := monus s (succ j)
  jetAdd q F N Q (polyMonomial q F N idx (entry R (d + idx)))
omit [Coefficients] in
ipra_subst polyDivStepQ [subst_jetAdd, subst_polyMonomial, subst_entry, PTm.subst_monus]

/-- Remainder accumulator update for monic division at iteration `j` out of `s`. -/
def polyDivStepR (q F R S N G d s j R_acc : PTm n) : PTm n :=
  let idx := monus s (succ j)
  polySub q F N R_acc (jetMul q F R S N (polyMonomial q F N idx (entry R_acc (d + idx))) G)
omit [Coefficients] in
ipra_subst polyDivStepR [subst_polySub, subst_jetMul, subst_polyMonomial, subst_entry, PTm.subst_monus]

private def polyDivStart : PTm 1 :=
  let rN := fstT (var 0)
  let ring := fstT rN
  let qF := fstT ring
  let nGd := sndT rN
  let q := fstT qF
  let F := sndT qF
  let N := fstT nGd
  let A := fstT (sndT (var 0))
  pairT (jetZero q F N) (jetScale q F N one A)

private def polyDivStep : PTm 3 :=
  let rN := fstT (var 2)
  let ring := fstT rN
  let qF := fstT ring
  let rs := sndT ring
  let nGd := sndT rN
  let Gd := sndT nGd
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nGd
  let G := fstT Gd
  let d := sndT Gd
  let s := sndT (sndT (var 2))
  let Q_acc := fstT (var 1)
  let R_acc := sndT (var 1)
  pairT (polyDivStepQ q F N d s (var 0) Q_acc R_acc)
    (polyDivStepR q F R S N G d s (var 0) R_acc)

/-- `j`-th division pair `(Q_j, R_j)` for dividing `A` by monic `G` of degree `d` over `s` steps. -/
def polyDivPair (q F R S N G d A s j : PTm n) : PTm n :=
  ap2 (rec2 polyDivStart polyDivStep) j (polyDivData q F R S N G d A s)
omit [Coefficients] in
ipra_subst polyDivPair [subst_ap2, subst_polyDivData]

/-- Quotient of dividing `A` by monic `G` of degree `d` over `s` top-down steps. -/
def polyDivQ (q F R S N G d A s : PTm n) : PTm n := fstT (polyDivPair q F R S N G d A s s)
omit [Coefficients] in
ipra_subst polyDivQ [subst_polyDivPair]

/-- Remainder of dividing `A` by monic `G` of degree `d` over `s` top-down steps. -/
def polyDivR (q F R S N G d A s : PTm n) : PTm n := sndT (polyDivPair q F R S N G d A s s)
omit [Coefficients] in
ipra_subst polyDivR [subst_polyDivPair]

theorem polyDivPair_zero (q F R S N G d A s : PTm n) :
    Γ ⊢[PRAAx] polyDivPair q F R S N G d A s zero ≐ pairT (jetZero q F N) (jetScale q F N one A) := by
  refine (rec2_zero polyDivStart polyDivStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyDivStart (polyDivData q F R S N G d A s) ≐ _
  ipra_eval [inst1, polyDivStart, polyDivData, subst_jetZero, subst_jetScale]

theorem polyDivPair_succ (q F R S N G d A s j : PTm n) :
    Γ ⊢[PRAAx] polyDivPair q F R S N G d A s (succ j) ≐
      pairT (polyDivStepQ q F N d s j
          (fstT (polyDivPair q F R S N G d A s j)) (sndT (polyDivPair q F R S N G d A s j)))
        (polyDivStepR q F R S N G d s j (sndT (polyDivPair q F R S N G d A s j))) := by
  refine (rec2_succ polyDivStart polyDivStep j _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyDivStep j (polyDivPair q F R S N G d A s j)
      (polyDivData q F R S N G d A s) ≐ _
  ipra_eval [polyDivStep, polyDivData, subst_polyDivStepQ, subst_polyDivStepR]

theorem poly_div_congr (q F R S N d s : PTm n) {G G' A A' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] polyDivQ q F R S N G d A s ≐ polyDivQ q F R S N G' d A' s ⋏
      polyDivR q F R S N G d A s ≐ polyDivR q F R S N G' d A' s := by
  refine .andI ?_ ?_
  · ipra_rw [hG, hA] using [subst_polyDivQ]
  · ipra_rw [hG, hA] using [subst_polyDivR]

/-- Loop invariant for monic Euclidean division up to `t ≤ s`. -/
private theorem poly_div_invariant_at [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A s t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d + s) ≐ A)
    (hds : Γ ⊢[PRAAx] le (d + s) N)
    (ht : Γ ⊢[PRAAx] le t s) :
    let Qj := fstT (polyDivPair q F R S N G d A s t)
    let Rj := sndT (polyDivPair q F R S N G d A s t)
    Γ ⊢[PRAAx] polyTrunc q F N Qj s ≐ Qj ⋏
      polyTrunc q F N Rj (d + monus s t) ≐ Rj ⋏
      jetScale q F N one A ≐ jetAdd q F N (jetMul q F R S N Qj G) Rj := by
  have pos := le_trans Common.one_le_two hq
  have inv : Γ ⊢[PRAAx]
      le t s ⟶
      polyTrunc q F N (fstT (polyDivPair q F R S N G d A s t)) s ≐
        fstT (polyDivPair q F R S N G d A s t) ⋏
      polyTrunc q F N (sndT (polyDivPair q F R S N G d A s t)) (d + monus s t) ≐
        sndT (polyDivPair q F R S N G d A s t) ⋏
      jetScale q F N one A ≐
        jetAdd q F N (jetMul q F R S N (fstT (polyDivPair q F R S N G d A s t)) G)
          (sndT (polyDivPair q F R S N G d A s t)) := by
    ipra_induct t using [subst_polyDivPair, subst_polyTrunc, PTm.subst_monus, subst_jetScale,
      subst_jetAdd, subst_jetMul]
    · refine .impI ?_
      ipra_rw [polyDivPair_zero, fst_pair, snd_pair, monus_zero] using [subst_polyTrunc, subst_jetAdd, subst_jetMul]
      refine .andI (poly_trunc_zero q F N s pos.wk)
        (.andI (poly_trunc_scale q F N one A (d + s) pos.wk hA.wk) ?_)
      exact (poly_zero_add q F N (jetScale q F N one A) pos.wk (poly_scale_red q F N one A pos.wk)).eqSymm.eqTrans
        (jet_add_congr q F N ((jet_mul_comm q F R S N (jetZero q F N) G pos.wk hF.wk).eqTrans
          (jet_mul_zero q F R S N G)).eqSymm (.eqRefl _))
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hds] using
        [subst_polyDivPair, subst_polyMonic, subst_polyTrunc, PTm.subst_monus, subst_jetScale,
          subst_jetAdd, subst_jetMul, pw]
      ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, A, s]
      refine .impI ?_
      let Δ1 := lt j s' :: Δ
      have hj_lt : Δ1 ⊢[PRAAx] lt j s' := Prf.hyp0
      have ih' := ih.wk.impE (le_of_lt hj_lt)
      have hQ0_t := ih'.andE₁
      have hR0_t := ih'.andE₂.andE₁
      have hEq0 := ih'.andE₂.andE₂
      let p0 := polyDivPair q' F' R' S' N' G' d' A' s' j
      let p1 := polyDivPair q' F' R' S' N' G' d' A' s' (succ j)
      let Q0 := fstT p0
      let R0 := sndT p0
      let Q1 := fstT p1
      let R1 := sndT p1
      let idx := monus s' (succ j)
      let top := entry R0 (d' + idx)
      let M := polyMonomial q' F' N' idx top
      have hp1 : Δ1 ⊢[PRAAx] p1 ≐
          pairT (polyDivStepQ q' F' N' d' s' j Q0 R0) (polyDivStepR q' F' R' S' N' G' d' s' j R0) :=
        polyDivPair_succ q' F' R' S' N' G' d' A' s' j
      have h_idx_lt : Δ1 ⊢[PRAAx] lt idx s' := Common.monus_succ_lt s' j hj_lt
      have h_msj : Δ1 ⊢[PRAAx] monus s' j ≐ succ idx := Common.monus_succ_of_lt hj_lt
      have h_d_idx_lt : Δ1 ⊢[PRAAx] lt (d' + idx) N' :=
        lt_of_lt_of_le (le_congr (add_succ d' idx) (.eqRefl _) (add_le_add_left d' h_idx_lt)) hds.wk
      have hR0_succ : Δ1 ⊢[PRAAx] polyTrunc q' F' N' R0 (succ (d' + idx)) ≐ R0 :=
        (poly_trunc_congr q' F' N' (.eqRefl R0) ((add_succ d' idx).eqSymm.eqTrans
          (congrAdd (.eqRefl d') h_msj.eqSymm))).eqTrans hR0_t
      have hQ1_eq : Δ1 ⊢[PRAAx] Q1 ≐ jetAdd q' F' N' Q0 M :=
        (congrFst hp1).eqTrans (fst_pair _ _)
      have hR1_eq : Δ1 ⊢[PRAAx] R1 ≐ polySub q' F' N' R0 (jetMul q' F' R' S' N' M G') :=
        (congrSnd hp1).eqTrans (snd_pair _ _)
      have hM_s : Δ1 ⊢[PRAAx] polyTrunc q' F' N' M s' ≐ M :=
        poly_trunc_monomial q' F' N' idx top s' pos.wk h_idx_lt
      have hM_succ : Δ1 ⊢[PRAAx] polyTrunc q' F' N' M (succ idx) ≐ M :=
        poly_trunc_monomial q' F' N' idx top (succ idx) pos.wk (le_refl (succ idx))
      have hMG_deg : Δ1 ⊢[PRAAx] polyTrunc q' F' N' (jetMul q' F' R' S' N' M G') (succ (d' + idx)) ≐
          jetMul q' F' R' S' N' M G' :=
        (poly_trunc_congr q' F' N' (.eqRefl _) (congrSucc (add_comm d' idx))).eqTrans
          (poly_trunc_mul_succ_both q' F' R' S' N' M G' idx d' pos.wk hM_succ hG.wk.andE₂.andE₁)
      have hR1_succ : Δ1 ⊢[PRAAx] polyTrunc q' F' N' R1 (succ (d' + idx)) ≐ R1 :=
        (poly_trunc_congr q' F' N' hR1_eq (.eqRefl _)).eqTrans
          ((poly_trunc_sub q' F' N' R0 (jetMul q' F' R' S' N' M G') (succ (d' + idx))
            pos.wk hR0_succ hMG_deg).eqTrans hR1_eq.eqSymm)
      have hQ1_t : Δ1 ⊢[PRAAx] polyTrunc q' F' N' Q1 s' ≐ Q1 :=
        (poly_trunc_congr q' F' N' hQ1_eq (.eqRefl s')).eqTrans
          ((poly_trunc_add q' F' N' Q0 M s' pos.wk hQ0_t hM_s).eqTrans hQ1_eq.eqSymm)
      have hR0_red : Δ1 ⊢[PRAAx] coeffScale q' F' one top ≐ top :=
        polyRed_at q' F' N' R0 (d' + idx) (poly_red_of_trunc q' F' N' R0 _ pos.wk hR0_succ) h_d_idx_lt
      have hMG_hit : Δ1 ⊢[PRAAx] entry (jetMul q' F' R' S' N' M G') (d' + idx) ≐ top := by
        have hm_at : Δ1 ⊢[PRAAx] entry (jetMul q' F' R' S' N' M G') (idx + d') ≐
            coeffMul q' F' R' S' top (entry G' (monus (idx + d') idx)) :=
          poly_monomial_mul_at q' F' R' S' N' idx top G' (idx + d') pos.wk
            (lt_congr (add_comm d' idx) (.eqRefl N') h_d_idx_lt) (le_add_right idx d')
        refine (entry_congr (.eqRefl _) (add_comm d' idx)).eqTrans (hm_at.eqTrans ?_)
        have hGd : Δ1 ⊢[PRAAx] entry G' (monus (idx + d') idx) ≐ coeffUnit q' F' R' S' :=
          (entry_congr (.eqRefl G') (monus_add_cancel_right d' idx)).eqTrans hG.wk.andE₂.andE₂
        exact (mul_pair_congr q' F' R' S' (.eqRefl top) hGd).eqTrans
          ((coeff_mul_comm q' F' R' S' top (coeffUnit q' F' R' S') pos.wk hF.wk).eqTrans
            ((UnitalCoefficients.unit_action q' F' R' S' top hq.wk hF.wk hR.wk).eqTrans hR0_red))
      have hR1_top_zero : Δ1 ⊢[PRAAx] entry R1 (d' + idx) ≐ coeffZero q' F' :=
        (entry_congr hR1_eq (.eqRefl _)).eqTrans
          ((poly_sub_at q' F' N' R0 (jetMul q' F' R' S' N' M G') (d' + idx) h_d_idx_lt).eqTrans
            ((coeffSub_congr q' F' (.eqRefl top) hMG_hit).eqTrans
              (coeff_sub_self_of_red q' F' top pos.wk hR0_red)))
      have hR1_t : Δ1 ⊢[PRAAx] polyTrunc q' F' N' R1 (d' + idx) ≐ R1 :=
        poly_trunc_pred_of_entry_zero q' F' N' R1 (d' + idx) pos.wk hR1_succ h_d_idx_lt hR1_top_zero
      have hEq1 : Δ1 ⊢[PRAAx] jetScale q' F' N' one A' ≐
          jetAdd q' F' N' (jetMul q' F' R' S' N' Q1 G') R1 := by
        have hQ1G : Δ1 ⊢[PRAAx] jetMul q' F' R' S' N' Q1 G' ≐
            jetAdd q' F' N' (jetMul q' F' R' S' N' Q0 G') (jetMul q' F' R' S' N' M G') :=
          (jet_mul_congr q' F' R' S' N' hQ1_eq (.eqRefl G')).eqTrans
            (jet_add_mul q' F' R' S' N' Q0 M G' pos.wk)
        have hRHS : Δ1 ⊢[PRAAx] jetAdd q' F' N' (jetMul q' F' R' S' N' Q1 G') R1 ≐
            jetAdd q' F' N' (jetMul q' F' R' S' N' Q0 G') R0 := by
          let MG := jetMul q' F' R' S' N' M G'
          have hR0r := poly_red_of_trunc q' F' N' R0 (succ (d' + idx)) pos.wk hR0_succ
          have hMGr : Δ1 ⊢[PRAAx] jetScale q' F' N' one MG ≐ MG :=
            poly_mul_red q' F' R' S' N' M G' pos.wk
          refine (jet_add_congr q' F' N' hQ1G hR1_eq).eqTrans ?_
          refine (jet_add_assoc q' F' N' (jetMul q' F' R' S' N' Q0 G') MG
            (polySub q' F' N' R0 MG) pos.wk).eqTrans ?_
          refine jet_add_congr q' F' N' (.eqRefl _) ?_
          exact (jet_add_comm q' F' N' MG (polySub q' F' N' R0 MG)).eqTrans
            (poly_sub_add_cancel q' F' N' R0 MG pos.wk hR0r hMGr)
        exact hEq0.eqTrans hRHS.eqSymm
      exact .andI hQ1_t (.andI hR1_t hEq1)
  exact inv.impE ht

/-- Loop invariant for monic Euclidean division at completion `t = s`. -/
theorem poly_div_invariant [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d + s) ≐ A)
    (hds : Γ ⊢[PRAAx] le (d + s) N) :
    let Qj := fstT (polyDivPair q F R S N G d A s s)
    let Rj := sndT (polyDivPair q F R S N G d A s s)
    Γ ⊢[PRAAx] polyTrunc q F N Qj s ≐ Qj ⋏
      polyTrunc q F N Rj (d + monus s s) ≐ Rj ⋏
      jetScale q F N one A ≐ jetAdd q F N (jetMul q F R S N Qj G) Rj :=
  poly_div_invariant_at q F R S N G d A s s hq hF hR hG hA hds (le_refl s)

/-- Full specification of constructive monic Euclidean division:
`polyTrunc Q s ≐ Q`, `polyTrunc R d ≐ R`, and `A ≐ Q * G + R`. -/
theorem poly_div_spec [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d + s) ≐ A)
    (hds : Γ ⊢[PRAAx] le (d + s) N) :
    let Q := polyDivQ q F R S N G d A s
    let Rem := polyDivR q F R S N G d A s
    Γ ⊢[PRAAx] polyTrunc q F N Q s ≐ Q ⋏
      polyTrunc q F N Rem d ≐ Rem ⋏
      A ≐ jetAdd q F N (jetMul q F R S N Q G) Rem := by
  have pos := le_trans Common.one_le_two hq
  have inv := poly_div_invariant q F R S N G d A s hq hF hR hG hA hds
  have hR_deg : Γ ⊢[PRAAx] polyTrunc q F N (polyDivR q F R S N G d A s) d ≐
      polyDivR q F R S N G d A s :=
    (poly_trunc_congr q F N (.eqRefl _) ((add_zero d).eqSymm.eqTrans
      (congrAdd (.eqRefl d) (monus_self s).eqSymm))).eqTrans inv.andE₂.andE₁
  have hAred := poly_red_of_trunc q F N A (d + s) pos hA
  exact .andI inv.andE₁ (.andI hR_deg (hAred.eqSymm.eqTrans inv.andE₂.andE₂))

/-- Monic division quotient commutes with coefficient scalar actions. -/
theorem poly_divQ_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d c A s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d + s) ≐ A)
    (hds : Γ ⊢[PRAAx] le (d + s) N) :
    Γ ⊢[PRAAx] polyDivQ q F R S N G d (jetAct q F R S N c A) s ≐
      jetAct q F R S N c (polyDivQ q F R S N G d A s) := by
  have pos := le_trans Common.one_le_two hq
  have sp1 := poly_div_spec q F R S N G d A s hq hF hR hG hA hds
  have hcA := poly_trunc_act q F R S N c A (d + s) pos hA
  have sp2 := poly_div_spec q F R S N G d (jetAct q F R S N c A) s hq hF hR hG hcA hds
  let Q1 := polyDivQ q F R S N G d A s
  let R1 := polyDivR q F R S N G d A s
  have heq : Γ ⊢[PRAAx]
      jetAdd q F N (jetMul q F R S N (polyDivQ q F R S N G d (jetAct q F R S N c A) s) G)
        (polyDivR q F R S N G d (jetAct q F R S N c A) s) ≐
      jetAdd q F N (jetMul q F R S N (jetAct q F R S N c Q1) G) (jetAct q F R S N c R1) :=
    sp2.andE₂.andE₂.eqSymm.eqTrans
      ((jet_act_congr q F R S N (.eqRefl c) sp1.andE₂.andE₂).eqTrans
        ((poly_act_add_poly q F R S N c (jetMul q F R S N Q1 G) R1 pos).eqTrans
          (jet_add_congr q F N (jet_act_mul q F R S N c Q1 G hq hF hR).eqSymm (.eqRefl _))))
  exact (poly_div_unique q F R S N G _ _ _ _ s d hq hF hR hG sp2.andE₁
    (poly_trunc_act q F R S N c Q1 s pos sp1.andE₁) sp2.andE₂.andE₁
    (poly_trunc_act q F R S N c R1 d pos sp1.andE₂.andE₁)
    (le_congr (add_comm d s) (.eqRefl N) hds) heq).andE₁

/-- Monic division remainder commutes with coefficient scalar actions. -/
theorem poly_divR_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d c A s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d + s) ≐ A)
    (hds : Γ ⊢[PRAAx] le (d + s) N) :
    Γ ⊢[PRAAx] polyDivR q F R S N G d (jetAct q F R S N c A) s ≐
      jetAct q F R S N c (polyDivR q F R S N G d A s) := by
  have pos := le_trans Common.one_le_two hq
  have sp1 := poly_div_spec q F R S N G d A s hq hF hR hG hA hds
  have hcA := poly_trunc_act q F R S N c A (d + s) pos hA
  have sp2 := poly_div_spec q F R S N G d (jetAct q F R S N c A) s hq hF hR hG hcA hds
  let Q1 := polyDivQ q F R S N G d A s
  let R1 := polyDivR q F R S N G d A s
  have heq : Γ ⊢[PRAAx]
      jetAdd q F N (jetMul q F R S N (polyDivQ q F R S N G d (jetAct q F R S N c A) s) G)
        (polyDivR q F R S N G d (jetAct q F R S N c A) s) ≐
      jetAdd q F N (jetMul q F R S N (jetAct q F R S N c Q1) G) (jetAct q F R S N c R1) :=
    sp2.andE₂.andE₂.eqSymm.eqTrans
      ((jet_act_congr q F R S N (.eqRefl c) sp1.andE₂.andE₂).eqTrans
        ((poly_act_add_poly q F R S N c (jetMul q F R S N Q1 G) R1 pos).eqTrans
          (jet_add_congr q F N (jet_act_mul q F R S N c Q1 G hq hF hR).eqSymm (.eqRefl _))))
  exact (poly_div_unique q F R S N G _ _ _ _ s d hq hF hR hG sp2.andE₁
    (poly_trunc_act q F R S N c Q1 s pos sp1.andE₁) sp2.andE₂.andE₁
    (poly_trunc_act q F R S N c R1 d pos sp1.andE₂.andE₁)
    (le_congr (add_comm d s) (.eqRefl N) hds) heq).andE₂

end PolyRingAndDivision


/-! ## Section 2: Constructive Quadratic Polynomial Hensel Factorization -/

section HenselFactorLift

variable [Coefficients]

private theorem poly_add_of_sub_eq [ModularCoefficients] (q F N X Y Z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] jetScale q F N one X ≐ X)
    (hY : Γ ⊢[PRAAx] jetScale q F N one Y ≐ Y)
    (h : Γ ⊢[PRAAx] polySub q F N X Y ≐ Z) :
    Γ ⊢[PRAAx] X ≐ jetAdd q F N Z Y :=
  (poly_sub_add_cancel q F N X Y hq hX hY).eqSymm.eqTrans (jet_add_congr q F N h (.eqRefl Y))

private theorem poly_sub_of_add_eq [ModularCoefficients] (q F N X Y Z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] jetScale q F N one X ≐ X)
    (hY : Γ ⊢[PRAAx] jetScale q F N one Y ≐ Y)
    (h : Γ ⊢[PRAAx] jetAdd q F N X Y ≐ Z) :
    Γ ⊢[PRAAx] X ≐ polySub q F N Z Y :=
  (poly_add_sub_cancel q F N X Y hq hX hY).eqSymm.eqTrans (poly_sub_congr q F N h (.eqRefl Y))

private theorem poly_sub_add_assoc [ModularCoefficients] (q F N A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polySub q F N A (jetAdd q F N B C) ≐ polySub q F N (polySub q F N A B) C :=
  (jet_add_congr q F N (.eqRefl A) (poly_neg_add q F N B C hq)).eqTrans
    (jet_add_assoc q F N A (polyNeg q F N B) (polyNeg q F N C) hq).eqSymm

private theorem poly_sub_sub_right [ModularCoefficients] (q F N A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hC : Γ ⊢[PRAAx] jetScale q F N one C ≐ C) :
    Γ ⊢[PRAAx] polySub q F N A (polySub q F N B C) ≐ jetAdd q F N (polySub q F N A B) C :=
  (jet_add_congr q F N (.eqRefl A) ((poly_neg_sub q F N B C hq hC).eqTrans
      (jet_add_comm q F N C (polyNeg q F N B)))).eqTrans
    (jet_add_assoc q F N A (polyNeg q F N B) C hq).eqSymm

private theorem poly_add_sub_add [ModularCoefficients] (q F N A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (polySub q F N A C) (polySub q F N B D) ≐
      polySub q F N (jetAdd q F N A B) (jetAdd q F N C D) := by
  refine (jet_add_assoc q F N A (polyNeg q F N C) (polySub q F N B D) hq).eqTrans ?_
  refine (jet_add_congr q F N (.eqRefl A)
    ((jet_add_assoc q F N (polyNeg q F N C) B (polyNeg q F N D) hq).eqSymm.eqTrans
      ((jet_add_congr q F N (jet_add_comm q F N (polyNeg q F N C) B) (.eqRefl _)).eqTrans
        (jet_add_assoc q F N B (polyNeg q F N C) (polyNeg q F N D) hq)))).eqTrans ?_
  refine (jet_add_assoc q F N A B (jetAdd q F N (polyNeg q F N C) (polyNeg q F N D)) hq).eqSymm.eqTrans ?_
  exact jet_add_congr q F N (.eqRefl _) (poly_neg_add q F N C D hq).eqSymm

private theorem poly_act_mul_act (q F R S N a A b B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAct q F R S N a A) (jetAct q F R S N b B) ≐
      jetAct q F R S N (coeffMul q F R S a b) (jetMul q F R S N A B) :=
  (jet_act_mul q F R S N a A (jetAct q F R S N b B) hq hF hR).eqTrans
    ((jet_act_congr q F R S N (.eqRefl a) (poly_act_mul_right q F R S N A b B hq hF hR)).eqTrans
      (jet_act_pair q F R S N a b (jetMul q F R S N A B) hq hF hR))

/-- Factorization residual `P - G · H`. -/
def hfStepE (q F R S N P G H : PTm n) : PTm n :=
  polySub q F N P (jetMul q F R S N G H)
omit [Coefficients] in
ipra_subst hfStepE [subst_polySub, subst_jetMul]

/-- Correction `R1 := (V · E) mod G` for updating `G`. -/
def hfStepR1 (q F R S N P d1 d2 G H V : PTm n) : PTm n :=
  polyDivR q F R S N G d1 (jetMul q F R S N V (hfStepE q F R S N P G H)) (d1 + d2)
omit [Coefficients] in
ipra_subst hfStepR1 [subst_polyDivR, subst_jetMul, subst_hfStepE]

/-- Correction `ΔH := ((E - R1 · H) div G)` for updating `H`. -/
def hfStepDH (q F R S N P d1 d2 G H V : PTm n) : PTm n :=
  polyDivQ q F R S N G d1
    (polySub q F N (hfStepE q F R S N P G H)
      (jetMul q F R S N (hfStepR1 q F R S N P d1 d2 G H V) H))
    (succ d2)
omit [Coefficients] in
ipra_subst hfStepDH [subst_polyDivQ, subst_polySub, subst_jetMul, subst_hfStepE, subst_hfStepR1]

/-- One Hensel step update for the monic left factor `G`. -/
def hfStepG (q F R S N P d1 d2 G H V : PTm n) : PTm n :=
  jetAdd q F N G (hfStepR1 q F R S N P d1 d2 G H V)
omit [Coefficients] in
ipra_subst hfStepG [subst_jetAdd, subst_hfStepR1]

/-- One Hensel step update for the right factor `H`. -/
def hfStepH (q F R S N P d1 d2 G H V : PTm n) : PTm n :=
  jetAdd q F N H (hfStepDH q F R S N P d1 d2 G H V)
omit [Coefficients] in
ipra_subst hfStepH [subst_jetAdd, subst_hfStepDH]

/-- Updated Bézout residual `U · G' + V · H' - 1`. -/
def hfStepEB (q F R S N P d1 d2 G H U V : PTm n) : PTm n :=
  polySub q F N
    (jetAdd q F N (jetMul q F R S N U (hfStepG q F R S N P d1 d2 G H V))
      (jetMul q F R S N V (hfStepH q F R S N P d1 d2 G H V)))
    (jetUnit q F R S N)
omit [Coefficients] in
ipra_subst hfStepEB [subst_polySub, subst_jetAdd, subst_jetMul, subst_jetUnit, subst_hfStepG, subst_hfStepH]

/-- Remainder `R4 := (V · E_B) mod G'` for updating `V`. -/
def hfStepR4 (q F R S N P d1 d2 G H U V : PTm n) : PTm n :=
  polyDivR q F R S N (hfStepG q F R S N P d1 d2 G H V) d1
    (jetMul q F R S N V (hfStepEB q F R S N P d1 d2 G H U V)) (d1 + d2)
omit [Coefficients] in
ipra_subst hfStepR4 [subst_polyDivR, subst_jetMul, subst_hfStepG, subst_hfStepEB]

/-- One Hensel step update for the Bézout cofactor `V`. -/
def hfStepV (q F R S N P d1 d2 G H U V : PTm n) : PTm n :=
  polySub q F N V (hfStepR4 q F R S N P d1 d2 G H U V)
omit [Coefficients] in
ipra_subst hfStepV [subst_polySub, subst_hfStepR4]

/-- One Hensel step update for the Bézout cofactor `U`. -/
def hfStepU (q F R S N P d1 d2 G H U V : PTm n) : PTm n :=
  polyDivQ q F R S N (hfStepG q F R S N P d1 d2 G H V) d1
    (polySub q F N (jetUnit q F R S N)
      (jetMul q F R S N (hfStepV q F R S N P d1 d2 G H U V) (hfStepH q F R S N P d1 d2 G H V)))
    d2
omit [Coefficients] in
ipra_subst hfStepU [subst_polyDivQ, subst_polySub, subst_jetUnit, subst_jetMul, subst_hfStepG, subst_hfStepV, subst_hfStepH]

/-- Packed parameters `(q, F, R, S, N, P, d1, d2, G0, H0, U0, V0)` for `henselFactorPair`. -/
def henselFactorData (q F R S N P d1 d2 G0 H0 U0 V0 : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT (pairT R S) N)) (pairT P (pairT d1 d2)))
    (pairT (pairT G0 H0) (pairT U0 V0))
omit [Coefficients] in
ipra_subst henselFactorData

private def hfStart : PTm 1 := sndT (var 0)

private def hfStep : PTm 3 :=
  let meta_ := fstT (var 2)
  let ring := fstT meta_
  let degs := sndT meta_
  let qF := fstT ring
  let rsN := sndT ring
  let rs := fstT rsN
  let d12 := sndT degs
  let gh := fstT (var 1)
  let uv := sndT (var 1)
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := sndT rsN
  let P := fstT degs
  let d1 := fstT d12
  let d2 := sndT d12
  let G := fstT gh
  let H := sndT gh
  let U := fstT uv
  let V := sndT uv
  pairT (pairT (hfStepG q F R S N P d1 d2 G H V) (hfStepH q F R S N P d1 d2 G H V))
    (pairT (hfStepU q F R S N P d1 d2 G H U V) (hfStepV q F R S N P d1 d2 G H U V))

/-- Iterated quadratic Hensel factorization state `((G_s, H_s), (U_s, V_s))` after `s` steps. -/
def henselFactorPair (q F R S N P d1 d2 G0 H0 U0 V0 s : PTm n) : PTm n :=
  ap2 (rec2 hfStart hfStep) s (henselFactorData q F R S N P d1 d2 G0 H0 U0 V0)
omit [Coefficients] in
ipra_subst henselFactorPair [subst_ap2, subst_henselFactorData]

/-- `s`-th Hensel left monic factor `G_s`. -/
def henselFactorG (q F R S N P d1 d2 G0 H0 U0 V0 s : PTm n) : PTm n :=
  fstT (fstT (henselFactorPair q F R S N P d1 d2 G0 H0 U0 V0 s))
omit [Coefficients] in
ipra_subst henselFactorG [subst_henselFactorPair]

/-- `s`-th Hensel right factor `H_s`. -/
def henselFactorH (q F R S N P d1 d2 G0 H0 U0 V0 s : PTm n) : PTm n :=
  sndT (fstT (henselFactorPair q F R S N P d1 d2 G0 H0 U0 V0 s))
omit [Coefficients] in
ipra_subst henselFactorH [subst_henselFactorPair]

/-- `s`-th Hensel Bézout cofactor `U_s`. -/
def henselFactorU (q F R S N P d1 d2 G0 H0 U0 V0 s : PTm n) : PTm n :=
  fstT (sndT (henselFactorPair q F R S N P d1 d2 G0 H0 U0 V0 s))
omit [Coefficients] in
ipra_subst henselFactorU [subst_henselFactorPair]

/-- `s`-th Hensel Bézout cofactor `V_s`. -/
def henselFactorV (q F R S N P d1 d2 G0 H0 U0 V0 s : PTm n) : PTm n :=
  sndT (sndT (henselFactorPair q F R S N P d1 d2 G0 H0 U0 V0 s))
omit [Coefficients] in
ipra_subst henselFactorV [subst_henselFactorPair]

theorem henselFactorPair_zero (q F R S N P d1 d2 G0 H0 U0 V0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorPair q F R S N P d1 d2 G0 H0 U0 V0 zero ≐
      pairT (pairT G0 H0) (pairT U0 V0) := by
  refine (rec2_zero hfStart hfStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 hfStart (henselFactorData q F R S N P d1 d2 G0 H0 U0 V0) ≐ _
  ipra_eval [inst1, hfStart, henselFactorData]

theorem henselFactorPair_succ (q F R S N P d1 d2 G0 H0 U0 V0 s : PTm n) :
    let G := henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s
    let H := henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 s
    let U := henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 s
    let V := henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s
    Γ ⊢[PRAAx] henselFactorPair q F R S N P d1 d2 G0 H0 U0 V0 (succ s) ≐
      pairT (pairT (hfStepG q F R S N P d1 d2 G H V) (hfStepH q F R S N P d1 d2 G H V))
        (pairT (hfStepU q F R S N P d1 d2 G H U V) (hfStepV q F R S N P d1 d2 G H U V)) := by
  refine (rec2_succ hfStart hfStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 hfStep s (henselFactorPair q F R S N P d1 d2 G0 H0 U0 V0 s)
      (henselFactorData q F R S N P d1 d2 G0 H0 U0 V0) ≐ _
  ipra_eval [hfStep, henselFactorData, henselFactorG, henselFactorH, henselFactorU, henselFactorV,
    subst_hfStepG, subst_hfStepH, subst_hfStepU, subst_hfStepV]

theorem henselFactorG_zero (q F R S N P d1 d2 G0 H0 U0 V0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 zero ≐ G0 :=
  (congrFst (congrFst (henselFactorPair_zero _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))

theorem henselFactorH_zero (q F R S N P d1 d2 G0 H0 U0 V0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 zero ≐ H0 :=
  (congrSnd (congrFst (henselFactorPair_zero _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))

theorem henselFactorU_zero (q F R S N P d1 d2 G0 H0 U0 V0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 zero ≐ U0 :=
  (congrFst (congrSnd (henselFactorPair_zero _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem henselFactorV_zero (q F R S N P d1 d2 G0 H0 U0 V0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 zero ≐ V0 :=
  (congrSnd (congrSnd (henselFactorPair_zero _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

theorem henselFactorG_succ (q F R S N P d1 d2 G0 H0 U0 V0 s : PTm n) :
    Γ ⊢[PRAAx] henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 (succ s) ≐
      hfStepG q F R S N P d1 d2
        (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s) :=
  (congrFst (congrFst (henselFactorPair_succ _ _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))

theorem henselFactorH_succ (q F R S N P d1 d2 G0 H0 U0 V0 s : PTm n) :
    Γ ⊢[PRAAx] henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 (succ s) ≐
      hfStepH q F R S N P d1 d2
        (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s) :=
  (congrSnd (congrFst (henselFactorPair_succ _ _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))

theorem henselFactorU_succ (q F R S N P d1 d2 G0 H0 U0 V0 s : PTm n) :
    Γ ⊢[PRAAx] henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 (succ s) ≐
      hfStepU q F R S N P d1 d2
        (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s) :=
  (congrFst (congrSnd (henselFactorPair_succ _ _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem henselFactorV_succ (q F R S N P d1 d2 G0 H0 U0 V0 s : PTm n) :
    Γ ⊢[PRAAx] henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 (succ s) ≐
      hfStepV q F R S N P d1 d2
        (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s) :=
  (congrSnd (congrSnd (henselFactorPair_succ _ _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

/-- Unscaled first-step correction `tildeR1 := (V · A) mod G`. -/
def hfWitTildeR1 (q F R S N d1 d2 G V A : PTm n) : PTm n :=
  polyDivR q F R S N G d1 (jetMul q F R S N V A) (d1 + d2)
omit [Coefficients] in
ipra_subst hfWitTildeR1 [subst_polyDivR, subst_jetMul]

/-- Unscaled first-step correction `tildeDH := (A - tildeR1 · H) div G`. -/
def hfWitTildeDH (q F R S N d1 d2 G H V A : PTm n) : PTm n :=
  polyDivQ q F R S N G d1
    (polySub q F N A (jetMul q F R S N (hfWitTildeR1 q F R S N d1 d2 G V A) H))
    (succ d2)
omit [Coefficients] in
ipra_subst hfWitTildeDH [subst_polyDivQ, subst_polySub, subst_jetMul, subst_hfWitTildeR1]

/-- Next factorization defect quotient `A'`. -/
def hfWitA (q F R S N d1 d2 G H V A B : PTm n) : PTm n :=
  polyNeg q F N
    (jetAdd q F N
      (polyDivR q F R S N G d1 (jetMul q F R S N B A) (d1 + two * d2))
      (jetMul q F R S N (hfWitTildeR1 q F R S N d1 d2 G V A) (hfWitTildeDH q F R S N d1 d2 G H V A)))
omit [Coefficients] in
ipra_subst hfWitA [subst_polyNeg, subst_jetAdd, subst_polyDivR, subst_jetMul, subst_hfWitTildeR1, subst_hfWitTildeDH]

/-- Intermediate Bézout residual quotient `B1 := B + U · tildeR1 + V · tildeDH`. -/
def hfWitB1 (q F R S N d1 d2 G H U V A B : PTm n) : PTm n :=
  jetAdd q F N B
    (jetAdd q F N
      (jetMul q F R S N U (hfWitTildeR1 q F R S N d1 d2 G V A))
      (jetMul q F R S N V (hfWitTildeDH q F R S N d1 d2 G H V A)))
omit [Coefficients] in
ipra_subst hfWitB1 [subst_jetAdd, subst_jetMul, subst_hfWitTildeR1, subst_hfWitTildeDH]

/-- Next Bézout defect quotient `B'`. -/
def hfWitB (q F R S N d1 d2 G G' H U V A B : PTm n) : PTm n :=
  let B1 := hfWitB1 q F R S N d1 d2 G H U V A B
  polyNeg q F N (polyDivR q F R S N G' d1 (jetMul q F R S N B1 B1) (d1 + two * d2))
omit [Coefficients] in
ipra_subst hfWitB [subst_polyNeg, subst_polyDivR, subst_jetMul, subst_hfWitB1]

omit [Coefficients] in
private theorem hf_bound_d1_sum (d1 d2 N : PTm n) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N) :
    Γ ⊢[PRAAx] le (d1 + (d1 + d2)) N :=
  le_trans (le_of_eq_add (d := d2) (by ipra_ring)) hN

omit [Coefficients] in
private theorem hf_bound_d1_succ (d1 d2 N : PTm n)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N) :
    Γ ⊢[PRAAx] le (d1 + succ d2) N :=
  le_trans (le_congr (by ipra_ring) (by ipra_ring)
    (Common.add_le_add hd1 (Common.add_le_add (le_refl d1) (le_add_right d2 d2)))) hN

private theorem hf_step1_quadratic [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d1 d2 G H U V ζ A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ d2) ≐ H)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ (d1 + d2)) ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B (d1 + d2) ≐ B)
    (hE : Γ ⊢[PRAAx] polySub q F N P (jetMul q F R S N G H) ≐ jetAct q F R S N ζ A)
    (hEB : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H)) (jetUnit q F R S N) ≐
      jetAct q F R S N ζ B) :
    let G' := hfStepG q F R S N P d1 d2 G H V
    let H' := hfStepH q F R S N P d1 d2 G H V
    let R1 := hfStepR1 q F R S N P d1 d2 G H V
    let dH := hfStepDH q F R S N P d1 d2 G H V
    let tR1 := hfWitTildeR1 q F R S N d1 d2 G V A
    let tDH := hfWitTildeDH q F R S N d1 d2 G H V A
    let A' := hfWitA q F R S N d1 d2 G H V A B
    Γ ⊢[PRAAx] polyMonic q F R S N G' d1 ⋏
      polyTrunc q F N H' (succ d2) ≐ H' ⋏
      polyTrunc q F N A' (succ (d1 + d2)) ≐ A' ⋏
      R1 ≐ jetAct q F R S N ζ tR1 ⋏
      dH ≐ jetAct q F R S N ζ tDH ⋏
      polySub q F N P (jetMul q F R S N G' H') ≐ jetAct q F R S N (coeffMul q F R S ζ ζ) A' := by
  intro G' H' R1 dH tR1 tDH A'
  have pos := le_trans Common.one_le_two hq
  have hd_va : Γ ⊢[PRAAx] le (d1 + (d1 + d2)) N := hf_bound_d1_sum d1 d2 N hN
  have hd_succ : Γ ⊢[PRAAx] le (d1 + succ d2) N := hf_bound_d1_succ d1 d2 N hd1 hN
  have hd_full : Γ ⊢[PRAAx] le (d1 + (d1 + two * d2)) N :=
    le_congr (by ipra_ring) (.eqRefl N) hN
  -- Reduction facts
  have hG_t := hG.andE₂.andE₁
  have hG_red := poly_red_of_trunc q F N G (succ d1) pos hG_t
  have hH_red := poly_red_of_trunc q F N H (succ d2) pos hH
  have hA_red := poly_red_of_trunc q F N A (succ (d1 + d2)) pos hA
  have h1_t : Γ ⊢[PRAAx] polyTrunc q F N (jetUnit q F R S N) d1 ≐ jetUnit q F R S N :=
    poly_trunc_unit q F R S N d1 hq hF hR hd1
  have h1_red := jet_unit_one q F R S N hq hF hR
  -- Division 1: `V * A = tQ1 * G + tR1`
  have hVA_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N V A) (d1 + (d1 + d2)) ≐
      jetMul q F R S N V A :=
    poly_trunc_mul_succ_right q F R S N V A d1 (d1 + d2) pos hV hA
  have sp1 := poly_div_spec q F R S N G d1 (jetMul q F R S N V A) (d1 + d2) hq hF hR hG hVA_t hd_va
  let tQ1 := polyDivQ q F R S N G d1 (jetMul q F R S N V A) (d1 + d2)
  have htQ1_t : Γ ⊢[PRAAx] polyTrunc q F N tQ1 (d1 + d2) ≐ tQ1 := sp1.andE₁
  have htR1_t : Γ ⊢[PRAAx] polyTrunc q F N tR1 d1 ≐ tR1 := sp1.andE₂.andE₁
  have hVA_eq : Γ ⊢[PRAAx] jetMul q F R S N V A ≐ jetAdd q F N (jetMul q F R S N tQ1 G) tR1 :=
    sp1.andE₂.andE₂
  have hR1_eq : Γ ⊢[PRAAx] R1 ≐ jetAct q F R S N ζ tR1 := by
    have hVE := (jet_mul_congr q F R S N (.eqRefl V) hE).eqTrans
      (poly_act_mul_right q F R S N V ζ A hq hF hR)
    exact (poly_div_congr q F R S N d1 (d1 + d2) (.eqRefl G) hVE).andE₂.eqTrans
      (poly_divR_act q F R S N G d1 ζ (jetMul q F R S N V A) (d1 + d2) hq hF hR hG hVA_t hd_va)
  have hR1_t : Γ ⊢[PRAAx] polyTrunc q F N R1 d1 ≐ R1 :=
    (poly_trunc_congr q F N hR1_eq (.eqRefl d1)).eqTrans
      ((poly_trunc_act q F R S N ζ tR1 d1 pos htR1_t).eqTrans hR1_eq.eqSymm)
  -- Monicity of `G' = G + R1`
  have hG'_monic : Γ ⊢[PRAAx] polyMonic q F R S N G' d1 := by
    refine .andI hG.andE₁ (.andI ?_ ?_)
    · exact poly_trunc_add q F N G R1 (succ d1) pos hG_t (poly_trunc_mono q F N R1 d1 (succ d1) pos hR1_t (le_succ_self d1))
    · refine (jet_add_at q F N G R1 d1 hG.andE₁).eqTrans ?_
      have hR1_d1 := poly_entry_zero_of_trunc q F N R1 d1 d1 pos hR1_t hG.andE₁ (le_refl d1)
      exact (sum_congr q F hG.andE₂.andE₂ hR1_d1).eqTrans
        (coeff_add_zero_of_red q F (coeffUnit q F R S) pos (coeff_unit_one q F R S hq hF hR))
  -- Division 2: `A - tR1 * H = tDH * G + R2`
  have htR1H_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N tR1 H) (succ (d1 + d2)) ≐
      jetMul q F R S N tR1 H :=
    poly_trunc_mono q F N _ (d1 + d2) (succ (d1 + d2)) pos
      (poly_trunc_mul_succ_right q F R S N tR1 H d1 d2 pos htR1_t hH) (le_succ_self _)
  have hAtR1H_t : Γ ⊢[PRAAx] polyTrunc q F N (polySub q F N A (jetMul q F R S N tR1 H)) (d1 + succ d2) ≐
      polySub q F N A (jetMul q F R S N tR1 H) :=
    (poly_trunc_congr q F N (.eqRefl _) (add_succ d1 d2)).eqTrans
      (poly_trunc_sub q F N A (jetMul q F R S N tR1 H) (succ (d1 + d2)) pos hA htR1H_t)
  have sp2 := poly_div_spec q F R S N G d1 (polySub q F N A (jetMul q F R S N tR1 H)) (succ d2)
    hq hF hR hG hAtR1H_t hd_succ
  let R2 := polyDivR q F R S N G d1 (polySub q F N A (jetMul q F R S N tR1 H)) (succ d2)
  have htDH_t : Γ ⊢[PRAAx] polyTrunc q F N tDH (succ d2) ≐ tDH := sp2.andE₁
  have hR2_t : Γ ⊢[PRAAx] polyTrunc q F N R2 d1 ≐ R2 := sp2.andE₂.andE₁
  have hAtR1H_eq : Γ ⊢[PRAAx] polySub q F N A (jetMul q F R S N tR1 H) ≐
      jetAdd q F N (jetMul q F R S N tDH G) R2 := sp2.andE₂.andE₂
  have hdH_eq : Γ ⊢[PRAAx] dH ≐ jetAct q F R S N ζ tDH := by
    have hEsub : Γ ⊢[PRAAx] polySub q F N (hfStepE q F R S N P G H) (jetMul q F R S N R1 H) ≐
        jetAct q F R S N ζ (polySub q F N A (jetMul q F R S N tR1 H)) := by
      refine (poly_sub_congr q F N hE ((jet_mul_congr q F R S N hR1_eq (.eqRefl H)).eqTrans
        (jet_act_mul q F R S N ζ tR1 H hq hF hR))).eqTrans ?_
      exact (poly_act_sub_poly q F R S N ζ A (jetMul q F R S N tR1 H) pos hF).eqSymm
    exact (poly_div_congr q F R S N d1 (succ d2) (.eqRefl G) hEsub).andE₁.eqTrans
      (poly_divQ_act q F R S N G d1 ζ _ (succ d2) hq hF hR hG hAtR1H_t hd_succ)
  have hH'_t : Γ ⊢[PRAAx] polyTrunc q F N H' (succ d2) ≐ H' :=
    poly_trunc_add q F N H dH (succ d2) pos hH
      ((poly_trunc_congr q F N hdH_eq (.eqRefl _)).eqTrans
        ((poly_trunc_act q F R S N ζ tDH (succ d2) pos htDH_t).eqTrans hdH_eq.eqSymm))
  -- Division 3: `B * A = QB * G + RB`
  have hBA_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N B A) (d1 + (d1 + two * d2)) ≐
      jetMul q F R S N B A :=
    (poly_trunc_congr q F N (.eqRefl _)
        (by ipra_ring : Γ ⊢[PRAAx] d1 + (d1 + two * d2) ≐ (d1 + d2) + (d1 + d2))).eqTrans
      (poly_trunc_mul_succ_right q F R S N B A (d1 + d2) (d1 + d2) pos hB hA)
  have spB := poly_div_spec q F R S N G d1 (jetMul q F R S N B A) (d1 + two * d2) hq hF hR hG hBA_t hd_full
  let QB := polyDivQ q F R S N G d1 (jetMul q F R S N B A) (d1 + two * d2)
  let RB := polyDivR q F R S N G d1 (jetMul q F R S N B A) (d1 + two * d2)
  have hQB_t : Γ ⊢[PRAAx] polyTrunc q F N QB (d1 + two * d2) ≐ QB := spB.andE₁
  have hRB_t : Γ ⊢[PRAAx] polyTrunc q F N RB d1 ≐ RB := spB.andE₂.andE₁
  -- Identifying `R2 = -(ζ • RB)` via `poly_div_unique` at length `d1 + 2 * d2`
  have hR2_id : Γ ⊢[PRAAx] R2 ≐ polyNeg q F N (jetAct q F R S N ζ RB) := by
    let Q3 := polySub q F N (jetAdd q F N (jetMul q F R S N U A) (jetMul q F R S N tQ1 H))
      (jetAct q F R S N ζ QB)
    let R3 := polyNeg q F N (jetAct q F R S N ζ RB)
    have htDH_big : Γ ⊢[PRAAx] polyTrunc q F N tDH (d1 + two * d2) ≐ tDH :=
      poly_trunc_mono q F N tDH (succ d2) (d1 + two * d2) pos htDH_t
        (le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add hd1 (le_add_right d2 d2)))
    have hUA_big : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N U A) (d1 + two * d2) ≐
        jetMul q F R S N U A :=
      (poly_trunc_congr q F N (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] d1 + two * d2 ≐ d2 + (d1 + d2))).eqTrans
        (poly_trunc_mul_succ_right q F R S N U A d2 (d1 + d2) pos hU hA)
    have htQ1H_big : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N tQ1 H) (d1 + two * d2) ≐
        jetMul q F R S N tQ1 H :=
      (poly_trunc_congr q F N (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] d1 + two * d2 ≐ (d1 + d2) + d2)).eqTrans
        (poly_trunc_mul_succ_right q F R S N tQ1 H (d1 + d2) d2 pos htQ1_t hH)
    have hQ3_t : Γ ⊢[PRAAx] polyTrunc q F N Q3 (d1 + two * d2) ≐ Q3 :=
      poly_trunc_sub q F N _ _ (d1 + two * d2) pos
        (poly_trunc_add q F N _ _ (d1 + two * d2) pos hUA_big htQ1H_big)
        (poly_trunc_act q F R S N ζ QB (d1 + two * d2) pos hQB_t)
    have hR3_t : Γ ⊢[PRAAx] polyTrunc q F N R3 d1 ≐ R3 :=
      poly_trunc_neg q F N _ d1 pos (poly_trunc_act q F R S N ζ RB d1 pos hRB_t)
    have heq_div : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N tDH G) R2 ≐
        jetAdd q F N (jetMul q F R S N Q3 G) R3 := by
      have h1sum : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
          jetAdd q F N (jetAct q F R S N ζ B) (jetUnit q F R S N) :=
        poly_add_of_sub_eq q F N _ (jetUnit q F R S N) (jetAct q F R S N ζ B) pos
          (poly_add_red q F N _ _ pos (poly_mul_red q F R S N U G pos) (poly_mul_red q F R S N V H pos))
          h1_red hEB
      have hLHS_mul : Γ ⊢[PRAAx] jetMul q F R S N (jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H)) A ≐
          jetAdd q F N (jetAct q F R S N ζ (jetMul q F R S N B A)) A :=
        (jet_mul_congr q F R S N h1sum (.eqRefl A)).eqTrans
          ((jet_add_mul q F R S N (jetAct q F R S N ζ B) (jetUnit q F R S N) A pos).eqTrans
            (jet_add_congr q F N (jet_act_mul q F R S N ζ B A hq hF hR)
              (poly_unit_mul_of_red q F R S N A hq hF hR hA_red)))
      have hUA_tQ1H : Γ ⊢[PRAAx] jetMul q F R S N (jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H)) A ≐
          jetAdd q F N (jetMul q F R S N (jetAdd q F N (jetMul q F R S N U A) (jetMul q F R S N tQ1 H)) G)
            (jetMul q F R S N tR1 H) := by
        have hUGA : Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N U G) A ≐
            jetMul q F R S N (jetMul q F R S N U A) G :=
          (jet_mul_assoc q F R S N U G A hq hF hR).eqTrans
            ((jet_mul_congr q F R S N (.eqRefl U) (jet_mul_comm q F R S N G A pos hF)).eqTrans
              ((jet_mul_assoc q F R S N U A G hq hF hR).eqSymm))
        have hVHA : Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N V H) A ≐
            jetAdd q F N (jetMul q F R S N (jetMul q F R S N tQ1 H) G) (jetMul q F R S N tR1 H) := by
          have hva1 := (jet_mul_assoc q F R S N V H A hq hF hR).eqTrans
            ((jet_mul_congr q F R S N (.eqRefl V) (jet_mul_comm q F R S N H A pos hF)).eqTrans
              ((jet_mul_assoc q F R S N V A H hq hF hR).eqSymm))
          refine hva1.eqTrans ((jet_mul_congr q F R S N hVA_eq (.eqRefl H)).eqTrans ?_)
          refine (jet_add_mul q F R S N (jetMul q F R S N tQ1 G) tR1 H pos).eqTrans ?_
          refine jet_add_congr q F N ?_ (.eqRefl _)
          exact (jet_mul_assoc q F R S N tQ1 G H hq hF hR).eqTrans
            ((jet_mul_congr q F R S N (.eqRefl tQ1) (jet_mul_comm q F R S N G H pos hF)).eqTrans
              (jet_mul_assoc q F R S N tQ1 H G hq hF hR).eqSymm)
        refine (jet_add_mul q F R S N (jetMul q F R S N U G) (jetMul q F R S N V H) A pos).eqTrans ?_
        refine (jet_add_congr q F N hUGA hVHA).eqTrans ?_
        exact (jet_add_assoc q F N _ _ _ pos).eqSymm.eqTrans
          (jet_add_congr q F N (jet_add_mul q F R S N _ _ G pos).eqSymm (.eqRefl _))
      have hA_eq_mid : Γ ⊢[PRAAx]
          jetAdd q F N (jetMul q F R S N (jetAdd q F N (jetMul q F R S N U A) (jetMul q F R S N tQ1 H)) G)
            (jetMul q F R S N tR1 H) ≐
          jetAdd q F N (jetAdd q F N (jetMul q F R S N (jetAct q F R S N ζ QB) G)
            (jetAct q F R S N ζ RB)) A := by
        refine hUA_tQ1H.eqSymm.eqTrans (hLHS_mul.eqTrans (jet_add_congr q F N ?_ (.eqRefl A)))
        exact (jet_act_congr q F R S N (.eqRefl ζ) spB.andE₂.andE₂).eqTrans
          ((poly_act_add_poly q F R S N ζ (jetMul q F R S N QB G) RB pos).eqTrans
            (jet_add_congr q F N (jet_act_mul q F R S N ζ QB G hq hF hR).eqSymm (.eqRefl _)))
      have hA_sub_RHS : Γ ⊢[PRAAx] polySub q F N A (jetMul q F R S N tR1 H) ≐
          jetAdd q F N (jetMul q F R S N Q3 G) R3 := by
        let big := jetMul q F R S N (jetAdd q F N (jetMul q F R S N U A) (jetMul q F R S N tQ1 H)) G
        let rem := jetMul q F R S N tR1 H
        let zQB := jetMul q F R S N (jetAct q F R S N ζ QB) G
        let zRB := jetAct q F R S N ζ RB
        have hstepA : Γ ⊢[PRAAx] A ≐ polySub q F N (jetAdd q F N big rem) (jetAdd q F N zQB zRB) := by
          refine (poly_add_sub_cancel q F N A (jetAdd q F N zQB zRB) pos hA_red
            (poly_add_red q F N zQB zRB pos (poly_mul_red q F R S N _ G pos)
              (poly_act_red q F R S N ζ RB pos))).eqSymm.eqTrans ?_
          exact poly_sub_congr q F N ((jet_add_comm q F N A (jetAdd q F N zQB zRB)).eqTrans hA_eq_mid.eqSymm)
            (.eqRefl _)
        have hstepB : Γ ⊢[PRAAx] polySub q F N A rem ≐
            polySub q F N big (jetAdd q F N zQB zRB) := by
          refine (poly_sub_congr q F N hstepA (.eqRefl rem)).eqTrans ?_
          refine (jet_add_assoc q F N (jetAdd q F N big rem) (polyNeg q F N (jetAdd q F N zQB zRB))
            (polyNeg q F N rem) pos).eqTrans ?_
          refine (jet_add_congr q F N (.eqRefl _) (jet_add_comm q F N _ _)).eqTrans ?_
          refine (jet_add_assoc q F N (jetAdd q F N big rem) (polyNeg q F N rem)
            (polyNeg q F N (jetAdd q F N zQB zRB)) pos).eqSymm.eqTrans ?_
          exact jet_add_congr q F N (poly_add_sub_cancel q F N big rem pos
            (poly_mul_red q F R S N _ G pos) (poly_mul_red q F R S N tR1 H pos)) (.eqRefl _)
        have hstepC : Γ ⊢[PRAAx] polySub q F N big (jetAdd q F N zQB zRB) ≐
            jetAdd q F N (jetMul q F R S N Q3 G) R3 :=
          (poly_sub_congr q F N (poly_add_zero q F N big pos
              (poly_mul_red q F R S N _ G pos)).eqSymm (.eqRefl _)).eqTrans
            ((poly_add_sub_add q F N big (jetZero q F N) zQB zRB pos).eqSymm.eqTrans
              (jet_add_congr q F N (poly_mul_sub_left q F R S N _ (jetAct q F R S N ζ QB) G pos).eqSymm
                (poly_zero_sub q F N zRB pos)))
        exact hstepB.eqTrans hstepC
      exact hAtR1H_eq.eqSymm.eqTrans hA_sub_RHS
    exact (poly_div_unique q F R S N G tDH R2 Q3 R3 (d1 + two * d2) d1 hq hF hR hG
      htDH_big hQ3_t hR2_t hR3_t (le_congr (add_comm d1 _) (.eqRefl N) hd_full) heq_div).andE₂
  -- `polyTrunc A' (succ (d1 + d2)) ≐ A'`
  have hA'_t : Γ ⊢[PRAAx] polyTrunc q F N A' (succ (d1 + d2)) ≐ A' := by
    have hRB_big := poly_trunc_mono q F N RB d1 (succ (d1 + d2)) pos hRB_t
      (le_trans (le_add_right d1 d2) (le_succ_self (d1 + d2)))
    have htRH_big : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N tR1 tDH) (succ (d1 + d2)) ≐
        jetMul q F R S N tR1 tDH :=
      poly_trunc_mono q F N _ (d1 + d2) (succ (d1 + d2)) pos
        (poly_trunc_mul_succ_right q F R S N tR1 tDH d1 d2 pos htR1_t htDH_t) (le_succ_self _)
    exact poly_trunc_neg q F N _ (succ (d1 + d2)) pos
      (poly_trunc_add q F N _ _ (succ (d1 + d2)) pos hRB_big htRH_big)
  -- Quadratic defect `P - G' * H' = (ζ * ζ) • A'`
  have hE'_eq : Γ ⊢[PRAAx] polySub q F N P (jetMul q F R S N G' H') ≐
      jetAct q F R S N (coeffMul q F R S ζ ζ) A' := by
    have hSub3 : Γ ⊢[PRAAx] polySub q F N P (jetMul q F R S N G' H') ≐
        polySub q F N
          (polySub q F N (polySub q F N (hfStepE q F R S N P G H) (jetMul q F R S N R1 H))
            (jetMul q F R S N dH G))
          (jetMul q F R S N R1 dH) := by
      have hmul_exp : Γ ⊢[PRAAx] jetMul q F R S N G' H' ≐
          jetAdd q F N
            (jetAdd q F N (jetAdd q F N (jetMul q F R S N G H) (jetMul q F R S N R1 H))
              (jetMul q F R S N dH G))
            (jetMul q F R S N R1 dH) := by
        have h1 := jet_add_mul q F R S N G R1 H' pos
        have h2 := jet_mul_add q F R S N G H dH pos
        have h3 := jet_mul_add q F R S N R1 H dH pos
        refine h1.eqTrans ((jet_add_congr q F N h2 h3).eqTrans ?_)
        refine (jet_add_assoc q F N _ _ _ pos).eqTrans ?_
        refine (jet_add_congr q F N (.eqRefl _)
          ((jet_add_assoc q F N _ _ _ pos).eqSymm.eqTrans
            ((jet_add_congr q F N (jet_add_comm q F N (jetMul q F R S N G dH) (jetMul q F R S N R1 H))
              (.eqRefl _)).eqTrans (jet_add_assoc q F N _ (jetMul q F R S N G dH) _ pos)))).eqTrans ?_
        refine (jet_add_assoc q F N _ _ _ pos).eqSymm.eqTrans ?_
        refine (jet_add_assoc q F N (jetAdd q F N (jetMul q F R S N G H) (jetMul q F R S N R1 H))
          (jetMul q F R S N G dH) (jetMul q F R S N R1 dH) pos).eqSymm.eqTrans ?_
        exact jet_add_congr q F N (jet_add_congr q F N (.eqRefl _)
          (jet_mul_comm q F R S N G dH pos hF)) (.eqRefl _)
      refine (poly_sub_congr q F N (.eqRefl P) hmul_exp).eqTrans ?_
      refine (poly_sub_add_assoc q F N P _ _ pos).eqTrans ?_
      refine poly_sub_congr q F N ?_ (.eqRefl _)
      refine (poly_sub_add_assoc q F N P _ _ pos).eqTrans ?_
      exact poly_sub_congr q F N (poly_sub_add_assoc q F N P _ _ pos) (.eqRefl _)
    have hE_diff : Γ ⊢[PRAAx]
        polySub q F N (polySub q F N (hfStepE q F R S N P G H) (jetMul q F R S N R1 H))
          (jetMul q F R S N dH G) ≐
        jetAct q F R S N (coeffMul q F R S ζ ζ) (polyNeg q F N RB) := by
      have hLHS1 : Γ ⊢[PRAAx]
          polySub q F N (hfStepE q F R S N P G H) (jetMul q F R S N R1 H) ≐
          jetAct q F R S N ζ (polySub q F N A (jetMul q F R S N tR1 H)) := by
        refine (poly_sub_congr q F N hE ((jet_mul_congr q F R S N hR1_eq (.eqRefl H)).eqTrans
          (jet_act_mul q F R S N ζ tR1 H hq hF hR))).eqTrans ?_
        exact (poly_act_sub_poly q F R S N ζ A _ pos hF).eqSymm
      have hdHG_act : Γ ⊢[PRAAx] jetMul q F R S N dH G ≐
          jetAct q F R S N ζ (jetMul q F R S N tDH G) :=
        (jet_mul_congr q F R S N hdH_eq (.eqRefl G)).eqTrans
          (jet_act_mul q F R S N ζ tDH G hq hF hR)
      refine (poly_sub_congr q F N hLHS1 hdHG_act).eqTrans ?_
      refine (poly_act_sub_poly q F R S N ζ _ (jetMul q F R S N tDH G) pos hF).eqSymm.eqTrans ?_
      have hR2_diff : Γ ⊢[PRAAx]
          polySub q F N (polySub q F N A (jetMul q F R S N tR1 H)) (jetMul q F R S N tDH G) ≐ R2 :=
        (poly_sub_congr q F N (hAtR1H_eq.eqTrans (jet_add_comm q F N (jetMul q F R S N tDH G) R2)) (.eqRefl _)).eqTrans
          (poly_add_sub_cancel q F N R2 (jetMul q F R S N tDH G) pos
            (poly_red_of_trunc q F N R2 d1 pos hR2_t) (poly_mul_red q F R S N tDH G pos))
      refine (jet_act_congr q F R S N (.eqRefl ζ) (hR2_diff.eqTrans hR2_id)).eqTrans ?_
      exact (poly_act_neg_poly q F R S N ζ (jetAct q F R S N ζ RB) pos hF).eqTrans
        ((poly_neg_congr q F N (jet_act_pair q F R S N ζ ζ RB hq hF hR)).eqTrans
          (poly_act_neg_poly q F R S N (coeffMul q F R S ζ ζ) RB pos hF).eqSymm)
    have hR1dH_act : Γ ⊢[PRAAx] jetMul q F R S N R1 dH ≐
        jetAct q F R S N (coeffMul q F R S ζ ζ) (jetMul q F R S N tR1 tDH) :=
      (jet_mul_congr q F R S N hR1_eq hdH_eq).eqTrans
        (poly_act_mul_act q F R S N ζ tR1 ζ tDH hq hF hR)
    refine hSub3.eqTrans ((poly_sub_congr q F N hE_diff hR1dH_act).eqTrans ?_)
    refine (poly_act_sub_poly q F R S N (coeffMul q F R S ζ ζ) (polyNeg q F N RB) _ pos hF).eqSymm.eqTrans ?_
    exact jet_act_congr q F R S N (.eqRefl _) (poly_neg_add q F N RB (jetMul q F R S N tR1 tDH) pos).eqSymm
  exact .andI hG'_monic (.andI hH'_t (.andI hA'_t (.andI hR1_eq (.andI hdH_eq hE'_eq))))

private theorem hf_step2_reorg
    (q F R S N U G' ζ W0 Q5 R5 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) :
    let ζ2 := coeffMul q F R S ζ ζ
    let Q6 := jetAdd q F N (polySub q F N U (jetAct q F R S N ζ W0)) (jetAct q F R S N ζ2 Q5)
    let zQ5G := jetMul q F R S N (jetAct q F R S N ζ2 Q5) G'
    let zW0G := jetMul q F R S N (jetAct q F R S N ζ W0) G'
    let UG' := jetMul q F R S N U G'
    Γ ⊢[PRAAx]
      jetAdd q F N UG' (polySub q F N (jetAdd q F N zQ5G R5) zW0G) ≐
        jetAdd q F N (jetMul q F R S N Q6 G') R5 := by
  intro ζ2 Q6 zQ5G zW0G UG'
  have pos := le_trans Common.one_le_two hq
  refine (jet_add_congr q F N (.eqRefl UG') (jet_add_comm q F N (jetAdd q F N zQ5G R5) (polyNeg q F N zW0G))).eqTrans ?_
  refine (jet_add_assoc q F N UG' (polyNeg q F N zW0G) (jetAdd q F N zQ5G R5) pos).eqSymm.eqTrans ?_
  refine (jet_add_assoc q F N (polySub q F N UG' zW0G) zQ5G R5 pos).eqSymm.eqTrans ?_
  exact jet_add_congr q F N
    ((jet_add_congr q F N (poly_mul_sub_left q F R S N U (jetAct q F R S N ζ W0) G' pos).eqSymm
        (.eqRefl zQ5G)).eqTrans
      (jet_add_mul q F R S N (polySub q F N U (jetAct q F R S N ζ W0)) (jetAct q F R S N ζ2 Q5) G' pos).eqSymm)
    (.eqRefl R5)

private theorem hf_step2_quadratic [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d1 d2 G H U V ζ A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B (d1 + d2) ≐ B)
    (hEB : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H)) (jetUnit q F R S N) ≐
      jetAct q F R S N ζ B)
    (hG'_monic : Γ ⊢[PRAAx] polyMonic q F R S N (hfStepG q F R S N P d1 d2 G H V) d1)
    (hH'_t : Γ ⊢[PRAAx] polyTrunc q F N (hfStepH q F R S N P d1 d2 G H V) (succ d2) ≐
      hfStepH q F R S N P d1 d2 G H V)
    (hR1_eq : Γ ⊢[PRAAx] hfStepR1 q F R S N P d1 d2 G H V ≐
      jetAct q F R S N ζ (hfWitTildeR1 q F R S N d1 d2 G V A))
    (hdH_eq : Γ ⊢[PRAAx] hfStepDH q F R S N P d1 d2 G H V ≐
      jetAct q F R S N ζ (hfWitTildeDH q F R S N d1 d2 G H V A))
    (htR1_t : Γ ⊢[PRAAx] polyTrunc q F N (hfWitTildeR1 q F R S N d1 d2 G V A) d1 ≐
      hfWitTildeR1 q F R S N d1 d2 G V A)
    (htDH_t : Γ ⊢[PRAAx] polyTrunc q F N (hfWitTildeDH q F R S N d1 d2 G H V A) (succ d2) ≐
      hfWitTildeDH q F R S N d1 d2 G H V A) :
    let G' := hfStepG q F R S N P d1 d2 G H V
    let H' := hfStepH q F R S N P d1 d2 G H V
    let U' := hfStepU q F R S N P d1 d2 G H U V
    let V' := hfStepV q F R S N P d1 d2 G H U V
    let B' := hfWitB q F R S N d1 d2 G G' H U V A B
    Γ ⊢[PRAAx] polyTrunc q F N U' d2 ≐ U' ⋏
      polyTrunc q F N V' d1 ≐ V' ⋏
      polyTrunc q F N B' (d1 + d2) ≐ B' ⋏
      polySub q F N (jetAdd q F N (jetMul q F R S N U' G') (jetMul q F R S N V' H'))
        (jetUnit q F R S N) ≐ jetAct q F R S N (coeffMul q F R S ζ ζ) B' := by
  intro G' H' U' V' B'
  let R1 := hfStepR1 q F R S N P d1 d2 G H V
  let dH := hfStepDH q F R S N P d1 d2 G H V
  let tR1 := hfWitTildeR1 q F R S N d1 d2 G V A
  let tDH := hfWitTildeDH q F R S N d1 d2 G H V A
  let EB' := hfStepEB q F R S N P d1 d2 G H U V
  let R4 := hfStepR4 q F R S N P d1 d2 G H U V
  let B1 := hfWitB1 q F R S N d1 d2 G H U V A B
  have pos := le_trans Common.one_le_two hq
  have hd_va : Γ ⊢[PRAAx] le (d1 + (d1 + d2)) N := hf_bound_d1_sum d1 d2 N hN
  have hd_12 : Γ ⊢[PRAAx] le (d1 + d2) N :=
    le_trans (le_of_eq_add (d := d1 + d2) (by ipra_ring)) hN
  have hd_full : Γ ⊢[PRAAx] le (d1 + (d1 + two * d2)) N :=
    le_congr (by ipra_ring) (.eqRefl N) hN
  have h1_t : Γ ⊢[PRAAx] polyTrunc q F N (jetUnit q F R S N) d1 ≐ jetUnit q F R S N :=
    poly_trunc_unit q F R S N d1 hq hF hR hd1
  have h1_red := jet_unit_one q F R S N hq hF hR
  have hB1_t : Γ ⊢[PRAAx] polyTrunc q F N B1 (d1 + d2) ≐ B1 := by
    have hUtR1 : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N U tR1) (d1 + d2) ≐
        jetMul q F R S N U tR1 :=
      (poly_trunc_congr q F N (.eqRefl _) (add_comm d1 d2)).eqTrans
        (poly_trunc_mul q F R S N U tR1 d2 d1 pos hU htR1_t)
    have hVtDH : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N V tDH) (d1 + d2) ≐
        jetMul q F R S N V tDH :=
      poly_trunc_mul_succ_right q F R S N V tDH d1 d2 pos hV htDH_t
    exact poly_trunc_add q F N B _ (d1 + d2) pos hB (poly_trunc_add q F N _ _ (d1 + d2) pos hUtR1 hVtDH)
  have hEB'_eq : Γ ⊢[PRAAx] EB' ≐ jetAct q F R S N ζ B1 := by
    have hUG'_exp := jet_mul_add q F R S N U G R1 pos
    have hVH'_exp := jet_mul_add q F R S N V H dH pos
    have hSum : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G') (jetMul q F R S N V H') ≐
        jetAdd q F N (jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H))
          (jetAdd q F N (jetMul q F R S N U R1) (jetMul q F R S N V dH)) := by
      refine (jet_add_congr q F N hUG'_exp hVH'_exp).eqTrans ?_
      refine (jet_add_assoc q F N _ _ _ pos).eqTrans ?_
      refine (jet_add_congr q F N (.eqRefl _)
        ((jet_add_assoc q F N (jetMul q F R S N U R1) (jetMul q F R S N V H) (jetMul q F R S N V dH) pos).eqSymm.eqTrans
          ((jet_add_congr q F N (jet_add_comm q F N (jetMul q F R S N U R1) (jetMul q F R S N V H)) (.eqRefl _)).eqTrans
            (jet_add_assoc q F N (jetMul q F R S N V H) (jetMul q F R S N U R1) (jetMul q F R S N V dH) pos)))).eqTrans ?_
      exact (jet_add_assoc q F N _ _ _ pos).eqSymm
    have hSub_shift : Γ ⊢[PRAAx] EB' ≐
        jetAdd q F N
          (polySub q F N (jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H)) (jetUnit q F R S N))
          (jetAdd q F N (jetMul q F R S N U R1) (jetMul q F R S N V dH)) := by
      refine (poly_sub_congr q F N hSum (.eqRefl _)).eqTrans ?_
      refine (jet_add_assoc q F N _ _ _ pos).eqTrans ?_
      refine (jet_add_congr q F N (.eqRefl _) (jet_add_comm q F N _ _)).eqTrans ?_
      exact (jet_add_assoc q F N _ (polyNeg q F N (jetUnit q F R S N)) _ pos).eqSymm
    have hTail : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U R1) (jetMul q F R S N V dH) ≐
        jetAct q F R S N ζ (jetAdd q F N (jetMul q F R S N U tR1) (jetMul q F R S N V tDH)) :=
      (jet_add_congr q F N
          ((jet_mul_congr q F R S N (.eqRefl U) hR1_eq).eqTrans (poly_act_mul_right q F R S N U ζ tR1 hq hF hR))
          ((jet_mul_congr q F R S N (.eqRefl V) hdH_eq).eqTrans (poly_act_mul_right q F R S N V ζ tDH hq hF hR))).eqTrans
        (poly_act_add_poly q F R S N ζ _ _ pos).eqSymm
    exact hSub_shift.eqTrans ((jet_add_congr q F N hEB hTail).eqTrans (poly_act_add_poly q F R S N ζ B _ pos).eqSymm)
  -- Division 4: `V * B1 = tQ4 * G' + tR4`
  have hVB1_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N V B1) (d1 + (d1 + d2)) ≐
      jetMul q F R S N V B1 :=
    poly_trunc_mul q F R S N V B1 d1 (d1 + d2) pos hV hB1_t
  have sp4 := poly_div_spec q F R S N G' d1 (jetMul q F R S N V B1) (d1 + d2)
    hq hF hR hG'_monic hVB1_t hd_va
  let tQ4 := polyDivQ q F R S N G' d1 (jetMul q F R S N V B1) (d1 + d2)
  let tR4 := polyDivR q F R S N G' d1 (jetMul q F R S N V B1) (d1 + d2)
  have htQ4_t : Γ ⊢[PRAAx] polyTrunc q F N tQ4 (d1 + d2) ≐ tQ4 := sp4.andE₁
  have htR4_t : Γ ⊢[PRAAx] polyTrunc q F N tR4 d1 ≐ tR4 := sp4.andE₂.andE₁
  have hR4_eq : Γ ⊢[PRAAx] R4 ≐ jetAct q F R S N ζ tR4 := by
    have hVEB := (jet_mul_congr q F R S N (.eqRefl V) hEB'_eq).eqTrans
      (poly_act_mul_right q F R S N V ζ B1 hq hF hR)
    exact (poly_div_congr q F R S N d1 (d1 + d2) (.eqRefl G') hVEB).andE₂.eqTrans
      (poly_divR_act q F R S N G' d1 ζ (jetMul q F R S N V B1) (d1 + d2) hq hF hR hG'_monic hVB1_t hd_va)
  have hR4_t : Γ ⊢[PRAAx] polyTrunc q F N R4 d1 ≐ R4 :=
    (poly_trunc_congr q F N hR4_eq (.eqRefl d1)).eqTrans
      ((poly_trunc_act q F R S N ζ tR4 d1 pos htR4_t).eqTrans hR4_eq.eqSymm)
  have hV'_t : Γ ⊢[PRAAx] polyTrunc q F N V' d1 ≐ V' :=
    poly_trunc_sub q F N V R4 d1 pos hV hR4_t
  -- Division 5: `1 - V' * H' = U' * G' + RU'`
  have h1V'H'_t : Γ ⊢[PRAAx] polyTrunc q F N (polySub q F N (jetUnit q F R S N) (jetMul q F R S N V' H')) (d1 + d2) ≐
      polySub q F N (jetUnit q F R S N) (jetMul q F R S N V' H') :=
    poly_trunc_sub q F N (jetUnit q F R S N) (jetMul q F R S N V' H') (d1 + d2) pos
      (poly_trunc_mono q F N _ d1 (d1 + d2) pos h1_t (le_add_right d1 d2))
      (poly_trunc_mul_succ_right q F R S N V' H' d1 d2 pos hV'_t hH'_t)
  have spU := poly_div_spec q F R S N G' d1
    (polySub q F N (jetUnit q F R S N) (jetMul q F R S N V' H')) d2 hq hF hR hG'_monic h1V'H'_t hd_12
  let RU' := polyDivR q F R S N G' d1
    (polySub q F N (jetUnit q F R S N) (jetMul q F R S N V' H')) d2
  have hU'_t : Γ ⊢[PRAAx] polyTrunc q F N U' d2 ≐ U' := spU.andE₁
  have hRU'_t : Γ ⊢[PRAAx] polyTrunc q F N RU' d1 ≐ RU' := spU.andE₂.andE₁
  -- Division 6: `B1 * B1 = Q5 * G' + RB1`
  have hB1sq_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N B1 B1) (d1 + (d1 + two * d2)) ≐
      jetMul q F R S N B1 B1 :=
    (poly_trunc_congr q F N (.eqRefl _)
        (by ipra_ring : Γ ⊢[PRAAx] d1 + (d1 + two * d2) ≐ (d1 + d2) + (d1 + d2))).eqTrans
      (poly_trunc_mul q F R S N B1 B1 (d1 + d2) (d1 + d2) pos hB1_t hB1_t)
  have spB1 := poly_div_spec q F R S N G' d1 (jetMul q F R S N B1 B1) (d1 + two * d2)
    hq hF hR hG'_monic hB1sq_t hd_full
  let Q5 := polyDivQ q F R S N G' d1 (jetMul q F R S N B1 B1) (d1 + two * d2)
  let RB1 := polyDivR q F R S N G' d1 (jetMul q F R S N B1 B1) (d1 + two * d2)
  have hQ5_t : Γ ⊢[PRAAx] polyTrunc q F N Q5 (d1 + two * d2) ≐ Q5 := spB1.andE₁
  have hRB1_t : Γ ⊢[PRAAx] polyTrunc q F N RB1 d1 ≐ RB1 := spB1.andE₂.andE₁
  have hB'_t : Γ ⊢[PRAAx] polyTrunc q F N B' (d1 + d2) ≐ B' :=
    poly_trunc_mono q F N B' d1 (d1 + d2) pos
      (poly_trunc_neg q F N RB1 d1 pos hRB1_t) (le_add_right d1 d2)
  -- Identify `RU' = (ζ * ζ) • RB1` via `poly_div_unique` for `G'` at `k = d1 + 2 * d2`
  have hRU'_id : Γ ⊢[PRAAx] RU' ≐ jetAct q F R S N (coeffMul q F R S ζ ζ) RB1 := by
    let W0 := jetAdd q F N (jetMul q F R S N B1 U) (jetMul q F R S N tQ4 H')
    let Q6 := jetAdd q F N (polySub q F N U (jetAct q F R S N ζ W0))
      (jetAct q F R S N (coeffMul q F R S ζ ζ) Q5)
    let R5 := jetAct q F R S N (coeffMul q F R S ζ ζ) RB1
    have hU'_big : Γ ⊢[PRAAx] polyTrunc q F N U' (d1 + two * d2) ≐ U' :=
      poly_trunc_mono q F N U' d2 (d1 + two * d2) pos hU'_t
        (le_congr (zero_add d2) (by ipra_ring) (Common.add_le_add (zero_le d1) (le_add_right d2 d2)))
    have hU_big : Γ ⊢[PRAAx] polyTrunc q F N U (d1 + two * d2) ≐ U :=
      poly_trunc_mono q F N U d2 (d1 + two * d2) pos hU
        (le_congr (zero_add d2) (by ipra_ring) (Common.add_le_add (zero_le d1) (le_add_right d2 d2)))
    have hB1U_big : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N B1 U) (d1 + two * d2) ≐
        jetMul q F R S N B1 U :=
      (poly_trunc_congr q F N (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] d1 + two * d2 ≐ (d1 + d2) + d2)).eqTrans
        (poly_trunc_mul q F R S N B1 U (d1 + d2) d2 pos hB1_t hU)
    have htQ4H'_big : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N tQ4 H') (d1 + two * d2) ≐
        jetMul q F R S N tQ4 H' :=
      (poly_trunc_congr q F N (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] d1 + two * d2 ≐ (d1 + d2) + d2)).eqTrans
        (poly_trunc_mul_succ_right q F R S N tQ4 H' (d1 + d2) d2 pos htQ4_t hH'_t)
    have hQ6_t : Γ ⊢[PRAAx] polyTrunc q F N Q6 (d1 + two * d2) ≐ Q6 :=
      poly_trunc_add q F N _ _ (d1 + two * d2) pos
        (poly_trunc_sub q F N U _ (d1 + two * d2) pos hU_big
          (poly_trunc_act q F R S N ζ W0 (d1 + two * d2) pos
            (poly_trunc_add q F N _ _ (d1 + two * d2) pos hB1U_big htQ4H'_big)))
        (poly_trunc_act q F R S N (coeffMul q F R S ζ ζ) Q5 (d1 + two * d2) pos hQ5_t)
    have hR5_t : Γ ⊢[PRAAx] polyTrunc q F N R5 d1 ≐ R5 :=
      poly_trunc_act q F R S N (coeffMul q F R S ζ ζ) RB1 d1 pos hRB1_t
    have heq_div : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U' G') RU' ≐
        jetAdd q F N (jetMul q F R S N Q6 G') R5 := by
      have hV'H' : Γ ⊢[PRAAx] jetMul q F R S N V' H' ≐
          polySub q F N (jetMul q F R S N V H') (jetAct q F R S N ζ (jetMul q F R S N tR4 H')) :=
        (poly_mul_sub_left q F R S N V R4 H' pos).eqTrans
          (poly_sub_congr q F N (.eqRefl _)
            ((jet_mul_congr q F R S N hR4_eq (.eqRefl H')).eqTrans
              (jet_act_mul q F R S N ζ tR4 H' hq hF hR)))
      have hUG_VH : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G') (jetMul q F R S N V H') ≐
          jetAdd q F N (jetAct q F R S N ζ B1) (jetUnit q F R S N) :=
        poly_add_of_sub_eq q F N _ (jetUnit q F R S N) (jetAct q F R S N ζ B1) pos
          (poly_add_red q F N _ _ pos (poly_mul_red q F R S N U G' pos) (poly_mul_red q F R S N V H' pos))
          h1_red hEB'_eq
      have h1VH_old : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N) (jetMul q F R S N V H') ≐
          polySub q F N (jetMul q F R S N U G') (jetAct q F R S N ζ B1) := by
        have hVH_eq := poly_sub_of_add_eq q F N (jetMul q F R S N V H') (jetMul q F R S N U G')
          (jetAdd q F N (jetAct q F R S N ζ B1) (jetUnit q F R S N)) pos
          (poly_mul_red q F R S N V H' pos) (poly_mul_red q F R S N U G' pos)
          ((jet_add_comm q F N _ _).eqTrans hUG_VH)
        refine (poly_sub_congr q F N (.eqRefl _) hVH_eq).eqTrans ?_
        refine (poly_sub_sub_right q F N (jetUnit q F R S N)
          (jetAdd q F N (jetAct q F R S N ζ B1) (jetUnit q F R S N))
          (jetMul q F R S N U G') pos (poly_mul_red q F R S N U G' pos)).eqTrans ?_
        have h1_sub : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
            (jetAdd q F N (jetAct q F R S N ζ B1) (jetUnit q F R S N)) ≐
            polyNeg q F N (jetAct q F R S N ζ B1) := by
          refine (poly_sub_add_assoc q F N (jetUnit q F R S N) (jetAct q F R S N ζ B1)
            (jetUnit q F R S N) pos).eqTrans ?_
          refine (jet_add_assoc q F N (jetUnit q F R S N) (polyNeg q F N (jetAct q F R S N ζ B1))
            (polyNeg q F N (jetUnit q F R S N)) pos).eqTrans ?_
          refine (jet_add_congr q F N (.eqRefl _) (jet_add_comm q F N _ _)).eqTrans ?_
          refine (jet_add_assoc q F N (jetUnit q F R S N) (polyNeg q F N (jetUnit q F R S N))
            (polyNeg q F N (jetAct q F R S N ζ B1)) pos).eqSymm.eqTrans ?_
          exact (jet_add_congr q F N (poly_sub_self q F N (jetUnit q F R S N) pos h1_red) (.eqRefl _)).eqTrans
            (poly_zero_add q F N _ pos (poly_neg_red q F N (jetAct q F R S N ζ B1) pos))
        exact (jet_add_congr q F N h1_sub (.eqRefl _)).eqTrans (jet_add_comm q F N _ _)
      have h1V'H' : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N) (jetMul q F R S N V' H') ≐
          jetAdd q F N
            (polySub q F N (jetMul q F R S N U G') (jetAct q F R S N ζ B1))
            (jetAct q F R S N ζ (jetMul q F R S N tR4 H')) :=
        (poly_sub_congr q F N (.eqRefl _) hV'H').eqTrans
          ((poly_sub_sub_right q F N (jetUnit q F R S N) (jetMul q F R S N V H')
              (jetAct q F R S N ζ (jetMul q F R S N tR4 H')) pos
              (poly_act_red q F R S N ζ _ pos)).eqTrans
            (jet_add_congr q F N h1VH_old (.eqRefl _)))
      have htR4H' : Γ ⊢[PRAAx] jetMul q F R S N tR4 H' ≐
          polySub q F N (jetAdd q F N B1 (jetAct q F R S N ζ (jetMul q F R S N B1 B1)))
            (jetMul q F R S N W0 G') := by
        have htR4_eq := poly_sub_of_add_eq q F N tR4 (jetMul q F R S N tQ4 G') (jetMul q F R S N V B1) pos
          (poly_red_of_trunc q F N tR4 d1 pos htR4_t) (poly_mul_red q F R S N tQ4 G' pos)
          ((jet_add_comm q F N _ _).eqTrans sp4.andE₂.andE₂.eqSymm)
        have htR4H_1 : Γ ⊢[PRAAx] jetMul q F R S N tR4 H' ≐
            polySub q F N (jetMul q F R S N (jetMul q F R S N V H') B1)
              (jetMul q F R S N (jetMul q F R S N tQ4 H') G') := by
          have h1 := (jet_mul_congr q F R S N htR4_eq (.eqRefl H')).eqTrans
            (poly_mul_sub_left q F R S N (jetMul q F R S N V B1) (jetMul q F R S N tQ4 G') H' pos)
          have hL : Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N V B1) H' ≐
              jetMul q F R S N (jetMul q F R S N V H') B1 :=
            (jet_mul_assoc q F R S N V B1 H' hq hF hR).eqTrans
              ((jet_mul_congr q F R S N (.eqRefl V) (jet_mul_comm q F R S N B1 H' pos hF)).eqTrans
                (jet_mul_assoc q F R S N V H' B1 hq hF hR).eqSymm)
          have hR_ : Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N tQ4 G') H' ≐
              jetMul q F R S N (jetMul q F R S N tQ4 H') G' :=
            (jet_mul_assoc q F R S N tQ4 G' H' hq hF hR).eqTrans
              ((jet_mul_congr q F R S N (.eqRefl tQ4) (jet_mul_comm q F R S N G' H' pos hF)).eqTrans
                (jet_mul_assoc q F R S N tQ4 H' G' hq hF hR).eqSymm)
          exact h1.eqTrans (poly_sub_congr q F N hL hR_)
        have hVH'_val : Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N V H') B1 ≐
            polySub q F N (jetAdd q F N B1 (jetAct q F R S N ζ (jetMul q F R S N B1 B1)))
              (jetMul q F R S N (jetMul q F R S N B1 U) G') := by
          have hVH'_eq := poly_sub_of_add_eq q F N (jetMul q F R S N V H') (jetMul q F R S N U G')
            (jetAdd q F N (jetAct q F R S N ζ B1) (jetUnit q F R S N)) pos
            (poly_mul_red q F R S N V H' pos) (poly_mul_red q F R S N U G' pos)
            ((jet_add_comm q F N _ _).eqTrans hUG_VH)
          refine (jet_mul_congr q F R S N hVH'_eq (.eqRefl B1)).eqTrans ?_
          refine (poly_mul_sub_left q F R S N _ _ B1 pos).eqTrans ?_
          have hLeft : Γ ⊢[PRAAx]
              jetMul q F R S N (jetAdd q F N (jetAct q F R S N ζ B1) (jetUnit q F R S N)) B1 ≐
              jetAdd q F N B1 (jetAct q F R S N ζ (jetMul q F R S N B1 B1)) :=
            (jet_add_mul q F R S N (jetAct q F R S N ζ B1) (jetUnit q F R S N) B1 pos).eqTrans
              ((jet_add_comm q F N _ _).eqTrans (jet_add_congr q F N
                (poly_unit_mul_of_red q F R S N B1 hq hF hR (poly_red_of_trunc q F N B1 (d1 + d2) pos hB1_t))
                (jet_act_mul q F R S N ζ B1 B1 hq hF hR)))
          have hRight : Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N U G') B1 ≐
              jetMul q F R S N (jetMul q F R S N B1 U) G' :=
            (jet_mul_assoc q F R S N U G' B1 hq hF hR).eqTrans
              ((jet_mul_congr q F R S N (.eqRefl U) (jet_mul_comm q F R S N G' B1 pos hF)).eqTrans
                ((jet_mul_assoc q F R S N U B1 G' hq hF hR).eqSymm.eqTrans
                  (jet_mul_congr q F R S N (jet_mul_comm q F R S N U B1 pos hF) (.eqRefl G'))))
          exact poly_sub_congr q F N hLeft hRight
        refine htR4H_1.eqTrans ((poly_sub_congr q F N hVH'_val (.eqRefl _)).eqTrans ?_)
        refine (poly_sub_add_assoc q F N _ _ _ pos).eqSymm.eqTrans ?_
        exact poly_sub_congr q F N (.eqRefl _) (jet_add_mul q F R S N _ _ G' pos).eqSymm
      have hztR4H' : Γ ⊢[PRAAx] jetAct q F R S N ζ (jetMul q F R S N tR4 H') ≐
          jetAdd q F N (jetAct q F R S N ζ B1)
            (polySub q F N (jetAdd q F N (jetMul q F R S N (jetAct q F R S N (coeffMul q F R S ζ ζ) Q5) G') R5)
              (jetMul q F R S N (jetAct q F R S N ζ W0) G')) := by
        refine (jet_act_congr q F R S N (.eqRefl ζ) htR4H').eqTrans ?_
        refine (poly_act_sub_poly q F R S N ζ _ (jetMul q F R S N W0 G') pos hF).eqTrans ?_
        have h1_act := (poly_act_add_poly q F R S N ζ B1 _ pos).eqTrans
          (jet_add_congr q F N (.eqRefl _)
            ((jet_act_pair q F R S N ζ ζ (jetMul q F R S N B1 B1) hq hF hR).eqTrans
              ((jet_act_congr q F R S N (.eqRefl _) spB1.andE₂.andE₂).eqTrans
                ((poly_act_add_poly q F R S N (coeffMul q F R S ζ ζ) (jetMul q F R S N Q5 G') RB1 pos).eqTrans
                  (jet_add_congr q F N (jet_act_mul q F R S N _ Q5 G' hq hF hR).eqSymm (.eqRefl _))))))
        have h2_act := (jet_act_mul q F R S N ζ W0 G' hq hF hR).eqSymm
        refine (poly_sub_congr q F N h1_act h2_act).eqTrans ?_
        exact jet_add_assoc q F N (jetAct q F R S N ζ B1) _ (polyNeg q F N _) pos
      have hCancel : Γ ⊢[PRAAx]
          jetAdd q F N (polySub q F N (jetMul q F R S N U G') (jetAct q F R S N ζ B1))
            (jetAct q F R S N ζ (jetMul q F R S N tR4 H')) ≐
          jetAdd q F N (jetMul q F R S N Q6 G') R5 := by
        let zB1 := jetAct q F R S N ζ B1
        let zQ5G := jetMul q F R S N (jetAct q F R S N (coeffMul q F R S ζ ζ) Q5) G'
        let zW0G := jetMul q F R S N (jetAct q F R S N ζ W0) G'
        let UG' := jetMul q F R S N U G'
        have hCancel_zB1 : Γ ⊢[PRAAx]
            jetAdd q F N (polySub q F N UG' zB1)
              (jetAdd q F N zB1 (polySub q F N (jetAdd q F N zQ5G R5) zW0G)) ≐
            jetAdd q F N UG' (polySub q F N (jetAdd q F N zQ5G R5) zW0G) := by
          refine (jet_add_assoc q F N (polySub q F N UG' zB1) zB1 _ pos).eqSymm.eqTrans ?_
          exact jet_add_congr q F N
            (poly_sub_add_cancel q F N UG' zB1 pos (poly_mul_red q F R S N U G' pos)
              (poly_act_red q F R S N ζ B1 pos)) (.eqRefl _)
        have hReorg : Γ ⊢[PRAAx]
            jetAdd q F N UG' (polySub q F N (jetAdd q F N zQ5G R5) zW0G) ≐
            jetAdd q F N (jetMul q F R S N Q6 G') R5 :=
          hf_step2_reorg q F R S N U G' ζ W0 Q5 R5 hq
        exact (jet_add_congr q F N (.eqRefl _) hztR4H').eqTrans (hCancel_zB1.eqTrans hReorg)
      exact spU.andE₂.andE₂.eqSymm.eqTrans (h1V'H'.eqTrans hCancel)
    exact (poly_div_unique q F R S N G' U' RU' Q6 R5 (d1 + two * d2) d1 hq hF hR hG'_monic
      hU'_big hQ6_t hRU'_t hR5_t (le_congr (add_comm d1 _) (.eqRefl N) hd_full) heq_div).andE₂
  have hUV_diff : Γ ⊢[PRAAx]
      polySub q F N (jetAdd q F N (jetMul q F R S N U' G') (jetMul q F R S N V' H'))
        (jetUnit q F R S N) ≐ polyNeg q F N RU' := by
    have h1eq : Γ ⊢[PRAAx] jetUnit q F R S N ≐
        jetAdd q F N (jetAdd q F N (jetMul q F R S N U' G') (jetMul q F R S N V' H')) RU' := by
      have hsub := poly_add_of_sub_eq q F N (jetUnit q F R S N) (jetMul q F R S N V' H')
        (jetAdd q F N (jetMul q F R S N U' G') RU') pos h1_red (poly_mul_red q F R S N V' H' pos)
        spU.andE₂.andE₂
      refine hsub.eqTrans ((jet_add_assoc q F N (jetMul q F R S N U' G') RU' (jetMul q F R S N V' H') pos).eqTrans ?_)
      exact (jet_add_congr q F N (.eqRefl _) (jet_add_comm q F N RU' _)).eqTrans
        (jet_add_assoc q F N _ _ RU' pos).eqSymm
    have hLHS_r := poly_add_red q F N _ _ pos (poly_mul_red q F R S N U' G' pos) (poly_mul_red q F R S N V' H' pos)
    refine (poly_sub_congr q F N (.eqRefl _) h1eq).eqTrans ?_
    refine (poly_sub_add_assoc q F N _ _ RU' pos).eqTrans ?_
    exact (poly_sub_congr q F N (poly_sub_self q F N _ pos hLHS_r) (.eqRefl _)).eqTrans
      (poly_zero_sub q F N RU' pos)
  have hEB'_final : Γ ⊢[PRAAx]
      polySub q F N (jetAdd q F N (jetMul q F R S N U' G') (jetMul q F R S N V' H'))
        (jetUnit q F R S N) ≐ jetAct q F R S N (coeffMul q F R S ζ ζ) B' :=
    hUV_diff.eqTrans ((poly_neg_congr q F N hRU'_id).eqTrans
      (poly_act_neg_poly q F R S N (coeffMul q F R S ζ ζ) RB1 pos hF).eqSymm)
  exact .andI hU'_t (.andI hV'_t (.andI hB'_t hEB'_final))

/-- Combined single quadratic Hensel step invariant preservation. -/
theorem hensel_factor_step_quadratic [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d1 d2 G H U V ζ A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ d2) ≐ H)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ (d1 + d2)) ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B (d1 + d2) ≐ B)
    (hE : Γ ⊢[PRAAx] polySub q F N P (jetMul q F R S N G H) ≐ jetAct q F R S N ζ A)
    (hEB : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H)) (jetUnit q F R S N) ≐
      jetAct q F R S N ζ B) :
    let G' := hfStepG q F R S N P d1 d2 G H V
    let H' := hfStepH q F R S N P d1 d2 G H V
    let U' := hfStepU q F R S N P d1 d2 G H U V
    let V' := hfStepV q F R S N P d1 d2 G H U V
    let R1 := hfStepR1 q F R S N P d1 d2 G H V
    let dH := hfStepDH q F R S N P d1 d2 G H V
    let tR1 := hfWitTildeR1 q F R S N d1 d2 G V A
    let tDH := hfWitTildeDH q F R S N d1 d2 G H V A
    let A' := hfWitA q F R S N d1 d2 G H V A B
    let B' := hfWitB q F R S N d1 d2 G G' H U V A B
    Γ ⊢[PRAAx] polyMonic q F R S N G' d1 ⋏
      polyTrunc q F N H' (succ d2) ≐ H' ⋏
      polyTrunc q F N U' d2 ≐ U' ⋏
      polyTrunc q F N V' d1 ≐ V' ⋏
      polyTrunc q F N A' (succ (d1 + d2)) ≐ A' ⋏
      polyTrunc q F N B' (d1 + d2) ≐ B' ⋏
      R1 ≐ jetAct q F R S N ζ tR1 ⋏
      dH ≐ jetAct q F R S N ζ tDH ⋏
      polySub q F N P (jetMul q F R S N G' H') ≐ jetAct q F R S N (coeffMul q F R S ζ ζ) A' ⋏
      polySub q F N (jetAdd q F N (jetMul q F R S N U' G') (jetMul q F R S N V' H'))
        (jetUnit q F R S N) ≐ jetAct q F R S N (coeffMul q F R S ζ ζ) B' := by
  intro G' H' U' V' R1 dH tR1 tDH A' B'
  have pos := le_trans Common.one_le_two hq
  have hd_va : Γ ⊢[PRAAx] le (d1 + (d1 + d2)) N := hf_bound_d1_sum d1 d2 N hN
  have hd_succ : Γ ⊢[PRAAx] le (d1 + succ d2) N := hf_bound_d1_succ d1 d2 N hd1 hN
  have hVA_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N V A) (d1 + (d1 + d2)) ≐
      jetMul q F R S N V A := poly_trunc_mul_succ_right q F R S N V A d1 (d1 + d2) pos hV hA
  have htR1_t : Γ ⊢[PRAAx] polyTrunc q F N tR1 d1 ≐ tR1 :=
    (poly_div_spec q F R S N G d1 (jetMul q F R S N V A) (d1 + d2) hq hF hR hG hVA_t hd_va).andE₂.andE₁
  have htR1H_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N tR1 H) (succ (d1 + d2)) ≐
      jetMul q F R S N tR1 H :=
    poly_trunc_mono q F N _ (d1 + d2) (succ (d1 + d2)) pos
      (poly_trunc_mul_succ_right q F R S N tR1 H d1 d2 pos htR1_t hH) (le_succ_self _)
  have hAtR1H_t : Γ ⊢[PRAAx] polyTrunc q F N (polySub q F N A (jetMul q F R S N tR1 H)) (d1 + succ d2) ≐
      polySub q F N A (jetMul q F R S N tR1 H) :=
    (poly_trunc_congr q F N (.eqRefl _) (add_succ d1 d2)).eqTrans
      (poly_trunc_sub q F N A (jetMul q F R S N tR1 H) (succ (d1 + d2)) pos hA htR1H_t)
  have htDH_t : Γ ⊢[PRAAx] polyTrunc q F N tDH (succ d2) ≐ tDH :=
    (poly_div_spec q F R S N G d1 _ (succ d2) hq hF hR hG hAtR1H_t hd_succ).andE₁
  have s1 := hf_step1_quadratic q F R S N P d1 d2 G H U V ζ A B
    hq hF hR hd1 hN hG hH hU hV hA hB hE hEB
  have s2 := hf_step2_quadratic q F R S N P d1 d2 G H U V ζ A B
    hq hF hR hd1 hN hU hV hB hEB s1.andE₁ s1.andE₂.andE₁ s1.andE₂.andE₂.andE₂.andE₁
    s1.andE₂.andE₂.andE₂.andE₂.andE₁ htR1_t htDH_t
  exact .andI s1.andE₁ (.andI s1.andE₂.andE₁ (.andI s2.andE₁ (.andI s2.andE₂.andE₁
    (.andI s1.andE₂.andE₂.andE₁ (.andI s2.andE₂.andE₂.andE₁
      (.andI s1.andE₂.andE₂.andE₂.andE₁
        (.andI s1.andE₂.andE₂.andE₂.andE₂.andE₁
          (.andI s1.andE₂.andE₂.andE₂.andE₂.andE₂ s2.andE₂.andE₂.andE₂))))))))

/-- Packed witness parameters `(q, F, R, S, N, P, d1, d2, z, G0, H0, U0, V0, A0, B0)`. -/
def henselFactorWitData (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 : PTm n) : PTm n :=
  pairT (henselFactorData q F R S N P d1 d2 G0 H0 U0 V0) (pairT z (pairT A0 B0))
omit [Coefficients] in
ipra_subst henselFactorWitData [subst_henselFactorData]

private def hfWitStart : PTm 1 :=
  let d := fstT (var 0)
  let tail := sndT (var 0)
  let meta_ := fstT d
  let ring := fstT meta_
  let degs := sndT meta_
  let qF := fstT ring
  let rsN := sndT ring
  let rs := fstT rsN
  let d12 := sndT degs
  let q := fstT qF; let F := sndT qF
  let R := fstT rs; let S := sndT rs; let N := sndT rsN
  let d1 := fstT d12; let d2 := sndT d12
  let z := fstT tail
  let ab0 := sndT tail
  pairT (pairT (polyTrunc q F N (fstT ab0) (succ (d1 + d2))) (polyTrunc q F N (sndT ab0) (d1 + d2)))
    (pairT (pairT (jetZero q F N) (jetZero q F N)) (pairT z (coeffUnit q F R S)))

private def hfWitStep : PTm 3 :=
  let d := fstT (var 2)
  let meta_ := fstT d
  let base := sndT d
  let ring := fstT meta_
  let degs := sndT meta_
  let qF := fstT ring
  let rsN := sndT ring
  let rs := fstT rsN
  let d12 := sndT degs
  let gh0 := fstT base
  let uv0 := sndT base
  let q := fstT qF; let F := sndT qF
  let R := fstT rs; let S := sndT rs; let N := sndT rsN
  let P := fstT degs; let d1 := fstT d12; let d2 := sndT d12
  let G0 := fstT gh0; let H0 := sndT gh0; let U0 := fstT uv0; let V0 := sndT uv0
  let G := henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 (var 0)
  let H := henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 (var 0)
  let U := henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 (var 0)
  let V := henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 (var 0)
  let G' := hfStepG q F R S N P d1 d2 G H V
  let ab := fstT (var 1)
  let rest := sndT (var 1)
  let cgch := fstT rest
  let zz := sndT rest
  let A := fstT ab; let B := sndT ab
  let CG := fstT cgch; let CH := sndT cgch
  let ζ := fstT zz; let zp := sndT zz
  let tR1 := hfWitTildeR1 q F R S N d1 d2 G V A
  let tDH := hfWitTildeDH q F R S N d1 d2 G H V A
  pairT
    (pairT (hfWitA q F R S N d1 d2 G H V A B) (hfWitB q F R S N d1 d2 G G' H U V A B))
    (pairT
      (pairT (jetAdd q F N CG (jetAct q F R S N zp tR1))
        (jetAdd q F N CH (jetAct q F R S N zp tDH)))
      (pairT (coeffMul q F R S ζ ζ) (coeffMul q F R S ζ zp)))

/-- Auxiliary witness state `((A_s, B_s), ((C_{G,s}, C_{H,s}), (ζ_s, zp_s)))` for Hensel factorization. -/
def henselFactorWitPair (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) : PTm n :=
  ap2 (rec2 hfWitStart hfWitStep) s (henselFactorWitData q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0)
omit [Coefficients] in
ipra_subst henselFactorWitPair [subst_ap2, subst_henselFactorWitData]

def henselFactorWitA (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) : PTm n :=
  fstT (fstT (henselFactorWitPair q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s))
omit [Coefficients] in
ipra_subst henselFactorWitA [subst_henselFactorWitPair]

def henselFactorWitB (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) : PTm n :=
  sndT (fstT (henselFactorWitPair q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s))
omit [Coefficients] in
ipra_subst henselFactorWitB [subst_henselFactorWitPair]

def henselFactorWitCG (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) : PTm n :=
  fstT (fstT (sndT (henselFactorWitPair q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)))
omit [Coefficients] in
ipra_subst henselFactorWitCG [subst_henselFactorWitPair]

def henselFactorWitCH (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) : PTm n :=
  sndT (fstT (sndT (henselFactorWitPair q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)))
omit [Coefficients] in
ipra_subst henselFactorWitCH [subst_henselFactorWitPair]

def henselFactorWitZ (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) : PTm n :=
  fstT (sndT (sndT (henselFactorWitPair q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)))
omit [Coefficients] in
ipra_subst henselFactorWitZ [subst_henselFactorWitPair]

def henselFactorWitZp (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) : PTm n :=
  sndT (sndT (sndT (henselFactorWitPair q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)))
omit [Coefficients] in
ipra_subst henselFactorWitZp [subst_henselFactorWitPair]

theorem henselFactorWitPair_zero (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitPair q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 zero ≐
      pairT (pairT (polyTrunc q F N A0 (succ (d1 + d2))) (polyTrunc q F N B0 (d1 + d2)))
        (pairT (pairT (jetZero q F N) (jetZero q F N)) (pairT z (coeffUnit q F R S))) := by
  refine (rec2_zero hfWitStart hfWitStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 hfWitStart (henselFactorWitData q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0) ≐ _
  ipra_eval [inst1, hfWitStart, henselFactorWitData, henselFactorData,
    subst_polyTrunc, subst_jetZero, subst_coeffUnit]

theorem henselFactorWitPair_succ (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) :
    let G := henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s
    let H := henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 s
    let U := henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 s
    let V := henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s
    let G' := hfStepG q F R S N P d1 d2 G H V
    let A := henselFactorWitA q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
    let B := henselFactorWitB q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
    let CG := henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
    let CH := henselFactorWitCH q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
    let ζ := henselFactorWitZ q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
    let zp := henselFactorWitZp q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
    let tR1 := hfWitTildeR1 q F R S N d1 d2 G V A
    let tDH := hfWitTildeDH q F R S N d1 d2 G H V A
    Γ ⊢[PRAAx] henselFactorWitPair q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 (succ s) ≐
      pairT
        (pairT (hfWitA q F R S N d1 d2 G H V A B) (hfWitB q F R S N d1 d2 G G' H U V A B))
        (pairT
          (pairT (jetAdd q F N CG (jetAct q F R S N zp tR1))
            (jetAdd q F N CH (jetAct q F R S N zp tDH)))
          (pairT (coeffMul q F R S ζ ζ) (coeffMul q F R S ζ zp))) := by
  refine (rec2_succ hfWitStart hfWitStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 hfWitStep s (henselFactorWitPair q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)
      (henselFactorWitData q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0) ≐ _
  ipra_eval [hfWitStep, henselFactorWitData, henselFactorData,
    henselFactorWitA, henselFactorWitB, henselFactorWitCG, henselFactorWitCH,
    henselFactorWitZ, henselFactorWitZp,
    subst_henselFactorG, subst_henselFactorH, subst_henselFactorU, subst_henselFactorV,
    subst_hfStepG, subst_hfWitA, subst_hfWitB, subst_hfWitTildeR1, subst_hfWitTildeDH,
    subst_jetAdd, subst_jetAct, subst_coeffMul]

theorem henselFactorWitA_zero (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitA q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 zero ≐
      polyTrunc q F N A0 (succ (d1 + d2)) :=
  (congrFst (congrFst (henselFactorWitPair_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))

theorem henselFactorWitB_zero (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitB q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 zero ≐
      polyTrunc q F N B0 (d1 + d2) :=
  (congrSnd (congrFst (henselFactorWitPair_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))

theorem henselFactorWitCG_zero (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 zero ≐ jetZero q F N :=
  (congrFst (congrFst (congrSnd (henselFactorWitPair_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))).eqTrans
    ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))

theorem henselFactorWitCH_zero (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitCH q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 zero ≐ jetZero q F N :=
  (congrSnd (congrFst (congrSnd (henselFactorWitPair_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))).eqTrans
    ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))

theorem henselFactorWitZ_zero (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitZ q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 zero ≐ z :=
  (congrFst (congrSnd (congrSnd (henselFactorWitPair_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))).eqTrans
    ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))

theorem henselFactorWitZp_zero (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitZp q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 zero ≐ coeffUnit q F R S :=
  (congrSnd (congrSnd (congrSnd (henselFactorWitPair_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))).eqTrans
    ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

theorem henselFactorWitA_succ (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitA q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 (succ s) ≐
      hfWitA q F R S N d1 d2
        (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s)
        (henselFactorWitA q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)
        (henselFactorWitB q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s) :=
  (congrFst (congrFst (henselFactorWitPair_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))

theorem henselFactorWitB_succ (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) :
    let G := henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s
    let H := henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 s
    let V := henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s
    Γ ⊢[PRAAx] henselFactorWitB q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 (succ s) ≐
      hfWitB q F R S N d1 d2 G (hfStepG q F R S N P d1 d2 G H V) H
        (henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 s) V
        (henselFactorWitA q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)
        (henselFactorWitB q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s) :=
  (congrSnd (congrFst (henselFactorWitPair_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
    ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))

theorem henselFactorWitCG_succ (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 (succ s) ≐
      jetAdd q F N (henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)
        (jetAct q F R S N (henselFactorWitZp q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)
          (hfWitTildeR1 q F R S N d1 d2 (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s)
            (henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s)
            (henselFactorWitA q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s))) :=
  (congrFst (congrFst (congrSnd (henselFactorWitPair_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))).eqTrans
    ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))

theorem henselFactorWitCH_succ (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitCH q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 (succ s) ≐
      jetAdd q F N (henselFactorWitCH q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)
        (jetAct q F R S N (henselFactorWitZp q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)
          (hfWitTildeDH q F R S N d1 d2 (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s)
            (henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 s)
            (henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s)
            (henselFactorWitA q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s))) :=
  (congrSnd (congrFst (congrSnd (henselFactorWitPair_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))).eqTrans
    ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))

theorem henselFactorWitZ_succ (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitZ q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 (succ s) ≐
      coeffMul q F R S
        (henselFactorWitZ q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)
        (henselFactorWitZ q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s) :=
  (congrFst (congrSnd (congrSnd (henselFactorWitPair_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))).eqTrans
    ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))

theorem henselFactorWitZp_succ (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) :
    Γ ⊢[PRAAx] henselFactorWitZp q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 (succ s) ≐
      coeffMul q F R S
        (henselFactorWitZ q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s)
        (henselFactorWitZp q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s) :=
  (congrSnd (congrSnd (congrSnd (henselFactorWitPair_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))).eqTrans
    ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

/-- Quantifier-free invariant maintained at every iteration `s` of Hensel polynomial factorization. -/
def henselFactorInvFm (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n) : Fm PTm n :=
  let G := henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 s
  let H := henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 s
  let U := henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 s
  let V := henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 s
  let A := henselFactorWitA q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
  let B := henselFactorWitB q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
  let CG := henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
  let CH := henselFactorWitCH q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
  let ζ := henselFactorWitZ q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
  let zp := henselFactorWitZp q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s
  polyMonic q F R S N G d1 ⋏
    polyTrunc q F N H (succ d2) ≐ H ⋏
    polyTrunc q F N U d2 ≐ U ⋏
    polyTrunc q F N V d1 ≐ V ⋏
    polyTrunc q F N A (succ (d1 + d2)) ≐ A ⋏
    polyTrunc q F N B (d1 + d2) ≐ B ⋏
    polySub q F N P (jetMul q F R S N G H) ≐ jetAct q F R S N ζ A ⋏
    polySub q F N (jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H))
      (jetUnit q F R S N) ≐ jetAct q F R S N ζ B ⋏
    G ≐ jetAdd q F N G0 (jetAct q F R S N z CG) ⋏
    H ≐ jetAdd q F N H0 (jetAct q F R S N z CH) ⋏
    ζ ≐ coeffMul q F R S z zp ⋏
    ζ ≐ coeffPower q F R S z (pw two s)
omit [Coefficients] in
ipra_subst henselFactorInvFm [subst_polyMonic, subst_polyTrunc, subst_polySub, subst_jetAdd,
  subst_jetMul, subst_jetUnit, subst_jetAct, subst_coeffMul, subst_coeffPower, pw,
  subst_henselFactorG, subst_henselFactorH, subst_henselFactorU, subst_henselFactorV,
  subst_henselFactorWitA, subst_henselFactorWitB, subst_henselFactorWitCG,
  subst_henselFactorWitCH, subst_henselFactorWitZ, subst_henselFactorWitZp]

/-- Inductive invariant for `henselFactorPair` and `henselFactorWitPair` for all `s`. -/
theorem hensel_factor_invariant [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P (succ (d1 + d2)) ≐ P)
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyTrunc q F N H0 (succ d2) ≐ H0)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub q F N P (jetMul q F R S N G0 H0) ≐ jetAct q F R S N z A0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0) :
    Γ ⊢[PRAAx] henselFactorInvFm q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 s := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct s using [subst_henselFactorInvFm]
  · unfold henselFactorInvFm
    have hA0_t : Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N z A0) (succ (d1 + d2)) ≐
        jetAct q F R S N z A0 :=
      (poly_trunc_congr q F N hE0 (.eqRefl _)).eqSymm.eqTrans
        ((poly_trunc_sub q F N P (jetMul q F R S N G0 H0) (succ (d1 + d2)) pos hP
          (poly_trunc_mul_succ_both q F R S N G0 H0 d1 d2 pos hG0.andE₂.andE₁ hH0)).eqTrans hE0)
    have hB0_t : Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N z B0) (d1 + d2) ≐
        jetAct q F R S N z B0 := by
      have hUG0 := (poly_trunc_congr q F N (.eqRefl _) (add_comm d1 d2)).eqTrans
        (poly_trunc_mul_succ_right q F R S N U0 G0 d2 d1 pos hU0 hG0.andE₂.andE₁)
      have hVH0 := poly_trunc_mul_succ_right q F R S N V0 H0 d1 d2 pos hV0 hH0
      have h1d := poly_trunc_unit q F R S N (d1 + d2) hq hF hR (le_trans hd1 (le_add_right d1 d2))
      exact (poly_trunc_congr q F N hEB0 (.eqRefl _)).eqSymm.eqTrans
        ((poly_trunc_sub q F N _ _ (d1 + d2) pos (poly_trunc_add q F N _ _ (d1 + d2) pos hUG0 hVH0) h1d).eqTrans
          hEB0)
    have hEA0 := hE0.eqTrans (poly_act_trunc_of_trunc q F R S N z A0 (succ (d1 + d2)) pos hF hA0_t).eqSymm
    have hEB0' := hEB0.eqTrans (poly_act_trunc_of_trunc q F R S N z B0 (d1 + d2) pos hF hB0_t).eqSymm
    have hG0r := poly_red_of_trunc q F N G0 (succ d1) pos hG0.andE₂.andE₁
    have hH0r := poly_red_of_trunc q F N H0 (succ d2) pos hH0
    have hz1 := (coeff_mul_comm q F R S z (coeffUnit q F R S) pos hF).eqTrans
      ((UnitalCoefficients.unit_action q F R S z hq hF hR).eqTrans hz)
    have hzpow1 : Γ ⊢[PRAAx] z ≐ coeffPower q F R S z (pw two zero) :=
      (coeff_power_one_of_red q F R S z hq hF hR hz).eqSymm.eqTrans
        (coeff_power_congr q F R S (.eqRefl z) (pw_zero two).eqSymm)
    refine .andI (poly_monic_congr q F R S N d1 (henselFactorG_zero _ _ _ _ _ _ _ _ _ _ _ _).eqSymm hG0)
      (.andI ((poly_trunc_congr q F N (henselFactorH_zero _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
        (hH0.eqTrans (henselFactorH_zero _ _ _ _ _ _ _ _ _ _ _ _).eqSymm))
      (.andI ((poly_trunc_congr q F N (henselFactorU_zero _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
        (hU0.eqTrans (henselFactorU_zero _ _ _ _ _ _ _ _ _ _ _ _).eqSymm))
      (.andI ((poly_trunc_congr q F N (henselFactorV_zero _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
        (hV0.eqTrans (henselFactorV_zero _ _ _ _ _ _ _ _ _ _ _ _).eqSymm))
      (.andI ((poly_trunc_congr q F N (henselFactorWitA_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
        ((poly_trunc_idemp q F N A0 (succ (d1 + d2)) pos).eqTrans
          (henselFactorWitA_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm))
      (.andI ((poly_trunc_congr q F N (henselFactorWitB_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
        ((poly_trunc_idemp q F N B0 (d1 + d2) pos).eqTrans
          (henselFactorWitB_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm))
      (.andI ((poly_sub_congr q F N (.eqRefl P) (jet_mul_congr q F R S N
          (henselFactorG_zero _ _ _ _ _ _ _ _ _ _ _ _) (henselFactorH_zero _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans
        (hEA0.eqTrans (jet_act_congr q F R S N (henselFactorWitZ_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
          (henselFactorWitA_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)))
      (.andI ((poly_sub_congr q F N (jet_add_congr q F N
          (jet_mul_congr q F R S N (henselFactorU_zero _ _ _ _ _ _ _ _ _ _ _ _)
            (henselFactorG_zero _ _ _ _ _ _ _ _ _ _ _ _))
          (jet_mul_congr q F R S N (henselFactorV_zero _ _ _ _ _ _ _ _ _ _ _ _)
            (henselFactorH_zero _ _ _ _ _ _ _ _ _ _ _ _))) (.eqRefl _)).eqTrans
        (hEB0'.eqTrans (jet_act_congr q F R S N (henselFactorWitZ_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
          (henselFactorWitB_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)))
      (.andI ((henselFactorG_zero _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
        ((poly_add_zero q F N G0 pos hG0r).eqSymm.eqTrans
          (jet_add_congr q F N (.eqRefl G0)
            ((poly_act_zero_poly q F R S N z pos).eqSymm.eqTrans
              (jet_act_congr q F R S N (.eqRefl z) (henselFactorWitCG_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)))))
      (.andI ((henselFactorH_zero _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
        ((poly_add_zero q F N H0 pos hH0r).eqSymm.eqTrans
          (jet_add_congr q F N (.eqRefl H0)
            ((poly_act_zero_poly q F R S N z pos).eqSymm.eqTrans
              (jet_act_congr q F R S N (.eqRefl z) (henselFactorWitCH_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)))))
      (.andI ((henselFactorWitZ_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
        (hz1.eqSymm.eqTrans (mul_pair_congr q F R S (.eqRefl z)
          (henselFactorWitZp_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)))
      ((henselFactorWitZ_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans hzpow1)))))))))))
  · ipra_step [ih] with [pos, hq, hF, hR, hd1, hN] using [subst_henselFactorInvFm, pw]
    ipra_scope k sh Δ shifting [q, F, R, S, N, P, d1, d2, z, G0, H0, U0, V0, A0, B0]
    unfold henselFactorInvFm at ih ⊢
    let G := henselFactorG q' F' R' S' N' P' d1' d2' G0' H0' U0' V0' k
    let H := henselFactorH q' F' R' S' N' P' d1' d2' G0' H0' U0' V0' k
    let U := henselFactorU q' F' R' S' N' P' d1' d2' G0' H0' U0' V0' k
    let V := henselFactorV q' F' R' S' N' P' d1' d2' G0' H0' U0' V0' k
    let A := henselFactorWitA q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' k
    let B := henselFactorWitB q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' k
    let CG := henselFactorWitCG q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' k
    let CH := henselFactorWitCH q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' k
    let ζ := henselFactorWitZ q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' k
    let zp := henselFactorWitZp q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' k
    let G1 := henselFactorG q' F' R' S' N' P' d1' d2' G0' H0' U0' V0' (succ k)
    let H1 := henselFactorH q' F' R' S' N' P' d1' d2' G0' H0' U0' V0' (succ k)
    let U1 := henselFactorU q' F' R' S' N' P' d1' d2' G0' H0' U0' V0' (succ k)
    let V1 := henselFactorV q' F' R' S' N' P' d1' d2' G0' H0' U0' V0' (succ k)
    let A1 := henselFactorWitA q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' (succ k)
    let B1 := henselFactorWitB q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' (succ k)
    let CG1 := henselFactorWitCG q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' (succ k)
    let CH1 := henselFactorWitCH q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' (succ k)
    let ζ1 := henselFactorWitZ q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' (succ k)
    let zp1 := henselFactorWitZp q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' (succ k)
    have hGk := ih.andE₁
    have hHk := ih.andE₂.andE₁
    have hUk := ih.andE₂.andE₂.andE₁
    have hVk := ih.andE₂.andE₂.andE₂.andE₁
    have hAk := ih.andE₂.andE₂.andE₂.andE₂.andE₁
    have hBk := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have hEk := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have hEBk := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have hGcong := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have hHcong := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have hzzp := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have hzpow := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
    have hstep := hensel_factor_step_quadratic q' F' R' S' N' P' d1' d2' G H U V ζ A B
      hq hF hR hd1 hN hGk hHk hUk hVk hAk hBk hEk hEBk
    have hG_succ : Δ ⊢[PRAAx] G1 ≐ hfStepG q' F' R' S' N' P' d1' d2' G H V :=
      henselFactorG_succ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hH_succ : Δ ⊢[PRAAx] H1 ≐ hfStepH q' F' R' S' N' P' d1' d2' G H V :=
      henselFactorH_succ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hU_succ : Δ ⊢[PRAAx] U1 ≐ hfStepU q' F' R' S' N' P' d1' d2' G H U V :=
      henselFactorU_succ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hV_succ : Δ ⊢[PRAAx] V1 ≐ hfStepV q' F' R' S' N' P' d1' d2' G H U V :=
      henselFactorV_succ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hA_succ : Δ ⊢[PRAAx] A1 ≐ hfWitA q' F' R' S' N' d1' d2' G H V A B :=
      henselFactorWitA_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hB_succ : Δ ⊢[PRAAx] B1 ≐ hfWitB q' F' R' S' N' d1' d2' G (hfStepG q' F' R' S' N' P' d1' d2' G H V) H U V A B :=
      henselFactorWitB_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hCG_succ := henselFactorWitCG_succ (Γ := Δ) q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' k
    have hCH_succ := henselFactorWitCH_succ (Γ := Δ) q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' k
    have hZ_succ := henselFactorWitZ_succ (Γ := Δ) q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' k
    have hZp_succ := henselFactorWitZp_succ (Γ := Δ) q' F' R' S' N' P' d1' d2' z' G0' H0' U0' V0' A0' B0' k
    have hZ_sq : Δ ⊢[PRAAx] coeffMul q' F' R' S' ζ ζ ≐ ζ1 := hZ_succ.eqSymm
    have hzzp1 : Δ ⊢[PRAAx] ζ1 ≐ coeffMul q' F' R' S' z' zp1 :=
      hZ_succ.eqTrans ((mul_pair_congr q' F' R' S' hzzp (.eqRefl ζ)).eqTrans
        ((coeff_mul_assoc q' F' R' S' z' zp ζ hq hF hR).eqTrans
          (mul_pair_congr q' F' R' S' (.eqRefl z')
            ((coeff_mul_comm q' F' R' S' zp ζ pos hF).eqTrans hZp_succ.eqSymm))))
    have hpow2 : Δ ⊢[PRAAx] pw two k + pw two k ≐ pw two (succ k) :=
      (by ipra_ring : Δ ⊢[PRAAx] pw two k + pw two k ≐ pw two k * two).eqTrans (pw_succ two k).eqSymm
    have hzpow1 : Δ ⊢[PRAAx] ζ1 ≐ coeffPower q' F' R' S' z' (pw two (succ k)) :=
      hZ_succ.eqTrans ((mul_pair_congr q' F' R' S' hzpow hzpow).eqTrans
        ((coeff_power_add q' F' R' S' z' (pw two k) (pw two k) hq hF hR).eqSymm.eqTrans
          (coeff_power_congr q' F' R' S' (.eqRefl z') hpow2)))
    have hG1_cong : Δ ⊢[PRAAx] G1 ≐ jetAdd q' F' N' G0' (jetAct q' F' R' S' N' z' CG1) := by
      let tR1 := hfWitTildeR1 q' F' R' S' N' d1' d2' G V A
      have hR1 := hstep.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
      refine hG_succ.eqTrans (jet_add_congr q' F' N' hGcong (hR1.eqTrans
        (jet_act_congr q' F' R' S' N' hzzp (.eqRefl tR1))) |>.eqTrans ?_)
      refine (jet_add_assoc q' F' N' G0' _ _ pos).eqTrans ?_
      refine jet_add_congr q' F' N' (.eqRefl G0') ?_
      exact (jet_add_congr q' F' N' (.eqRefl _)
          (jet_act_pair q' F' R' S' N' z' zp tR1 hq hF hR).eqSymm).eqTrans
        ((poly_act_add_poly q' F' R' S' N' z' CG _ pos).eqSymm.eqTrans
          (jet_act_congr q' F' R' S' N' (.eqRefl z') hCG_succ.eqSymm))
    have hH1_cong : Δ ⊢[PRAAx] H1 ≐ jetAdd q' F' N' H0' (jetAct q' F' R' S' N' z' CH1) := by
      let tDH := hfWitTildeDH q' F' R' S' N' d1' d2' G H V A
      have hdH := hstep.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
      refine hH_succ.eqTrans (jet_add_congr q' F' N' hHcong (hdH.eqTrans
        (jet_act_congr q' F' R' S' N' hzzp (.eqRefl tDH))) |>.eqTrans ?_)
      refine (jet_add_assoc q' F' N' H0' _ _ pos).eqTrans ?_
      refine jet_add_congr q' F' N' (.eqRefl H0') ?_
      exact (jet_add_congr q' F' N' (.eqRefl _)
          (jet_act_pair q' F' R' S' N' z' zp tDH hq hF hR).eqSymm).eqTrans
        ((poly_act_add_poly q' F' R' S' N' z' CH _ pos).eqSymm.eqTrans
          (jet_act_congr q' F' R' S' N' (.eqRefl z') hCH_succ.eqSymm))
    refine .andI (poly_monic_congr q' F' R' S' N' d1' hG_succ.eqSymm hstep.andE₁)
      (.andI ((poly_trunc_congr q' F' N' hH_succ (.eqRefl _)).eqTrans
        (hstep.andE₂.andE₁.eqTrans hH_succ.eqSymm))
      (.andI ((poly_trunc_congr q' F' N' hU_succ (.eqRefl _)).eqTrans
        (hstep.andE₂.andE₂.andE₁.eqTrans hU_succ.eqSymm))
      (.andI ((poly_trunc_congr q' F' N' hV_succ (.eqRefl _)).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₁.eqTrans hV_succ.eqSymm))
      (.andI ((poly_trunc_congr q' F' N' hA_succ (.eqRefl _)).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₂.andE₁.eqTrans hA_succ.eqSymm))
      (.andI ((poly_trunc_congr q' F' N' hB_succ (.eqRefl _)).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.eqTrans hB_succ.eqSymm))
      (.andI ((poly_sub_congr q' F' N' (.eqRefl P') (jet_mul_congr q' F' R' S' N' hG_succ hH_succ)).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.eqTrans
          (jet_act_congr q' F' R' S' N' hZ_sq hA_succ.eqSymm)))
      (.andI ((poly_sub_congr q' F' N' (jet_add_congr q' F' N' (jet_mul_congr q' F' R' S' N' hU_succ hG_succ)
          (jet_mul_congr q' F' R' S' N' hV_succ hH_succ)) (.eqRefl _)).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.eqTrans
          (jet_act_congr q' F' R' S' N' hZ_sq hB_succ.eqSymm)))
      (.andI hG1_cong (.andI hH1_cong (.andI hzzp1 hzpow1))))))))))

/-- Constructive Hensel factorization lift modulo any nilpotent ideal `(z)` with `z^K = 0`. -/
theorem hensel_factor_lift [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d1 d2 z K G0 H0 U0 V0 A0 B0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P (succ (d1 + d2)) ≐ P)
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyTrunc q F N H0 (succ d2) ≐ H0)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub q F N P (jetMul q F R S N G0 H0) ≐ jetAct q F R S N z A0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0) :
    let G := henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 K
    let H := henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 K
    let U := henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 K
    let V := henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 K
    let CG := henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 K
    let CH := henselFactorWitCH q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 K
    Γ ⊢[PRAAx] polyMonic q F R S N G d1 ⋏
      polyTrunc q F N H (succ d2) ≐ H ⋏
      polyTrunc q F N U d2 ≐ U ⋏
      polyTrunc q F N V d1 ≐ V ⋏
      P ≐ jetMul q F R S N G H ⋏
      jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐ jetUnit q F R S N ⋏
      G ≐ jetAdd q F N G0 (jetAct q F R S N z CG) ⋏
      H ≐ jetAdd q F N H0 (jetAct q F R S N z CH) := by
  intro G H U V CG CH
  have pos := le_trans Common.one_le_two hq
  have hinv := hensel_factor_invariant q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 K
    hq hF hR hd1 hN hz hP hG0 hH0 hU0 hV0 hE0 hEB0
  unfold henselFactorInvFm at hinv
  have hGm := hinv.andE₁
  have hHt := hinv.andE₂.andE₁
  have hUt := hinv.andE₂.andE₂.andE₁
  have hVt := hinv.andE₂.andE₂.andE₂.andE₁
  have hEK := hinv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hEBK := hinv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hGc := hinv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hHc := hinv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hzpow := hinv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hz0 : Γ ⊢[PRAAx] henselFactorWitZ q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 K ≐ coeffZero q F :=
    hzpow.eqTrans (coeff_power_zero_of_le q F R S z K (pw two K) hq hF hR hzK (le_pw_two K))
  have hPeq : Γ ⊢[PRAAx] P ≐ jetMul q F R S N G H :=
    poly_eq_of_sub_zero q F N P (jetMul q F R S N G H) pos
      (poly_red_of_trunc q F N P (succ (d1 + d2)) pos hP) (poly_mul_red q F R S N G H pos)
      (hEK.eqTrans ((jet_act_congr q F R S N hz0 (.eqRefl _)).eqTrans (poly_act_zero_coeff q F R S N _)))
  have hBezeq : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N :=
    poly_eq_of_sub_zero q F N _ (jetUnit q F R S N) pos
      (poly_add_red q F N _ _ pos (poly_mul_red q F R S N U G pos) (poly_mul_red q F R S N V H pos))
      (jet_unit_one q F R S N hq hF hR)
      (hEBK.eqTrans ((jet_act_congr q F R S N hz0 (.eqRefl _)).eqTrans (poly_act_zero_coeff q F R S N _)))
  exact .andI hGm (.andI hHt (.andI hUt (.andI hVt (.andI hPeq (.andI hBezeq (.andI hGc hHc))))))

private def hfUniqData (q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z : PTm n) : PTm n :=
  pairT (pairT (henselFactorData q F R S N (jetZero q F N) d1 d2 G1 H1 U1 V1) (pairT G2 H2))
    (pairT D_G0 (pairT Q0 z))
omit [Coefficients] in
ipra_subst hfUniqData [subst_henselFactorData, subst_jetZero]

private def hfUniqStart : PTm 1 := sndT (var 0)

private def hfUniqStep : PTm 3 :=
  let d := fstT (fstT (var 2))
  let meta_ := fstT d
  let gh1 := fstT (sndT d)
  let uv1 := sndT (sndT d)
  let ring := fstT meta_
  let degs := sndT meta_
  let qF := fstT ring
  let rsN := sndT ring
  let rs := fstT rsN
  let d12 := sndT degs
  let q := fstT qF; let F := sndT qF
  let R := fstT rs; let S := sndT rs; let N := sndT rsN
  let d1 := fstT d12; let d2 := sndT d12
  let G1 := fstT gh1; let H1 := sndT gh1; let V1 := sndT uv1
  let AG := fstT (var 1)
  let AH := fstT (sndT (var 1))
  let ζ := sndT (sndT (var 1))
  let W := polyNeg q F N (jetMul q F R S N AG AH)
  let AG' := polyDivR q F R S N G1 d1 (jetMul q F R S N V1 W) (d1 + d2)
  let AH' := polyDivQ q F R S N G1 d1 (polySub q F N W (jetMul q F R S N AG' H1)) (succ d2)
  pairT AG' (pairT AH' (coeffMul q F R S ζ ζ))

private def hfUniqPair (q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z s : PTm n) : PTm n :=
  ap2 (rec2 hfUniqStart hfUniqStep) s (hfUniqData q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z)
omit [Coefficients] in
ipra_subst hfUniqPair [subst_ap2, subst_hfUniqData]

private theorem hfUniqPair_zero (q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z : PTm n) :
    Γ ⊢[PRAAx] hfUniqPair q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z zero ≐
      pairT D_G0 (pairT Q0 z) := by
  refine (rec2_zero hfUniqStart hfUniqStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 hfUniqStart (hfUniqData q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z) ≐ _
  ipra_eval [inst1, hfUniqStart, hfUniqData]

private theorem hfUniqPair_succ (q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z s : PTm n) :
    let p := hfUniqPair q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z s
    let AG := fstT p
    let AH := fstT (sndT p)
    let ζ := sndT (sndT p)
    let W := polyNeg q F N (jetMul q F R S N AG AH)
    let AG' := polyDivR q F R S N G1 d1 (jetMul q F R S N V1 W) (d1 + d2)
    let AH' := polyDivQ q F R S N G1 d1 (polySub q F N W (jetMul q F R S N AG' H1)) (succ d2)
    Γ ⊢[PRAAx] hfUniqPair q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z (succ s) ≐
      pairT AG' (pairT AH' (coeffMul q F R S ζ ζ)) := by
  refine (rec2_succ hfUniqStart hfUniqStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 hfUniqStep s
      (hfUniqPair q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z s)
      (hfUniqData q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z) ≐ _
  ipra_eval [hfUniqStep, hfUniqData, henselFactorData,
    subst_polyNeg, subst_polyDivR, subst_polyDivQ, subst_polySub, subst_jetMul, subst_coeffMul]

private def hfUniqInvFm (q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z s : PTm n) : Fm PTm n :=
  let p := hfUniqPair q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z s
  let AG := fstT p
  let AH := fstT (sndT p)
  let ζ := sndT (sndT p)
  polyTrunc q F N AG d1 ≐ AG ⋏
    polyTrunc q F N AH (succ d2) ≐ AH ⋏
    polySub q F N G2 G1 ≐ jetAct q F R S N ζ AG ⋏
    polySub q F N H2 H1 ≐ jetAct q F R S N ζ AH ⋏
    ζ ≐ coeffPower q F R S z (pw two s)
omit [Coefficients] in
ipra_subst hfUniqInvFm [subst_hfUniqPair, subst_polyTrunc, subst_polySub, subst_jetAct, subst_coeffPower, pw]

private theorem hf_uniq_prod_diff [ModularCoefficients]
    (q F R S N G1 H1 G2 H2 : PTm n)
    (pos : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hEq : Γ ⊢[PRAAx] jetMul q F R S N G1 H1 ≐ jetMul q F R S N G2 H2) :
    Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N G1 (polySub q F N H2 H1))
        (jetMul q F R S N (polySub q F N G2 G1) H2) ≐ jetZero q F N := by
  have h1 := poly_mul_sub_right q F R S N G1 H2 H1 pos hF
  have h2 := poly_mul_sub_left q F R S N G2 G1 H2 pos
  let X := jetMul q F R S N G1 H2
  let Y := jetMul q F R S N G1 H1
  let Z := jetMul q F R S N G2 H2
  refine (jet_add_congr q F N h1 h2).eqTrans ?_
  refine (jet_add_assoc q F N X (polyNeg q F N Y) (polySub q F N Z X) pos).eqTrans ?_
  refine (jet_add_congr q F N (.eqRefl X)
    ((jet_add_comm q F N (polyNeg q F N Y) _).eqTrans
      (jet_add_assoc q F N Z (polyNeg q F N X) (polyNeg q F N Y) pos))).eqTrans ?_
  refine (jet_add_assoc q F N X Z (jetAdd q F N (polyNeg q F N X) (polyNeg q F N Y)) pos).eqSymm.eqTrans ?_
  refine (jet_add_congr q F N (jet_add_comm q F N X Z) (.eqRefl _)).eqTrans ?_
  refine (jet_add_assoc q F N Z X (jetAdd q F N (polyNeg q F N X) (polyNeg q F N Y)) pos).eqTrans ?_
  refine (jet_add_congr q F N (.eqRefl Z)
    ((jet_add_assoc q F N X (polyNeg q F N X) (polyNeg q F N Y) pos).eqSymm.eqTrans
      ((jet_add_congr q F N (poly_add_neg q F N X pos (poly_mul_red q F R S N G1 H2 pos)) (.eqRefl _)).eqTrans
        (poly_zero_add q F N (polyNeg q F N Y) pos (poly_neg_red q F N Y pos))))).eqTrans ?_
  exact (poly_sub_congr q F N hEq.eqSymm (.eqRefl Y)).eqTrans
    (poly_sub_self q F N Y pos (poly_mul_red q F R S N G1 H1 pos))

private theorem hf_uniq_step [ModularCoefficients] [UnitalCoefficients]
    (q F R S N d1 d2 G1 H1 G2 H2 U1 V1 AG AH ζ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hG1 : Γ ⊢[PRAAx] polyMonic q F R S N G1 d1)
    (hG2 : Γ ⊢[PRAAx] polyMonic q F R S N G2 d1)
    (hH1 : Γ ⊢[PRAAx] polyTrunc q F N H1 (succ d2) ≐ H1)
    (hH2 : Γ ⊢[PRAAx] polyTrunc q F N H2 (succ d2) ≐ H2)
    (hU1 : Γ ⊢[PRAAx] polyTrunc q F N U1 d2 ≐ U1)
    (hV1 : Γ ⊢[PRAAx] polyTrunc q F N V1 d1 ≐ V1)
    (hBez1 : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U1 G1) (jetMul q F R S N V1 H1) ≐
      jetUnit q F R S N)
    (hEq : Γ ⊢[PRAAx] jetMul q F R S N G1 H1 ≐ jetMul q F R S N G2 H2)
    (hAG_t : Γ ⊢[PRAAx] polyTrunc q F N AG d1 ≐ AG)
    (hAH_t : Γ ⊢[PRAAx] polyTrunc q F N AH (succ d2) ≐ AH)
    (hDG_act : Γ ⊢[PRAAx] polySub q F N G2 G1 ≐ jetAct q F R S N ζ AG)
    (hDH_act : Γ ⊢[PRAAx] polySub q F N H2 H1 ≐ jetAct q F R S N ζ AH) :
    let W := polyNeg q F N (jetMul q F R S N AG AH)
    let R_G := polyDivR q F R S N G1 d1 (jetMul q F R S N V1 W) (d1 + d2)
    let Q_H := polyDivQ q F R S N G1 d1 (polySub q F N W (jetMul q F R S N R_G H1)) (succ d2)
    Γ ⊢[PRAAx] polyTrunc q F N R_G d1 ≐ R_G ⋏
      polyTrunc q F N Q_H (succ d2) ≐ Q_H ⋏
      polySub q F N G2 G1 ≐ jetAct q F R S N (coeffMul q F R S ζ ζ) R_G ⋏
      polySub q F N H2 H1 ≐ jetAct q F R S N (coeffMul q F R S ζ ζ) Q_H := by
  intro W R_G Q_H
  have pos := le_trans Common.one_le_two hq
  have hd_va : Γ ⊢[PRAAx] le (d1 + (d1 + d2)) N := hf_bound_d1_sum d1 d2 N hN
  have hd_succ : Γ ⊢[PRAAx] le (d1 + succ d2) N := hf_bound_d1_succ d1 d2 N hd1 hN
  have hG1_red := poly_red_of_trunc q F N G1 (succ d1) pos hG1.andE₂.andE₁
  have hG2_red := poly_red_of_trunc q F N G2 (succ d1) pos hG2.andE₂.andE₁
  have hH1_red := poly_red_of_trunc q F N H1 (succ d2) pos hH1
  have hH2_red := poly_red_of_trunc q F N H2 (succ d2) pos hH2
  let DG := polySub q F N G2 G1
  let DH := polySub q F N H2 H1
  have hDG_d1 : Γ ⊢[PRAAx] polyTrunc q F N DG d1 ≐ DG := by
    have hDG_s : Γ ⊢[PRAAx] polyTrunc q F N DG (succ d1) ≐ DG :=
      poly_trunc_sub q F N G2 G1 (succ d1) pos hG2.andE₂.andE₁ hG1.andE₂.andE₁
    have htop0 : Γ ⊢[PRAAx] entry DG d1 ≐ coeffZero q F :=
      (poly_sub_at q F N G2 G1 d1 hG1.andE₁).eqTrans
        ((coeffSub_congr q F hG2.andE₂.andE₂ hG1.andE₂.andE₂).eqTrans
          (coeff_sub_self_of_red q F (coeffUnit q F R S) pos (coeff_unit_one q F R S hq hF hR)))
    exact poly_trunc_pred_of_entry_zero q F N DG d1 pos hDG_s hG1.andE₁ htop0
  have hDH_succ : Γ ⊢[PRAAx] polyTrunc q F N DH (succ d2) ≐ DH :=
    poly_trunc_sub q F N H2 H1 (succ d2) pos hH2 hH1
  have hProdDiff := hf_uniq_prod_diff q F R S N G1 H1 G2 H2 pos hF hEq
  have hW_succ : Γ ⊢[PRAAx] polyTrunc q F N W (succ (d1 + d2)) ≐ W :=
    poly_trunc_neg q F N _ (succ (d1 + d2)) pos
      (poly_trunc_mono q F N _ (d1 + d2) (succ (d1 + d2)) pos
        (poly_trunc_mul_succ_right q F R S N AG AH d1 d2 pos hAG_t hAH_t) (le_succ_self _))
  have hW_d12 : Γ ⊢[PRAAx] polyTrunc q F N W (d1 + d2) ≐ W :=
    poly_trunc_neg q F N _ (d1 + d2) pos
      (poly_trunc_mul_succ_right q F R S N AG AH d1 d2 pos hAG_t hAH_t)
  have hVW_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N V1 W) (d1 + (d1 + d2)) ≐
      jetMul q F R S N V1 W :=
    poly_trunc_mul q F R S N V1 W d1 (d1 + d2) pos hV1 hW_d12
  have spG := poly_div_spec q F R S N G1 d1 (jetMul q F R S N V1 W) (d1 + d2)
    hq hF hR hG1 hVW_t hd_va
  let Q_G := polyDivQ q F R S N G1 d1 (jetMul q F R S N V1 W) (d1 + d2)
  have hRG_t : Γ ⊢[PRAAx] polyTrunc q F N R_G d1 ≐ R_G := spG.andE₂.andE₁
  have hWRG_t : Γ ⊢[PRAAx] polyTrunc q F N (polySub q F N W (jetMul q F R S N R_G H1))
      (d1 + succ d2) ≐ polySub q F N W (jetMul q F R S N R_G H1) :=
    (poly_trunc_congr q F N (.eqRefl _) (add_succ d1 d2)).eqTrans
      (poly_trunc_sub q F N W _ (succ (d1 + d2)) pos hW_succ
        (poly_trunc_mono q F N _ (d1 + d2) (succ (d1 + d2)) pos
          (poly_trunc_mul_succ_right q F R S N R_G H1 d1 d2 pos hRG_t hH1)
          (le_succ_self _)))
  have spH := poly_div_spec q F R S N G1 d1 _ (succ d2) hq hF hR hG1 hWRG_t hd_succ
  let R_H := polyDivR q F R S N G1 d1 (polySub q F N W (jetMul q F R S N R_G H1)) (succ d2)
  have hQH_t : Γ ⊢[PRAAx] polyTrunc q F N Q_H (succ d2) ≐ Q_H := spH.andE₁
  have hProd2 : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N G1 DH) (jetMul q F R S N DG H1) ≐
      jetAct q F R S N (coeffMul q F R S ζ ζ) W := by
    have hDG_H2 : Γ ⊢[PRAAx] jetMul q F R S N DG H2 ≐
        jetAdd q F N (jetMul q F R S N DG H1) (jetMul q F R S N DG DH) :=
      (jet_mul_congr q F R S N (.eqRefl _)
        (poly_add_of_sub_eq q F N H2 H1 DH pos hH2_red hH1_red (.eqRefl _))).eqTrans
        ((jet_mul_add q F R S N DG DH H1 pos).eqTrans (jet_add_comm q F N _ _))
    have hSum3 : Γ ⊢[PRAAx]
        jetAdd q F N (jetAdd q F N (jetMul q F R S N G1 DH) (jetMul q F R S N DG H1))
          (jetMul q F R S N DG DH) ≐ jetZero q F N :=
      ((jet_add_assoc q F N _ _ _ pos).eqTrans
        (jet_add_congr q F N (.eqRefl _) hDG_H2.eqSymm)).eqTrans hProdDiff
    have hsub0 := poly_sub_of_add_eq q F N
      (jetAdd q F N (jetMul q F R S N G1 DH) (jetMul q F R S N DG H1))
      (jetMul q F R S N DG DH) (jetZero q F N) pos
      (poly_add_red q F N _ _ pos (poly_mul_red q F R S N G1 DH pos)
        (poly_mul_red q F R S N DG H1 pos))
      (poly_mul_red q F R S N DG DH pos) hSum3
    refine hsub0.eqTrans ((poly_zero_sub q F N _ pos).eqTrans ?_)
    exact (poly_neg_congr q F N
        ((jet_mul_congr q F R S N hDG_act hDH_act).eqTrans
          (poly_act_mul_act q F R S N ζ AG ζ AH hq hF hR))).eqTrans
      (poly_act_neg_poly q F R S N (coeffMul q F R S ζ ζ) _ pos hF).eqSymm
  have hDG_next : Γ ⊢[PRAAx] DG ≐ jetAct q F R S N (coeffMul q F R S ζ ζ) R_G := by
    have hDG_r := poly_sub_red q F N G2 G1 pos hG2_red
    have hDG_mul1 : Γ ⊢[PRAAx] DG ≐
        jetAdd q F N (jetMul q F R S N (jetMul q F R S N U1 DG) G1)
          (jetMul q F R S N V1 (jetMul q F R S N DG H1)) := by
      refine (poly_unit_mul_of_red q F R S N DG hq hF hR hDG_r).eqSymm.eqTrans ?_
      refine (jet_mul_congr q F R S N hBez1.eqSymm (.eqRefl DG)).eqTrans ?_
      refine (jet_add_mul q F R S N (jetMul q F R S N U1 G1)
        (jetMul q F R S N V1 H1) DG pos).eqTrans (jet_add_congr q F N ?_ ?_)
      · exact (jet_mul_assoc q F R S N U1 G1 DG hq hF hR).eqTrans
          ((jet_mul_congr q F R S N (.eqRefl U1) (jet_mul_comm q F R S N G1 DG pos hF)).eqTrans
            (jet_mul_assoc q F R S N U1 DG G1 hq hF hR).eqSymm)
      · exact (jet_mul_assoc q F R S N V1 H1 DG hq hF hR).eqTrans
          (jet_mul_congr q F R S N (.eqRefl V1) (jet_mul_comm q F R S N H1 DG pos hF))
    have hDGH1_eq := poly_sub_of_add_eq q F N (jetMul q F R S N DG H1)
      (jetMul q F R S N G1 DH) (jetAct q F R S N (coeffMul q F R S ζ ζ) W) pos
      (poly_mul_red q F R S N DG H1 pos) (poly_mul_red q F R S N G1 DH pos)
      ((jet_add_comm q F N _ _).eqTrans hProd2)
    have hV1DGH1 : Γ ⊢[PRAAx] jetMul q F R S N V1 (jetMul q F R S N DG H1) ≐
        polySub q F N (jetAct q F R S N (coeffMul q F R S ζ ζ)
          (jetAdd q F N (jetMul q F R S N Q_G G1) R_G))
          (jetMul q F R S N (jetMul q F R S N V1 DH) G1) := by
      refine (jet_mul_congr q F R S N (.eqRefl V1) hDGH1_eq).eqTrans ?_
      refine (poly_mul_sub_right q F R S N V1 _ _ pos hF).eqTrans ?_
      refine poly_sub_congr q F N ?_ ?_
      · exact (poly_act_mul_right q F R S N V1 _ W hq hF hR).eqTrans
          (jet_act_congr q F R S N (.eqRefl _) spG.andE₂.andE₂)
      · exact (jet_mul_congr q F R S N (.eqRefl V1) (jet_mul_comm q F R S N G1 DH pos hF)).eqTrans
          (jet_mul_assoc q F R S N V1 DH G1 hq hF hR).eqSymm
    let QG' := jetAdd q F N
      (polySub q F N (jetMul q F R S N U1 DG) (jetMul q F R S N V1 DH))
      (jetAct q F R S N (coeffMul q F R S ζ ζ) Q_G)
    have hQG'_t : Γ ⊢[PRAAx] polyTrunc q F N QG' (d1 + d2) ≐ QG' :=
      poly_trunc_add q F N _ _ (d1 + d2) pos
        (poly_trunc_sub q F N _ _ (d1 + d2) pos
          ((poly_trunc_congr q F N (.eqRefl _) (add_comm d1 d2)).eqTrans
            (poly_trunc_mul q F R S N U1 DG d2 d1 pos hU1 hDG_d1))
          (poly_trunc_mul_succ_right q F R S N V1 DH d1 d2 pos hV1 hDH_succ))
        (poly_trunc_act q F R S N (coeffMul q F R S ζ ζ) Q_G (d1 + d2) pos spG.andE₁)
    have hDiv_eq : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N (jetZero q F N) G1) DG ≐
        jetAdd q F N (jetMul q F R S N QG' G1)
          (jetAct q F R S N (coeffMul q F R S ζ ζ) R_G) := by
      have hL := (poly_zero_add q F N DG pos hDG_r).eqSymm.eqTrans
        (jet_add_congr q F N ((jet_mul_comm q F R S N (jetZero q F N) G1 pos hF).eqTrans
          (jet_mul_zero q F R S N G1)).eqSymm (.eqRefl _))
      refine hL.eqSymm.eqTrans (hDG_mul1.eqTrans ((jet_add_congr q F N (.eqRefl _) hV1DGH1).eqTrans ?_))
      let A := jetMul q F R S N (jetMul q F R S N U1 DG) G1
      let B := jetAct q F R S N (coeffMul q F R S ζ ζ) (jetMul q F R S N Q_G G1)
      let C := jetAct q F R S N (coeffMul q F R S ζ ζ) R_G
      let D := jetMul q F R S N (jetMul q F R S N V1 DH) G1
      refine (jet_add_congr q F N (.eqRefl A)
        (poly_sub_congr q F N (poly_act_add_poly q F R S N _ _ R_G pos) (.eqRefl D))).eqTrans ?_
      refine (jet_add_congr q F N (.eqRefl A) (jet_add_comm q F N (jetAdd q F N B C) (polyNeg q F N D))).eqTrans ?_
      refine (jet_add_assoc q F N A (polyNeg q F N D) (jetAdd q F N B C) pos).eqSymm.eqTrans ?_
      refine (jet_add_assoc q F N (polySub q F N A D) B C pos).eqSymm.eqTrans ?_
      exact jet_add_congr q F N
        ((jet_add_congr q F N (poly_mul_sub_left q F R S N _ _ G1 pos).eqSymm
            (jet_act_mul q F R S N _ Q_G G1 hq hF hR).eqSymm).eqTrans
          (jet_add_mul q F R S N _ _ G1 pos).eqSymm) (.eqRefl C)
    exact (poly_div_unique q F R S N G1 (jetZero q F N) DG QG'
      (jetAct q F R S N (coeffMul q F R S ζ ζ) R_G) (d1 + d2) d1 hq hF hR hG1
      (poly_trunc_zero q F N (d1 + d2) pos) hQG'_t hDG_d1
      (poly_trunc_act q F R S N _ R_G d1 pos hRG_t)
      (le_congr (add_comm d1 (d1 + d2)) (.eqRefl N) hd_va) hDiv_eq).andE₂
  have hDH_next : Γ ⊢[PRAAx] DH ≐ jetAct q F R S N (coeffMul q F R S ζ ζ) Q_H := by
    have hDHG1 : Γ ⊢[PRAAx] jetMul q F R S N DH G1 ≐
        jetAct q F R S N (coeffMul q F R S ζ ζ)
          (polySub q F N W (jetMul q F R S N R_G H1)) := by
      have hsub := poly_sub_of_add_eq q F N (jetMul q F R S N G1 DH)
        (jetMul q F R S N DG H1) (jetAct q F R S N (coeffMul q F R S ζ ζ) W) pos
        (poly_mul_red q F R S N G1 DH pos) (poly_mul_red q F R S N DG H1 pos)
        hProd2
      refine (jet_mul_comm q F R S N DH G1 pos hF).eqTrans (hsub.eqTrans ?_)
      have hDGH1_act : Γ ⊢[PRAAx] jetMul q F R S N DG H1 ≐
          jetAct q F R S N (coeffMul q F R S ζ ζ) (jetMul q F R S N R_G H1) :=
        (jet_mul_congr q F R S N hDG_next (.eqRefl H1)).eqTrans
          (jet_act_mul q F R S N (coeffMul q F R S ζ ζ) R_G H1 hq hF hR)
      exact (poly_sub_congr q F N (.eqRefl _) hDGH1_act).eqTrans
        (poly_act_sub_poly q F R S N (coeffMul q F R S ζ ζ) W _ pos hF).eqSymm
    have heq_div : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N DH G1) (jetZero q F N) ≐
        jetAdd q F N
          (jetMul q F R S N (jetAct q F R S N (coeffMul q F R S ζ ζ) Q_H) G1)
          (jetAct q F R S N (coeffMul q F R S ζ ζ) R_H) :=
      (poly_add_zero q F N _ pos (poly_mul_red q F R S N DH G1 pos)).eqTrans
        (hDHG1.eqTrans ((jet_act_congr q F R S N (.eqRefl _) spH.andE₂.andE₂).eqTrans
          ((poly_act_add_poly q F R S N (coeffMul q F R S ζ ζ)
              (jetMul q F R S N Q_H G1) R_H pos).eqTrans
            (jet_add_congr q F N (jet_act_mul q F R S N _ Q_H G1 hq hF hR).eqSymm (.eqRefl _)))))
    exact (poly_div_unique q F R S N G1 DH (jetZero q F N)
      (jetAct q F R S N (coeffMul q F R S ζ ζ) Q_H)
      (jetAct q F R S N (coeffMul q F R S ζ ζ) R_H) (succ d2) d1 hq hF hR hG1
      hDH_succ (poly_trunc_act q F R S N _ Q_H (succ d2) pos hQH_t)
      (poly_trunc_zero q F N d1 pos)
      (poly_trunc_act q F R S N _ R_H d1 pos spH.andE₂.andE₁)
      (le_congr (add_comm d1 (succ d2)) (.eqRefl N) hd_succ) heq_div).andE₁
  exact .andI hRG_t (.andI hQH_t (.andI hDG_next hDH_next))

/-- Local uniqueness of Hensel factorizations: if `(G1, H1)` has exact Bézout cofactors `(U1, V1)`,
`G1 * H1 ≐ G2 * H2`, and `G2 - G1 ≐ z • D_G` with `z^K = 0`, then `G2 ≐ G1` and `H2 ≐ H1`. -/
theorem hensel_factor_unique_at [ModularCoefficients] [UnitalCoefficients]
    (q F R S N d1 d2 z K G1 H1 G2 H2 U1 V1 D_G : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hG1 : Γ ⊢[PRAAx] polyMonic q F R S N G1 d1)
    (hG2 : Γ ⊢[PRAAx] polyMonic q F R S N G2 d1)
    (hH1 : Γ ⊢[PRAAx] polyTrunc q F N H1 (succ d2) ≐ H1)
    (hH2 : Γ ⊢[PRAAx] polyTrunc q F N H2 (succ d2) ≐ H2)
    (hU1 : Γ ⊢[PRAAx] polyTrunc q F N U1 d2 ≐ U1)
    (hV1 : Γ ⊢[PRAAx] polyTrunc q F N V1 d1 ≐ V1)
    (hBez1 : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U1 G1) (jetMul q F R S N V1 H1) ≐
      jetUnit q F R S N)
    (hEq : Γ ⊢[PRAAx] jetMul q F R S N G1 H1 ≐ jetMul q F R S N G2 H2)
    (hCongG : Γ ⊢[PRAAx] polySub q F N G2 G1 ≐ jetAct q F R S N z D_G) :
    Γ ⊢[PRAAx] G2 ≐ G1 ⋏ H2 ≐ H1 := by
  have pos := le_trans Common.one_le_two hq
  have hd_succ : Γ ⊢[PRAAx] le (d1 + succ d2) N := hf_bound_d1_succ d1 d2 N hd1 hN
  let DG := polySub q F N G2 G1
  let DH := polySub q F N H2 H1
  have hG1_red := poly_red_of_trunc q F N G1 (succ d1) pos hG1.andE₂.andE₁
  have hG2_red := poly_red_of_trunc q F N G2 (succ d1) pos hG2.andE₂.andE₁
  have hH1_red := poly_red_of_trunc q F N H1 (succ d2) pos hH1
  have hH2_red := poly_red_of_trunc q F N H2 (succ d2) pos hH2
  have hDG_d1 : Γ ⊢[PRAAx] polyTrunc q F N DG d1 ≐ DG := by
    have hDG_s : Γ ⊢[PRAAx] polyTrunc q F N DG (succ d1) ≐ DG :=
      poly_trunc_sub q F N G2 G1 (succ d1) pos hG2.andE₂.andE₁ hG1.andE₂.andE₁
    have htop0 : Γ ⊢[PRAAx] entry DG d1 ≐ coeffZero q F :=
      (poly_sub_at q F N G2 G1 d1 hG1.andE₁).eqTrans
        ((coeffSub_congr q F hG2.andE₂.andE₂ hG1.andE₂.andE₂).eqTrans
          (coeff_sub_self_of_red q F (coeffUnit q F R S) pos (coeff_unit_one q F R S hq hF hR)))
    exact poly_trunc_pred_of_entry_zero q F N DG d1 pos hDG_s hG1.andE₁ htop0
  have hDH_succ : Γ ⊢[PRAAx] polyTrunc q F N DH (succ d2) ≐ DH :=
    poly_trunc_sub q F N H2 H1 (succ d2) pos hH2 hH1
  let D_G0 := polyTrunc q F N D_G d1
  have hDG0_t : Γ ⊢[PRAAx] polyTrunc q F N D_G0 d1 ≐ D_G0 := poly_trunc_idemp q F N D_G d1 pos
  have hCongG0 : Γ ⊢[PRAAx] DG ≐ jetAct q F R S N z D_G0 := by
    have hact_t := (poly_trunc_congr q F N hCongG (.eqRefl d1)).eqSymm.eqTrans (hDG_d1.eqTrans hCongG)
    exact hCongG.eqTrans (poly_act_trunc_of_trunc q F R S N z D_G d1 pos hF hact_t).eqSymm
  have hProdDiff := hf_uniq_prod_diff q F R S N G1 H1 G2 H2 pos hF hEq
  let W0 := polyNeg q F N (jetMul q F R S N D_G0 H2)
  let Q0 := polyDivQ q F R S N G1 d1 W0 (succ d2)
  let R0 := polyDivR q F R S N G1 d1 W0 (succ d2)
  have hW0_t : Γ ⊢[PRAAx] polyTrunc q F N W0 (d1 + succ d2) ≐ W0 :=
    (poly_trunc_congr q F N (.eqRefl _) (add_succ d1 d2)).eqTrans
      (poly_trunc_neg q F N _ (succ (d1 + d2)) pos
        (poly_trunc_mono q F N _ (d1 + d2) (succ (d1 + d2)) pos
          (poly_trunc_mul_succ_right q F R S N D_G0 H2 d1 d2 pos hDG0_t hH2) (le_succ_self _)))
  have sp0 := poly_div_spec q F R S N G1 d1 W0 (succ d2) hq hF hR hG1 hW0_t hd_succ
  have hQ0_t : Γ ⊢[PRAAx] polyTrunc q F N Q0 (succ d2) ≐ Q0 := sp0.andE₁
  have hCongH0 : Γ ⊢[PRAAx] DH ≐ jetAct q F R S N z Q0 := by
    have hDHG1_eq : Γ ⊢[PRAAx] jetMul q F R S N DH G1 ≐ jetAct q F R S N z W0 := by
      have hsub := poly_sub_of_add_eq q F N (jetMul q F R S N G1 DH) (jetMul q F R S N DG H2)
        (jetZero q F N) pos (poly_mul_red q F R S N G1 DH pos) (poly_mul_red q F R S N DG H2 pos) hProdDiff
      refine (jet_mul_comm q F R S N DH G1 pos hF).eqTrans (hsub.eqTrans ?_)
      refine (poly_zero_sub q F N (jetMul q F R S N DG H2) pos).eqTrans ?_
      exact (poly_neg_congr q F N ((jet_mul_congr q F R S N hCongG0 (.eqRefl H2)).eqTrans
        (jet_act_mul q F R S N z D_G0 H2 hq hF hR))).eqTrans
        (poly_act_neg_poly q F R S N z _ pos hF).eqSymm
    have heq_div : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N DH G1) (jetZero q F N) ≐
        jetAdd q F N (jetMul q F R S N (jetAct q F R S N z Q0) G1) (jetAct q F R S N z R0) :=
      (poly_add_zero q F N _ pos (poly_mul_red q F R S N DH G1 pos)).eqTrans
        (hDHG1_eq.eqTrans ((jet_act_congr q F R S N (.eqRefl z) sp0.andE₂.andE₂).eqTrans
          ((poly_act_add_poly q F R S N z (jetMul q F R S N Q0 G1) R0 pos).eqTrans
            (jet_add_congr q F N (jet_act_mul q F R S N z Q0 G1 hq hF hR).eqSymm (.eqRefl _)))))
    exact (poly_div_unique q F R S N G1 DH (jetZero q F N) (jetAct q F R S N z Q0)
      (jetAct q F R S N z R0) (succ d2) d1 hq hF hR hG1 hDH_succ
      (poly_trunc_act q F R S N z Q0 (succ d2) pos hQ0_t) (poly_trunc_zero q F N d1 pos)
      (poly_trunc_act q F R S N z R0 d1 pos sp0.andE₂.andE₁)
      (le_congr (add_comm d1 (succ d2)) (.eqRefl N) hd_succ) heq_div).andE₁
  have hInv : Γ ⊢[PRAAx] hfUniqInvFm q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z K := by
    ipra_induct K using [subst_hfUniqInvFm]
    · unfold hfUniqInvFm
      have hp0 := hfUniqPair_zero (Γ := Γ) q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z
      have hAG0 : Γ ⊢[PRAAx] fstT (hfUniqPair q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z zero) ≐ D_G0 :=
        (congrFst hp0).eqTrans (fst_pair _ _)
      have hAH0 : Γ ⊢[PRAAx] fstT (sndT (hfUniqPair q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z zero)) ≐ Q0 :=
        (congrFst (congrSnd hp0)).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
      have hζ0 : Γ ⊢[PRAAx] sndT (sndT (hfUniqPair q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z zero)) ≐ z :=
        (congrSnd (congrSnd hp0)).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
      have hzpow0 : Γ ⊢[PRAAx] sndT (sndT (hfUniqPair q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z zero)) ≐
          coeffPower q F R S z (pw two zero) :=
        hζ0.eqTrans ((coeff_power_one_of_red q F R S z hq hF hR hz).eqSymm.eqTrans
          (coeff_power_congr q F R S (.eqRefl z) (pw_zero two).eqSymm))
      exact .andI ((poly_trunc_congr q F N hAG0 (.eqRefl d1)).eqTrans (hDG0_t.eqTrans hAG0.eqSymm))
        (.andI ((poly_trunc_congr q F N hAH0 (.eqRefl _)).eqTrans (hQ0_t.eqTrans hAH0.eqSymm))
        (.andI (hCongG0.eqTrans (jet_act_congr q F R S N hζ0.eqSymm hAG0.eqSymm))
        (.andI (hCongH0.eqTrans (jet_act_congr q F R S N hζ0.eqSymm hAH0.eqSymm)) hzpow0)))
    · ipra_step [ih] with [hq, hF, hR, hd1, hN, hG1, hG2, hH1, hH2, hU1, hV1, hBez1, hEq] using
        [subst_hfUniqInvFm, subst_polyMonic, subst_polyTrunc, subst_jetAdd, subst_jetMul, subst_jetUnit, pw]
      ipra_scope s sh Δ shifting [q, F, R, S, N, d1, d2, G1, H1, G2, H2, U1, V1, D_G0, Q0, z]
      unfold hfUniqInvFm at ih ⊢
      let p := hfUniqPair q' F' R' S' N' d1' d2' G1' H1' G2' H2' U1' V1' D_G0' Q0' z' s
      let AG := fstT p
      let AH := fstT (sndT p)
      let ζ := sndT (sndT p)
      let p1 := hfUniqPair q' F' R' S' N' d1' d2' G1' H1' G2' H2' U1' V1' D_G0' Q0' z' (succ s)
      let AG' := fstT p1
      let AH' := fstT (sndT p1)
      let ζ' := sndT (sndT p1)
      have hp1_eq := hfUniqPair_succ (Γ := Δ) q' F' R' S' N' d1' d2' G1' H1' G2' H2' U1' V1' D_G0' Q0' z' s
      let W := polyNeg q' F' N' (jetMul q' F' R' S' N' AG AH)
      let R_G := polyDivR q' F' R' S' N' G1' d1' (jetMul q' F' R' S' N' V1' W) (d1' + d2')
      let Q_H := polyDivQ q' F' R' S' N' G1' d1' (polySub q' F' N' W (jetMul q' F' R' S' N' R_G H1')) (succ d2')
      have hAG'_eq : Δ ⊢[PRAAx] AG' ≐ R_G := (congrFst hp1_eq).eqTrans (fst_pair _ _)
      have hAH'_eq : Δ ⊢[PRAAx] AH' ≐ Q_H :=
        (congrFst (congrSnd hp1_eq)).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
      have hζ'_eq : Δ ⊢[PRAAx] ζ' ≐ coeffMul q' F' R' S' ζ ζ :=
        (congrSnd (congrSnd hp1_eq)).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
      have hst := hf_uniq_step q' F' R' S' N' d1' d2' G1' H1' G2' H2' U1' V1' AG AH ζ
        hq hF hR hd1 hN hG1 hG2 hH1 hH2 hU1 hV1 hBez1 hEq
        ih.andE₁ ih.andE₂.andE₁ ih.andE₂.andE₂.andE₁ ih.andE₂.andE₂.andE₂.andE₁
      have hAG'_t : Δ ⊢[PRAAx] polyTrunc q' F' N' AG' d1' ≐ AG' :=
        (poly_trunc_congr q' F' N' hAG'_eq (.eqRefl _)).eqTrans (hst.andE₁.eqTrans hAG'_eq.eqSymm)
      have hAH'_t : Δ ⊢[PRAAx] polyTrunc q' F' N' AH' (succ d2') ≐ AH' :=
        (poly_trunc_congr q' F' N' hAH'_eq (.eqRefl _)).eqTrans (hst.andE₂.andE₁.eqTrans hAH'_eq.eqSymm)
      have hDG_next : Δ ⊢[PRAAx] polySub q' F' N' G2' G1' ≐ jetAct q' F' R' S' N' ζ' AG' :=
        hst.andE₂.andE₂.andE₁.eqTrans (jet_act_congr q' F' R' S' N' hζ'_eq.eqSymm hAG'_eq.eqSymm)
      have hDH_next : Δ ⊢[PRAAx] polySub q' F' N' H2' H1' ≐ jetAct q' F' R' S' N' ζ' AH' :=
        hst.andE₂.andE₂.andE₂.eqTrans (jet_act_congr q' F' R' S' N' hζ'_eq.eqSymm hAH'_eq.eqSymm)
      have hpow2 : Δ ⊢[PRAAx] pw two s + pw two s ≐ pw two (succ s) :=
        (by ipra_ring : Δ ⊢[PRAAx] pw two s + pw two s ≐ pw two s * two).eqTrans (pw_succ two s).eqSymm
      have hζ_pow := ih.andE₂.andE₂.andE₂.andE₂
      have hζ'_pow : Δ ⊢[PRAAx] ζ' ≐ coeffPower q' F' R' S' z' (pw two (succ s)) :=
        hζ'_eq.eqTrans ((mul_pair_congr q' F' R' S' hζ_pow hζ_pow).eqTrans
          ((coeff_power_add q' F' R' S' z' (pw two s) (pw two s) hq hF hR).eqSymm.eqTrans
            (coeff_power_congr q' F' R' S' (.eqRefl z') hpow2)))
      exact .andI hAG'_t (.andI hAH'_t (.andI hDG_next (.andI hDH_next hζ'_pow)))
  unfold hfUniqInvFm at hInv
  have hzpow : Γ ⊢[PRAAx] coeffPower q F R S z (pw two K) ≐ coeffZero q F :=
    coeff_power_zero_of_le q F R S z K (pw two K) hq hF hR hzK (le_pw_two K)
  have hζ0 : Γ ⊢[PRAAx] sndT (sndT (hfUniqPair q F R S N d1 d2 G1 H1 G2 H2 U1 V1 D_G0 Q0 z K)) ≐
      coeffZero q F := hInv.andE₂.andE₂.andE₂.andE₂.eqTrans hzpow
  have hDG0 : Γ ⊢[PRAAx] DG ≐ jetZero q F N :=
    hInv.andE₂.andE₂.andE₁.eqTrans
      ((jet_act_congr q F R S N hζ0 (.eqRefl _)).eqTrans (poly_act_zero_coeff q F R S N _))
  have hDH0 : Γ ⊢[PRAAx] DH ≐ jetZero q F N :=
    hInv.andE₂.andE₂.andE₂.andE₁.eqTrans
      ((jet_act_congr q F R S N hζ0 (.eqRefl _)).eqTrans (poly_act_zero_coeff q F R S N _))
  exact .andI
    (poly_eq_of_sub_zero q F N G2 G1 pos hG2_red hG1_red hDG0)
    (poly_eq_of_sub_zero q F N H2 H1 pos hH2_red hH1_red hDH0)

/-- Global uniqueness of Hensel factorizations congruent modulo `z` (`z^K = 0`) to a common
coprime approximate factorization `(G0, H0, U0, V0)`. -/
theorem hensel_factor_unique [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d1 d2 z K G0 H0 U0 V0 A0 B0 C1 C2 G1 H1 G2 H2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P (succ (d1 + d2)) ≐ P)
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyTrunc q F N H0 (succ d2) ≐ H0)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub q F N P (jetMul q F R S N G0 H0) ≐ jetAct q F R S N z A0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0)
    (hG1 : Γ ⊢[PRAAx] polyMonic q F R S N G1 d1)
    (hH1 : Γ ⊢[PRAAx] polyTrunc q F N H1 (succ d2) ≐ H1)
    (hP1 : Γ ⊢[PRAAx] jetMul q F R S N G1 H1 ≐ P)
    (hC1 : Γ ⊢[PRAAx] polySub q F N G1 G0 ≐ jetAct q F R S N z C1)
    (hG2 : Γ ⊢[PRAAx] polyMonic q F R S N G2 d1)
    (hH2 : Γ ⊢[PRAAx] polyTrunc q F N H2 (succ d2) ≐ H2)
    (hP2 : Γ ⊢[PRAAx] jetMul q F R S N G2 H2 ≐ P)
    (hC2 : Γ ⊢[PRAAx] polySub q F N G2 G0 ≐ jetAct q F R S N z C2) :
    Γ ⊢[PRAAx] G1 ≐ G2 ⋏ H1 ≐ H2 := by
  have pos := le_trans Common.one_le_two hq
  have hl := hensel_factor_lift q F R S N P d1 d2 z K G0 H0 U0 V0 A0 B0
    hq hF hR hz hzK hd1 hN hP hG0 hH0 hU0 hV0 hE0 hEB0
  let G := henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 K
  let H := henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 K
  let U := henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 K
  let V := henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 K
  let CG := henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 K
  have hG0_red := poly_red_of_trunc q F N G0 (succ d1) pos hG0.andE₂.andE₁
  have hG1_red := poly_red_of_trunc q F N G1 (succ d1) pos hG1.andE₂.andE₁
  have hG2_red := poly_red_of_trunc q F N G2 (succ d1) pos hG2.andE₂.andE₁
  have hG_eq := hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hG_sub : Γ ⊢[PRAAx] polySub q F N G G0 ≐ jetAct q F R S N z CG :=
    (poly_sub_congr q F N (hG_eq.eqTrans (jet_add_comm q F N G0 _)) (.eqRefl G0)).eqTrans
      (poly_add_sub_cancel q F N (jetAct q F R S N z CG) G0 pos (poly_act_red q F R S N z CG pos) hG0_red)
  have hSubDiff : ∀ (Gi Ci : PTm n),
      (Γ ⊢[PRAAx] jetScale q F N one Gi ≐ Gi) →
      (Γ ⊢[PRAAx] polySub q F N Gi G0 ≐ jetAct q F R S N z Ci) →
      (Γ ⊢[PRAAx] polySub q F N Gi G ≐ jetAct q F R S N z (polySub q F N Ci CG)) := by
    intro Gi Ci hGi_red hCi
    have h1 : Γ ⊢[PRAAx] polySub q F N Gi G ≐ polySub q F N (polySub q F N Gi G0) (polySub q F N G G0) := by
      let d1_ := polySub q F N Gi G0
      let d2_ := polySub q F N G G0
      have hGi_eq := poly_add_of_sub_eq q F N Gi G0 d1_ pos hGi_red hG0_red (.eqRefl _)
      have hG_eq' := poly_add_of_sub_eq q F N G G0 d2_ pos
        (poly_red_of_trunc q F N G (succ d1) pos hl.andE₁.andE₂.andE₁) hG0_red (.eqRefl _)
      refine (poly_sub_congr q F N hGi_eq hG_eq').eqTrans ?_
      refine (jet_add_congr q F N (.eqRefl _) (poly_neg_add q F N d2_ G0 pos)).eqTrans ?_
      refine (jet_add_congr q F N (.eqRefl _) (jet_add_comm q F N (polyNeg q F N d2_) (polyNeg q F N G0))).eqTrans ?_
      refine (jet_add_assoc q F N (jetAdd q F N d1_ G0) (polyNeg q F N G0) (polyNeg q F N d2_) pos).eqSymm.eqTrans ?_
      exact jet_add_congr q F N (poly_add_sub_cancel q F N d1_ G0 pos
        (poly_sub_red q F N Gi G0 pos hGi_red) hG0_red) (.eqRefl _)
    exact h1.eqTrans ((poly_sub_congr q F N hCi hG_sub).eqTrans
      (poly_act_sub_poly q F R S N z Ci CG pos hF).eqSymm)
  have u1 := hensel_factor_unique_at q F R S N d1 d2 z K G H G1 H1 U V (polySub q F N C1 CG)
    hq hF hR hd1 hN hz hzK hl.andE₁ hG1 hl.andE₂.andE₁ hH1 hl.andE₂.andE₂.andE₁
    hl.andE₂.andE₂.andE₂.andE₁ hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    (hl.andE₂.andE₂.andE₂.andE₂.andE₁.eqSymm.eqTrans hP1.eqSymm) (hSubDiff G1 C1 hG1_red hC1)
  have u2 := hensel_factor_unique_at q F R S N d1 d2 z K G H G2 H2 U V (polySub q F N C2 CG)
    hq hF hR hd1 hN hz hzK hl.andE₁ hG2 hl.andE₂.andE₁ hH2 hl.andE₂.andE₂.andE₁
    hl.andE₂.andE₂.andE₂.andE₁ hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    (hl.andE₂.andE₂.andE₂.andE₂.andE₁.eqSymm.eqTrans hP2.eqSymm) (hSubDiff G2 C2 hG2_red hC2)
  exact .andI (u1.andE₁.eqTrans u2.andE₁.eqSymm) (u1.andE₂.eqTrans u2.andE₂.eqSymm)

end HenselFactorLift

/-! ## Section 3: Monic Cofactors, Functorial Transport, Specializations, and Root Extraction -/

section HenselFactorApplications

variable [Coefficients]

/-- If `P` and `G` are monic of degrees `d1 + d2` and `d1`, `deg H ≤ d2`, and `P ≐ G * H`,
then `H` is monic of degree `d2`. -/
theorem hensel_factor_monic_cofactor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P G H d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N P (d1 + d2))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ d2) ≐ H)
    (hMul : Γ ⊢[PRAAx] P ≐ jetMul q F R S N G H) :
    Γ ⊢[PRAAx] polyMonic q F R S N H d2 := by
  have pos := le_trans Common.one_le_two hq
  have hd2N : Γ ⊢[PRAAx] lt d2 N := lt_of_le_of_lt (le_add_left d2 d1) hP.andE₁
  have hd21N : Γ ⊢[PRAAx] lt (d2 + d1) N :=
    lt_congr (add_comm d1 d2) (.eqRefl N) hP.andE₁
  have hlead := poly_mul_leading_at q F R S N H G d2 d1 hq hF hR hG hH hd21N
  have hcoeff : Γ ⊢[PRAAx] entry H d2 ≐ coeffUnit q F R S :=
    hlead.eqSymm.eqTrans
      ((entry_congr (jet_mul_comm q F R S N G H pos hF).eqSymm (.eqRefl _)).eqTrans
        ((entry_congr hMul.eqSymm (add_comm d2 d1)).eqTrans hP.andE₂.andE₂))
  exact .andI hd2N (.andI hH hcoeff)

/-- Entrywise `coeffHom` transport `jetMap` commutes with scalar multiplication `jetScale`. -/
theorem jet_map_scale_of_hom [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N c A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] jetMap φ N x (jetScale q F N c A) ≐
      jetScale q' F' N c (jetMap φ N x A) := by
  refine sequence_congr_bounded (jetMapBody φ) jetScaleBody _ _ _ ?_
  ipra_enter [hi] with [hq, hF, hR, hq', hF', hR', hom] using
    [subst_coeffHom, subst_jetScale, subst_jetScaleData, subst_jetMap, subst_pairT, pw]
  ipra_scope i sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
    q2 := q', F2 := F', R2 := R', S2 := S', x1 := x, N1 := N, c1 := c, A1 := A]
  refine (jet_map_body φ x1 (jetScale q1 F1 N1 c1 A1) i).eqTrans ?_
  refine (congrInst2 φ (jet_scale_at q1 F1 N1 c1 A1 i hi) (.eqRefl x1)).eqTrans ?_
  refine (coeff_map_scale_of_hom φ q1 F1 R1 S1 q2 F2 R2 S2 x1 c1 (entry A1 i)
    hq hF hR hq' hF' hR' hom).eqTrans ?_
  exact (scalar_right_congr q2 F2 c1 (jet_map_at φ N1 x1 A1 i hi).eqSymm).eqTrans
    (jet_scale_body q2 F2 c1 (jetMap φ N1 x1 A1) i).eqSymm

/-- Entrywise `coeffHom` transport `jetMap` commutes with modular negation `polyNeg`. -/
theorem jet_map_polyNeg [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] jetMap φ N x (polyNeg q F N A) ≐
      polyNeg q' F' N (jetMap φ N x A) := by
  unfold polyNeg
  refine sequence_congr_bounded (jetMapBody φ) jetScaleBody _ _ _ ?_
  ipra_enter [hi] with [hq, hF, hR, hq', hF', hR', hom] using
    [subst_coeffHom, subst_jetScale, subst_jetScaleData, subst_jetMap, subst_pairT, PTm.subst_pred, pw]
  ipra_scope i sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
    q2 := q', F2 := F', R2 := R', S2 := S', x1 := x, N1 := N, A1 := A]
  refine (jet_map_body φ x1 (jetScale q1 F1 N1 (pred q1) A1) i).eqTrans ?_
  refine (congrInst2 φ (jet_scale_at q1 F1 N1 (pred q1) A1 i hi) (.eqRefl x1)).eqTrans ?_
  refine (coeff_map_neg φ q1 F1 R1 S1 q2 F2 R2 S2 x1 (entry A1 i)
    hq hF hR hq' hF' hR' hom).eqTrans ?_
  exact (scalar_right_congr q2 F2 (pred q2) (jet_map_at φ N1 x1 A1 i hi).eqSymm).eqTrans
    (jet_scale_body q2 F2 (pred q2) (jetMap φ N1 x1 A1) i).eqSymm

/-- Entrywise `coeffHom` transport `jetMap` commutes with modular subtraction `polySub`. -/
theorem jet_map_polySub [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] jetMap φ N x (polySub q F N A B) ≐
      polySub q' F' N (jetMap φ N x A) (jetMap φ N x B) :=
  (jet_map_add φ q F R S q' F' R' S' x N A (polyNeg q F N B) hom).eqTrans
    (jet_add_congr q' F' N (.eqRefl _)
      (jet_map_polyNeg φ q F R S q' F' R' S' x N B hq hF hR hq' hF' hR' hom))

/-- Entrywise `coeffHom` transport `jetMap` commutes with monomial construction `polyMonomial`. -/
theorem jet_map_polyMonomial [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N k c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] jetMap φ N x (polyMonomial q F N k c) ≐
      polyMonomial q' F' N k (inst2 φ c x) := by
  refine sequence_congr_bounded (jetMapBody φ) polyMonomialBody _ _ _ ?_
  ipra_enter [hi] with [hq, hF, hR, hq', hF', hR', hom] using
    [subst_coeffHom, subst_polyMonomial, subst_inst2, subst_pairT, pw]
  ipra_scope i sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
    q2 := q', F2 := F', R2 := R', S2 := S', x1 := x, N1 := N, k1 := k, c1 := c]
  refine (jet_map_body φ x1 (polyMonomial q1 F1 N1 k1 c1) i).eqTrans ?_
  refine (congrInst2 φ (poly_monomial_at q1 F1 N1 k1 c1 i hi) (.eqRefl x1)).eqTrans ?_
  refine (coeff_map_scale_of_hom φ q1 F1 R1 S1 q2 F2 R2 S2 x1 (eqb i k1) c1
    hq hF hR hq' hF' hR' hom).eqTrans ?_
  exact (poly_monomial_at q2 F2 N1 k1 (inst2 φ c1 x1) i hi).eqSymm.eqTrans
    (sequence_decode polyMonomialBody hi)

/-- Entrywise `coeffHom` transport `jetMap` commutes with degree truncation `polyTrunc`. -/
theorem jet_map_polyTrunc [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N A d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] jetMap φ N x (polyTrunc q F N A d) ≐
      polyTrunc q' F' N (jetMap φ N x A) d := by
  refine sequence_congr_bounded (jetMapBody φ) polyTruncBody _ _ _ ?_
  ipra_enter [hi] with [hq, hF, hR, hq', hF', hR', hom] using
    [subst_coeffHom, subst_polyTrunc, subst_jetMap, subst_pairT, pw]
  ipra_scope i sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
    q2 := q', F2 := F', R2 := R', S2 := S', x1 := x, N1 := N, A1 := A, d1 := d]
  refine (jet_map_body φ x1 (polyTrunc q1 F1 N1 A1 d1) i).eqTrans ?_
  refine (congrInst2 φ (poly_trunc_at q1 F1 N1 A1 d1 i hi) (.eqRefl x1)).eqTrans ?_
  refine (coeff_map_scale_of_hom φ q1 F1 R1 S1 q2 F2 R2 S2 x1 (sg (monus d1 i)) (entry A1 i)
    hq hF hR hq' hF' hR' hom).eqTrans ?_
  refine (scalar_right_congr q2 F2 (sg (monus d1 i)) (jet_map_at φ N1 x1 A1 i hi).eqSymm).eqTrans ?_
  exact (poly_trunc_at q2 F2 N1 (jetMap φ N1 x1 A1) d1 i hi).eqSymm.eqTrans
    (sequence_decode polyTruncBody hi)

/-- Entrywise `coeffHom` transport `jetMap` commutes with coefficient action `jetAct`. -/
private theorem jet_map_act_aux
    (φ : PTm 2) (q F R S q' F' R' S' x N c A : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] jetMap φ N x (jetAct q F R S N c A) ≐
      jetAct q' F' R' S' N (inst2 φ c x) (jetMap φ N x A) := by
  refine sequence_congr_bounded (jetMapBody φ) jetActBody _ _ _ ?_
  ipra_enter [hi] with [hom] using
    [subst_coeffHom, subst_jetAct, subst_jetActData, subst_jetMap, subst_inst2, subst_pairT]
  ipra_scope i sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
    q2 := q', F2 := F', R2 := R', S2 := S', x1 := x, N1 := N, c1 := c, A1 := A]
  refine (jet_map_body φ x1 (jetAct q1 F1 R1 S1 N1 c1 A1) i).eqTrans ?_
  refine (congrInst2 φ (jet_act_at q1 F1 R1 S1 N1 c1 A1 i hi) (.eqRefl x1)).eqTrans ?_
  refine (coeff_map_mul φ q1 F1 R1 S1 q2 F2 R2 S2 x1 c1 (entry A1 i) hom).eqTrans ?_
  exact (mul_pair_congr q2 F2 R2 S2 (.eqRefl (inst2 φ c1 x1))
      (jet_map_at φ N1 x1 A1 i hi).eqSymm).eqTrans
    (jet_act_body q2 F2 R2 S2 (inst2 φ c1 x1) (jetMap φ N1 x1 A1) i).eqSymm

/-- Entrywise `coeffHom` transport `jetMap` preserves monicity `polyMonic`. -/
theorem jet_map_polyMonic [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N G d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMonic q' F' R' S' N (jetMap φ N x G) d := by
  have hT : Γ ⊢[PRAAx] polyTrunc q' F' N (jetMap φ N x G) (succ d) ≐ jetMap φ N x G :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N G (succ d) hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x hG.andE₂.andE₁)
  have hL : Γ ⊢[PRAAx] entry (jetMap φ N x G) d ≐ coeffUnit q' F' R' S' :=
    (jet_map_at φ N x G d hG.andE₁).eqTrans
      ((congrInst2 φ hG.andE₂.andE₂ (.eqRefl x)).eqTrans hom.andE₂.andE₁)
  exact .andI hG.andE₁ (.andI hT hL)

/-- Entrywise `coeffHom` transport `jetMap` commutes with monic division (`polyDivQ` and `polyDivR`). -/
theorem jet_map_polyDiv [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N G d A s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d + s) ≐ A)
    (hds : Γ ⊢[PRAAx] le (d + s) N) :
    let G' := jetMap φ N x G
    let A' := jetMap φ N x A
    Γ ⊢[PRAAx] jetMap φ N x (polyDivQ q F R S N G d A s) ≐ polyDivQ q' F' R' S' N G' d A' s ⋏
      jetMap φ N x (polyDivR q F R S N G d A s) ≐ polyDivR q' F' R' S' N G' d A' s := by
  intro G' A'
  have sp1 := poly_div_spec q F R S N G d A s hq hF hR hG hA hds
  let Q1 := polyDivQ q F R S N G d A s
  let R1 := polyDivR q F R S N G d A s
  have hG' := jet_map_polyMonic φ q F R S q' F' R' S' x N G d hq hF hR hq' hF' hR' hom hG
  have hA' : Γ ⊢[PRAAx] polyTrunc q' F' N A' (d + s) ≐ A' :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N A (d + s) hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x hA)
  have hQ1' : Γ ⊢[PRAAx] polyTrunc q' F' N (jetMap φ N x Q1) s ≐ jetMap φ N x Q1 :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N Q1 s hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x sp1.andE₁)
  have hR1' : Γ ⊢[PRAAx] polyTrunc q' F' N (jetMap φ N x R1) d ≐ jetMap φ N x R1 :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N R1 d hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x sp1.andE₂.andE₁)
  have sp2 := poly_div_spec q' F' R' S' N G' d A' s hq' hF' hR' hG' hA' hds
  have heq : Γ ⊢[PRAAx]
      jetAdd q' F' N (jetMul q' F' R' S' N (jetMap φ N x Q1) G') (jetMap φ N x R1) ≐
      jetAdd q' F' N (jetMul q' F' R' S' N (polyDivQ q' F' R' S' N G' d A' s) G')
        (polyDivR q' F' R' S' N G' d A' s) := by
    refine (jet_add_congr q' F' N (jet_map_mul φ q F R S q' F' R' S' x N Q1 G hom).eqSymm
      (.eqRefl _)).eqTrans ?_
    exact (jet_map_add φ q F R S q' F' R' S' x N (jetMul q F R S N Q1 G) R1 hom).eqSymm.eqTrans
      ((jet_map_congr φ N x sp1.andE₂.andE₂.eqSymm).eqTrans sp2.andE₂.andE₂)
  exact poly_div_unique q' F' R' S' N G' (jetMap φ N x Q1) (jetMap φ N x R1)
    (polyDivQ q' F' R' S' N G' d A' s) (polyDivR q' F' R' S' N G' d A' s) s d hq' hF' hR' hG'
    hQ1' sp2.andE₁ hR1' sp2.andE₂.andE₁ (le_congr (add_comm d s) (.eqRefl N) hds) heq

/-- Any `coeffHom` preserves Hensel polynomial factorizations and agrees with the direct Hensel
factorization lift constructed in the target ring. -/
theorem hom_preserves_hensel_factor [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N P d1 d2 z K G0 H0 U0 V0 A0 B0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P (succ (d1 + d2)) ≐ P)
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyTrunc q F N H0 (succ d2) ≐ H0)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub q F N P (jetMul q F R S N G0 H0) ≐ jetAct q F R S N z A0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0) :
    let G := henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 K
    let H := henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 K
    let U := henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 K
    let V := henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 K
    let CG := henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 K
    let CH := henselFactorWitCH q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 K
    let P' := jetMap φ N x P
    let G0' := jetMap φ N x G0
    let H0' := jetMap φ N x H0
    let U0' := jetMap φ N x U0
    let V0' := jetMap φ N x V0
    let G_tgt := henselFactorG q' F' R' S' N P' d1 d2 G0' H0' U0' V0' K
    let H_tgt := henselFactorH q' F' R' S' N P' d1 d2 G0' H0' U0' V0' K
    Γ ⊢[PRAAx] polyMonic q' F' R' S' N (jetMap φ N x G) d1 ⋏
      polyTrunc q' F' N (jetMap φ N x H) (succ d2) ≐ jetMap φ N x H ⋏
      polyTrunc q' F' N (jetMap φ N x U) d2 ≐ jetMap φ N x U ⋏
      polyTrunc q' F' N (jetMap φ N x V) d1 ≐ jetMap φ N x V ⋏
      P' ≐ jetMul q' F' R' S' N (jetMap φ N x G) (jetMap φ N x H) ⋏
      jetAdd q' F' N (jetMul q' F' R' S' N (jetMap φ N x U) (jetMap φ N x G))
        (jetMul q' F' R' S' N (jetMap φ N x V) (jetMap φ N x H)) ≐ jetUnit q' F' R' S' N ⋏
      jetMap φ N x G ≐ jetAdd q' F' N G0' (jetAct q' F' R' S' N (inst2 φ z x) (jetMap φ N x CG)) ⋏
      jetMap φ N x H ≐ jetAdd q' F' N H0' (jetAct q' F' R' S' N (inst2 φ z x) (jetMap φ N x CH)) ⋏
      jetMap φ N x G ≐ G_tgt ⋏
      jetMap φ N x H ≐ H_tgt := by
  intro G H U V CG CH P' G0' H0' U0' V0' G_tgt H_tgt
  have hl := hensel_factor_lift q F R S N P d1 d2 z K G0 H0 U0 V0 A0 B0
    hq hF hR hz hzK hd1 hN hP hG0 hH0 hU0 hV0 hE0 hEB0
  have hGm := jet_map_polyMonic φ q F R S q' F' R' S' x N G d1 hq hF hR hq' hF' hR' hom hl.andE₁
  have hHt : Γ ⊢[PRAAx] polyTrunc q' F' N (jetMap φ N x H) (succ d2) ≐ jetMap φ N x H :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N H (succ d2) hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x hl.andE₂.andE₁)
  have hUt : Γ ⊢[PRAAx] polyTrunc q' F' N (jetMap φ N x U) d2 ≐ jetMap φ N x U :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N U d2 hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x hl.andE₂.andE₂.andE₁)
  have hVt : Γ ⊢[PRAAx] polyTrunc q' F' N (jetMap φ N x V) d1 ≐ jetMap φ N x V :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N V d1 hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x hl.andE₂.andE₂.andE₂.andE₁)
  have hPeq : Γ ⊢[PRAAx] P' ≐ jetMul q' F' R' S' N (jetMap φ N x G) (jetMap φ N x H) :=
    (jet_map_congr φ N x hl.andE₂.andE₂.andE₂.andE₂.andE₁).eqTrans
      (jet_map_mul φ q F R S q' F' R' S' x N G H hom)
  have hBezeq : Γ ⊢[PRAAx]
      jetAdd q' F' N (jetMul q' F' R' S' N (jetMap φ N x U) (jetMap φ N x G))
        (jetMul q' F' R' S' N (jetMap φ N x V) (jetMap φ N x H)) ≐
      jetUnit q' F' R' S' N :=
    (jet_add_congr q' F' N
        (jet_map_mul φ q F R S q' F' R' S' x N U G hom).eqSymm
        (jet_map_mul φ q F R S q' F' R' S' x N V H hom).eqSymm).eqTrans
      ((jet_map_add φ q F R S q' F' R' S' x N _ _ hom).eqSymm.eqTrans
        ((jet_map_congr φ N x hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁).eqTrans
          (jet_map_unit φ q F R S q' F' R' S' x N hom)))
  have hGc : Γ ⊢[PRAAx] jetMap φ N x G ≐
      jetAdd q' F' N G0' (jetAct q' F' R' S' N (inst2 φ z x) (jetMap φ N x CG)) :=
    (jet_map_congr φ N x hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁).eqTrans
      ((jet_map_add φ q F R S q' F' R' S' x N G0 _ hom).eqTrans
        (jet_add_congr q' F' N (.eqRefl G0') (jet_map_act_aux φ q F R S q' F' R' S' x N z CG hom)))
  have hHc : Γ ⊢[PRAAx] jetMap φ N x H ≐
      jetAdd q' F' N H0' (jetAct q' F' R' S' N (inst2 φ z x) (jetMap φ N x CH)) :=
    (jet_map_congr φ N x hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂).eqTrans
      ((jet_map_add φ q F R S q' F' R' S' x N H0 _ hom).eqTrans
        (jet_add_congr q' F' N (.eqRefl H0') (jet_map_act_aux φ q F R S q' F' R' S' x N z CH hom)))
  have hz' : Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ z x) ≐ inst2 φ z x :=
    (coeff_map_scale_one φ q F R S q' F' R' S' x z hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (congrInst2 φ hz (.eqRefl x))
  have hzK' : Γ ⊢[PRAAx] coeffPower q' F' R' S' (inst2 φ z x) K ≐ coeffZero q' F' :=
    (coeff_map_power φ q F R S q' F' R' S' x z K hom).eqSymm.eqTrans
      ((congrInst2 φ hzK (.eqRefl x)).eqTrans hom.andE₁)
  have hP' : Γ ⊢[PRAAx] polyTrunc q' F' N P' (succ (d1 + d2)) ≐ P' :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N P (succ (d1 + d2)) hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x hP)
  have hG0' := jet_map_polyMonic φ q F R S q' F' R' S' x N G0 d1 hq hF hR hq' hF' hR' hom hG0
  have hH0' : Γ ⊢[PRAAx] polyTrunc q' F' N H0' (succ d2) ≐ H0' :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N H0 (succ d2) hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x hH0)
  have hU0' : Γ ⊢[PRAAx] polyTrunc q' F' N U0' d2 ≐ U0' :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N U0 d2 hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x hU0)
  have hV0' : Γ ⊢[PRAAx] polyTrunc q' F' N V0' d1 ≐ V0' :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N V0 d1 hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x hV0)
  have hE0' : Γ ⊢[PRAAx] polySub q' F' N P' (jetMul q' F' R' S' N G0' H0') ≐
      jetAct q' F' R' S' N (inst2 φ z x) (jetMap φ N x A0) :=
    (poly_sub_congr q' F' N (.eqRefl P') (jet_map_mul φ q F R S q' F' R' S' x N G0 H0 hom).eqSymm).eqTrans
      ((jet_map_polySub φ q F R S q' F' R' S' x N P _ hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
        ((jet_map_congr φ N x hE0).eqTrans
          (jet_map_act_aux φ q F R S q' F' R' S' x N z A0 hom)))
  have hEB0' : Γ ⊢[PRAAx] polySub q' F' N
      (jetAdd q' F' N (jetMul q' F' R' S' N U0' G0') (jetMul q' F' R' S' N V0' H0'))
      (jetUnit q' F' R' S' N) ≐ jetAct q' F' R' S' N (inst2 φ z x) (jetMap φ N x B0) := by
    refine (poly_sub_congr q' F' N
      (jet_add_congr q' F' N (jet_map_mul φ q F R S q' F' R' S' x N U0 G0 hom).eqSymm
        (jet_map_mul φ q F R S q' F' R' S' x N V0 H0 hom).eqSymm)
      (jet_map_unit φ q F R S q' F' R' S' x N hom).eqSymm).eqTrans ?_
    refine (poly_sub_congr q' F' N
      (jet_map_add φ q F R S q' F' R' S' x N _ _ hom).eqSymm (.eqRefl _)).eqTrans ?_
    exact (jet_map_polySub φ q F R S q' F' R' S' x N _ _ hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      ((jet_map_congr φ N x hEB0).eqTrans (jet_map_act_aux φ q F R S q' F' R' S' x N z B0 hom))
  have hl_tgt := hensel_factor_lift q' F' R' S' N P' d1 d2 (inst2 φ z x) K G0' H0' U0' V0'
    (jetMap φ N x A0) (jetMap φ N x B0) hq' hF' hR' hz' hzK' hd1 hN hP' hG0' hH0' hU0' hV0' hE0' hEB0'
  have pos' := le_trans Common.one_le_two hq'
  have hG0'_red := poly_red_of_trunc q' F' N G0' (succ d1) pos' hG0'.andE₂.andE₁
  have hGmap_sub : Γ ⊢[PRAAx] polySub q' F' N (jetMap φ N x G) G0' ≐
      jetAct q' F' R' S' N (inst2 φ z x) (jetMap φ N x CG) :=
    (poly_sub_congr q' F' N (hGc.eqTrans (jet_add_comm q' F' N G0' _)) (.eqRefl G0')).eqTrans
      (poly_add_sub_cancel q' F' N _ G0' pos' (poly_act_red q' F' R' S' N _ _ pos') hG0'_red)
  have hGtgt_sub : Γ ⊢[PRAAx] polySub q' F' N G_tgt G0' ≐
      jetAct q' F' R' S' N (inst2 φ z x)
        (henselFactorWitCG q' F' R' S' N P' d1 d2 (inst2 φ z x) G0' H0' U0' V0'
          (jetMap φ N x A0) (jetMap φ N x B0) K) :=
    (poly_sub_congr q' F' N
      (hl_tgt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.eqTrans (jet_add_comm q' F' N G0' _))
      (.eqRefl G0')).eqTrans
      (poly_add_sub_cancel q' F' N _ G0' pos' (poly_act_red q' F' R' S' N _ _ pos') hG0'_red)
  have hu := hensel_factor_unique q' F' R' S' N P' d1 d2 (inst2 φ z x) K G0' H0' U0' V0'
    (jetMap φ N x A0) (jetMap φ N x B0) (jetMap φ N x CG) _
    (jetMap φ N x G) (jetMap φ N x H) G_tgt H_tgt
    hq' hF' hR' hz' hzK' hd1 hN hP' hG0' hH0' hU0' hV0' hE0' hEB0'
    hGm hHt hPeq.eqSymm hGmap_sub
    hl_tgt.andE₁ hl_tgt.andE₂.andE₁ hl_tgt.andE₂.andE₂.andE₂.andE₂.andE₁.eqSymm hGtgt_sub
  exact .andI hGm (.andI hHt (.andI hUt (.andI hVt
    (.andI hPeq (.andI hBezeq (.andI hGc (.andI hHc hu)))))))

/-- The `coeffHom`-image of a Hensel factorization equals any exact factorization in the target ring
congruent to the mapped initial left factor modulo `(φ(z))`. -/
theorem hom_hensel_factor_eq_unique [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N P d1 d2 z K G0 H0 U0 V0 A0 B0 C2 G' H' : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P (succ (d1 + d2)) ≐ P)
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyTrunc q F N H0 (succ d2) ≐ H0)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub q F N P (jetMul q F R S N G0 H0) ≐ jetAct q F R S N z A0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0)
    (hG' : Γ ⊢[PRAAx] polyMonic q' F' R' S' N G' d1)
    (hH' : Γ ⊢[PRAAx] polyTrunc q' F' N H' (succ d2) ≐ H')
    (hP' : Γ ⊢[PRAAx] jetMul q' F' R' S' N G' H' ≐ jetMap φ N x P)
    (hC2 : Γ ⊢[PRAAx] polySub q' F' N G' (jetMap φ N x G0) ≐
      jetAct q' F' R' S' N (inst2 φ z x) C2) :
    Γ ⊢[PRAAx] jetMap φ N x (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 K) ≐ G' ⋏
      jetMap φ N x (henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 K) ≐ H' := by
  have hp := hom_preserves_hensel_factor φ q F R S q' F' R' S' x N P d1 d2 z K G0 H0 U0 V0 A0 B0
    hq hF hR hq' hF' hR' hom hz hzK hd1 hN hP hG0 hH0 hU0 hV0 hE0 hEB0
  have pos' := le_trans Common.one_le_two hq'
  have hz' : Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ z x) ≐ inst2 φ z x :=
    (coeff_map_scale_one φ q F R S q' F' R' S' x z hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (congrInst2 φ hz (.eqRefl x))
  have hzK' : Γ ⊢[PRAAx] coeffPower q' F' R' S' (inst2 φ z x) K ≐ coeffZero q' F' :=
    (coeff_map_power φ q F R S q' F' R' S' x z K hom).eqSymm.eqTrans
      ((congrInst2 φ hzK (.eqRefl x)).eqTrans hom.andE₁)
  have hPmap : Γ ⊢[PRAAx] polyTrunc q' F' N (jetMap φ N x P) (succ (d1 + d2)) ≐ jetMap φ N x P :=
    (jet_map_polyTrunc φ q F R S q' F' R' S' x N P (succ (d1 + d2)) hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (jet_map_congr φ N x hP)
  have hG0' := jet_map_polyMonic φ q F R S q' F' R' S' x N G0 d1 hq hF hR hq' hF' hR' hom hG0
  have hG0'_red := poly_red_of_trunc q' F' N (jetMap φ N x G0) (succ d1) pos' hG0'.andE₂.andE₁
  have hC1 : Γ ⊢[PRAAx] polySub q' F' N (jetMap φ N x (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 K))
      (jetMap φ N x G0) ≐ jetAct q' F' R' S' N (inst2 φ z x)
        (jetMap φ N x (henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 K)) :=
    (poly_sub_congr q' F' N
      (hp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.eqTrans (jet_add_comm q' F' N _ _))
      (.eqRefl _)).eqTrans
      (poly_add_sub_cancel q' F' N _ (jetMap φ N x G0) pos' (poly_act_red q' F' R' S' N _ _ pos') hG0'_red)
  have hGmap_sub : Γ ⊢[PRAAx] polySub q' F' N G' (jetMap φ N x (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 K)) ≐
      jetAct q' F' R' S' N (inst2 φ z x) (polySub q' F' N C2
        (jetMap φ N x (henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 K))) := by
    let CG' := jetMap φ N x (henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 K)
    let Gmap := jetMap φ N x (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 K)
    let G0' := jetMap φ N x G0
    have h1 := poly_add_of_sub_eq q' F' N G' G0' _ pos'
      (poly_red_of_trunc q' F' N G' (succ d1) pos' hG'.andE₂.andE₁) hG0'_red (.eqRefl _)
    have h2 := poly_add_of_sub_eq q' F' N Gmap G0' _ pos'
      (poly_red_of_trunc q' F' N Gmap (succ d1) pos' hp.andE₁.andE₂.andE₁) hG0'_red (.eqRefl _)
    have hsub : Γ ⊢[PRAAx] polySub q' F' N G' Gmap ≐
        polySub q' F' N (polySub q' F' N G' G0') (polySub q' F' N Gmap G0') := by
      refine (poly_sub_congr q' F' N h1 h2).eqTrans ?_
      refine (jet_add_congr q' F' N (.eqRefl _) (poly_neg_add q' F' N (polySub q' F' N Gmap G0') G0' pos')).eqTrans ?_
      refine (jet_add_congr q' F' N (.eqRefl _) (jet_add_comm q' F' N _ (polyNeg q' F' N G0'))).eqTrans ?_
      refine (jet_add_assoc q' F' N (jetAdd q' F' N _ G0') (polyNeg q' F' N G0') _ pos').eqSymm.eqTrans ?_
      exact jet_add_congr q' F' N (poly_add_sub_cancel q' F' N _ G0' pos'
        (poly_sub_red q' F' N G' G0' pos' (poly_red_of_trunc q' F' N G' (succ d1) pos' hG'.andE₂.andE₁))
        hG0'_red) (.eqRefl _)
    exact hsub.eqTrans ((poly_sub_congr q' F' N hC2 hC1).eqTrans
      (poly_act_sub_poly q' F' R' S' N (inst2 φ z x) C2 CG' pos' hF').eqSymm)
  have hu := hensel_factor_unique_at q' F' R' S' N d1 d2 (inst2 φ z x) K
    (jetMap φ N x (henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 K))
    (jetMap φ N x (henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 K))
    G' H'
    (jetMap φ N x (henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 K))
    (jetMap φ N x (henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 K))
    _ hq' hF' hR' hd1 hN hz' hzK'
    hp.andE₁ hG' hp.andE₂.andE₁ hH' hp.andE₂.andE₂.andE₁ hp.andE₂.andE₂.andE₂.andE₁
    hp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    (hp.andE₂.andE₂.andE₂.andE₂.andE₁.eqSymm.eqTrans hP'.eqSymm)
    hGmap_sub
  exact .andI hu.andE₁.eqSymm hu.andE₂.eqSymm

/-- Constructive `p`-adic Hensel polynomial factorization lift modulo `p^k` (`p ≥ 2`, `k ≥ 1`). -/
theorem padic_hensel_factor_lift [ModularCoefficients] [UnitalCoefficients]
    (p k F R S N P d1 d2 G0 H0 U0 V0 A0 B0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hP : Γ ⊢[PRAAx] polyTrunc (pw p k) F N P (succ (d1 + d2)) ≐ P)
    (hG0 : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N H0 (succ d2) ≐ H0)
    (hU0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub (pw p k) F N P (jetMul (pw p k) F R S N G0 H0) ≐
      jetScale (pw p k) F N p A0)
    (hEB0 : Γ ⊢[PRAAx] polySub (pw p k) F N
      (jetAdd (pw p k) F N (jetMul (pw p k) F R S N U0 G0) (jetMul (pw p k) F R S N V0 H0))
      (jetUnit (pw p k) F R S N) ≐ jetScale (pw p k) F N p B0) :
    let q := pw p k
    let z := coeffScale q F p (coeffUnit q F R S)
    let G := henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 k
    let H := henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 k
    let U := henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 k
    let V := henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 k
    let CG := henselFactorWitCG q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 k
    let CH := henselFactorWitCH q F R S N P d1 d2 z G0 H0 U0 V0 A0 B0 k
    Γ ⊢[PRAAx] polyMonic q F R S N G d1 ⋏
      polyTrunc q F N H (succ d2) ≐ H ⋏
      polyTrunc q F N U d2 ≐ U ⋏
      polyTrunc q F N V d1 ≐ V ⋏
      P ≐ jetMul q F R S N G H ⋏
      jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐ jetUnit q F R S N ⋏
      G ≐ jetAdd q F N G0 (jetScale q F N p CG) ⋏
      H ≐ jetAdd q F N H0 (jetScale q F N p CH) := by
  intro q z G H U V CG CH
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z := coeff_scale_one_scale q F p _ pos
  have hzK : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F :=
    coeff_multiple_nilpotent p k F R S (coeffUnit q F R S) k hp hk hF hR (le_refl k)
  have hE0' := hE0.eqTrans (poly_act_scale_unit q F R S N p A0 hq hF hR).eqSymm
  have hEB0' := hEB0.eqTrans (poly_act_scale_unit q F R S N p B0 hq hF hR).eqSymm
  have hl := hensel_factor_lift q F R S N P d1 d2 z k G0 H0 U0 V0 A0 B0
    hq hF hR hz hzK hd1 hN hP hG0 hH0 hU0 hV0 hE0' hEB0'
  exact .andI hl.andE₁ (.andI hl.andE₂.andE₁ (.andI hl.andE₂.andE₂.andE₁
    (.andI hl.andE₂.andE₂.andE₂.andE₁ (.andI hl.andE₂.andE₂.andE₂.andE₂.andE₁
      (.andI hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI (hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.eqTrans
            (jet_add_congr q F N (.eqRefl G0) (poly_act_scale_unit q F R S N p CG hq hF hR)))
          (hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.eqTrans
            (jet_add_congr q F N (.eqRefl H0) (poly_act_scale_unit q F R S N p CH hq hF hR)))))))))

/-- Uniqueness of `p`-adic Hensel polynomial factorizations congruent modulo `p`. -/
theorem padic_hensel_factor_unique [ModularCoefficients] [UnitalCoefficients]
    (p k F R S N P d1 d2 G0 H0 U0 V0 A0 B0 C1 C2 G1 H1 G2 H2 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hP : Γ ⊢[PRAAx] polyTrunc (pw p k) F N P (succ (d1 + d2)) ≐ P)
    (hG0 : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N H0 (succ d2) ≐ H0)
    (hU0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N V0 d1 ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub (pw p k) F N P (jetMul (pw p k) F R S N G0 H0) ≐
      jetScale (pw p k) F N p A0)
    (hEB0 : Γ ⊢[PRAAx] polySub (pw p k) F N
      (jetAdd (pw p k) F N (jetMul (pw p k) F R S N U0 G0) (jetMul (pw p k) F R S N V0 H0))
      (jetUnit (pw p k) F R S N) ≐ jetScale (pw p k) F N p B0)
    (hG1 : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G1 d1)
    (hH1 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N H1 (succ d2) ≐ H1)
    (hP1 : Γ ⊢[PRAAx] jetMul (pw p k) F R S N G1 H1 ≐ P)
    (hC1 : Γ ⊢[PRAAx] polySub (pw p k) F N G1 G0 ≐ jetScale (pw p k) F N p C1)
    (hG2 : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G2 d1)
    (hH2 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N H2 (succ d2) ≐ H2)
    (hP2 : Γ ⊢[PRAAx] jetMul (pw p k) F R S N G2 H2 ≐ P)
    (hC2 : Γ ⊢[PRAAx] polySub (pw p k) F N G2 G0 ≐ jetScale (pw p k) F N p C2) :
    Γ ⊢[PRAAx] G1 ≐ G2 ⋏ H1 ≐ H2 := by
  let q := pw p k
  let z := coeffScale q F p (coeffUnit q F R S)
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z := coeff_scale_one_scale q F p _ pos
  have hzK : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F :=
    coeff_multiple_nilpotent p k F R S (coeffUnit q F R S) k hp hk hF hR (le_refl k)
  exact hensel_factor_unique q F R S N P d1 d2 z k G0 H0 U0 V0 A0 B0 C1 C2 G1 H1 G2 H2
    hq hF hR hz hzK hd1 hN hP hG0 hH0 hU0 hV0
    (hE0.eqTrans (poly_act_scale_unit q F R S N p A0 hq hF hR).eqSymm)
    (hEB0.eqTrans (poly_act_scale_unit q F R S N p B0 hq hF hR).eqSymm)
    hG1 hH1 hP1 (hC1.eqTrans (poly_act_scale_unit q F R S N p C1 hq hF hR).eqSymm)
    hG2 hH2 hP2 (hC2.eqTrans (poly_act_scale_unit q F R S N p C2 hq hF hR).eqSymm)

/-- Constructive uniformizer/parameter Hensel polynomial factorization lift modulo `p^k`
when `X^e = p • U0`. -/
theorem parameter_hensel_factor_lift [ModularCoefficients] [UnitalCoefficients]
    (p k F R S N P d1 d2 X e U0 G0 H0 U1 V1 A0 B0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXe : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X e ≐ coeffScale (pw p k) F p U0)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hP : Γ ⊢[PRAAx] polyTrunc (pw p k) F N P (succ (d1 + d2)) ≐ P)
    (hG0 : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N H0 (succ d2) ≐ H0)
    (hU1 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N U1 d2 ≐ U1)
    (hV1 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N V1 d1 ≐ V1)
    (hE0 : Γ ⊢[PRAAx] polySub (pw p k) F N P (jetMul (pw p k) F R S N G0 H0) ≐
      jetAct (pw p k) F R S N X A0)
    (hEB0 : Γ ⊢[PRAAx] polySub (pw p k) F N
      (jetAdd (pw p k) F N (jetMul (pw p k) F R S N U1 G0) (jetMul (pw p k) F R S N V1 H0))
      (jetUnit (pw p k) F R S N) ≐ jetAct (pw p k) F R S N X B0) :
    let q := pw p k
    let G := henselFactorG q F R S N P d1 d2 G0 H0 U1 V1 (e * k)
    let H := henselFactorH q F R S N P d1 d2 G0 H0 U1 V1 (e * k)
    let U := henselFactorU q F R S N P d1 d2 G0 H0 U1 V1 (e * k)
    let V := henselFactorV q F R S N P d1 d2 G0 H0 U1 V1 (e * k)
    let CG := henselFactorWitCG q F R S N P d1 d2 X G0 H0 U1 V1 A0 B0 (e * k)
    let CH := henselFactorWitCH q F R S N P d1 d2 X G0 H0 U1 V1 A0 B0 (e * k)
    Γ ⊢[PRAAx] polyMonic q F R S N G d1 ⋏
      polyTrunc q F N H (succ d2) ≐ H ⋏
      polyTrunc q F N U d2 ≐ U ⋏
      polyTrunc q F N V d1 ≐ V ⋏
      P ≐ jetMul q F R S N G H ⋏
      jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐ jetUnit q F R S N ⋏
      G ≐ jetAdd q F N G0 (jetAct q F R S N X CG) ⋏
      H ≐ jetAdd q F N H0 (jetAct q F R S N X CH) :=
  hensel_factor_lift (pw p k) F R S N P d1 d2 X (e * k) G0 H0 U1 V1 A0 B0 hq hF hR hX
    (coeff_parameter_nilpotent p k F R S X e U0 hq hF hR hXe) hd1 hN hP hG0 hH0 hU1 hV1 hE0 hEB0

/-- Uniqueness of uniformizer/parameter Hensel polynomial factorizations congruent modulo `(X)`. -/
theorem parameter_hensel_factor_unique [ModularCoefficients] [UnitalCoefficients]
    (p k F R S N P d1 d2 X e U0 G0 H0 U1 V1 A0 B0 C1 C2 G1 H1 G2 H2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXe : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X e ≐ coeffScale (pw p k) F p U0)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hP : Γ ⊢[PRAAx] polyTrunc (pw p k) F N P (succ (d1 + d2)) ≐ P)
    (hG0 : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G0 d1)
    (hH0 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N H0 (succ d2) ≐ H0)
    (hU1 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N U1 d2 ≐ U1)
    (hV1 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N V1 d1 ≐ V1)
    (hE0 : Γ ⊢[PRAAx] polySub (pw p k) F N P (jetMul (pw p k) F R S N G0 H0) ≐
      jetAct (pw p k) F R S N X A0)
    (hEB0 : Γ ⊢[PRAAx] polySub (pw p k) F N
      (jetAdd (pw p k) F N (jetMul (pw p k) F R S N U1 G0) (jetMul (pw p k) F R S N V1 H0))
      (jetUnit (pw p k) F R S N) ≐ jetAct (pw p k) F R S N X B0)
    (hG1 : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G1 d1)
    (hH1 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N H1 (succ d2) ≐ H1)
    (hP1 : Γ ⊢[PRAAx] jetMul (pw p k) F R S N G1 H1 ≐ P)
    (hC1 : Γ ⊢[PRAAx] polySub (pw p k) F N G1 G0 ≐ jetAct (pw p k) F R S N X C1)
    (hG2 : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N G2 d1)
    (hH2 : Γ ⊢[PRAAx] polyTrunc (pw p k) F N H2 (succ d2) ≐ H2)
    (hP2 : Γ ⊢[PRAAx] jetMul (pw p k) F R S N G2 H2 ≐ P)
    (hC2 : Γ ⊢[PRAAx] polySub (pw p k) F N G2 G0 ≐ jetAct (pw p k) F R S N X C2) :
    Γ ⊢[PRAAx] G1 ≐ G2 ⋏ H1 ≐ H2 :=
  hensel_factor_unique (pw p k) F R S N P d1 d2 X (e * k) G0 H0 U1 V1 A0 B0 C1 C2 G1 H1 G2 H2
    hq hF hR hX (coeff_parameter_nilpotent p k F R S X e U0 hq hF hR hXe) hd1 hN
    hP hG0 hH0 hU1 hV1 hE0 hEB0 hG1 hH1 hP1 hC1 hG2 hH2 hP2 hC2

/-- Truncating an evaluation at `X` below degree `d` does not change `towerEval` when `polyTrunc A d ≐ A`. -/
theorem poly_eval_trunc_eq [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N A d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le d N) (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A) :
    Γ ⊢[PRAAx] towerEval q F R S X N A ≐ towerEval q F R S X d A := by
  have pos := le_trans Common.one_le_two hq
  have hsplit := (tower_eval_congr q F R S (.eqRefl X) (eq_add_of_le hd) (.eqRefl A)).eqTrans
    (tower_eval_split q F R S X d (monus N d) A hq hF hR)
  have htail : Γ ⊢[PRAAx] towerTail q F R S X d (monus N d) A ≐ coeffZero q F := by
    unfold towerTail
    refine fold_zero towerBody q F (monus N d) (crossData q F R S X A d) ?_
    ipra_enter [hi] with [pos, hA, hd] using [subst_crossData, subst_polyTrunc, subst_coeffZero]
    ipra_scope i sh Δ shifting [q, F, R, S, X, A, d, N]
    have hltN : Δ ⊢[PRAAx] lt (d' + i) N' :=
      le_congr (add_succ d' i) (eq_add_of_le hd).eqSymm (add_le_add_left d' hi)
    have hzero := poly_entry_zero_of_trunc q' F' N' A' d' (d' + i) pos hA hltN (le_add_right d' i)
    exact (tower_body_at q' F' R' S' X' A' d' i).eqTrans
      ((mul_pair_congr q' F' R' S' (.eqRefl _) hzero).eqTrans (empty_product q' F' R' S' _))
  have hev_red : Γ ⊢[PRAAx] coeffScale q F one (towerEval q F R S X d A) ≐
      towerEval q F R S X d A :=
    (scalar_right_congr q F one (tower_eval_unit q F R S X d A hq hF hR).eqSymm).eqTrans
      ((one_product q F R S (coeffUnit q F R S) _ pos).eqTrans
        (tower_eval_unit q F R S X d A hq hF hR))
  exact hsplit.eqTrans
    ((sum_congr q F (.eqRefl _) ((mul_pair_congr q F R S (.eqRefl _) htail).eqTrans
      (empty_product q F R S _))).eqTrans
      (coeff_add_zero_of_red q F _ pos hev_red))

/-- Evaluation of a monomial `c · T^k` at `X` equals `X^k · c`. -/
theorem poly_eval_monomial [ModularCoefficients]
    (q F R S X N k c : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] towerEval q F R S X N (polyMonomial q F N k c) ≐
      coeffMul q F R S (coeffPower q F R S X k) c := by
  unfold towerEval towerTail
  have hred : Γ ⊢[PRAAx] coeffScale q F one (inst2 towerBody k
      (crossData q F R S X (polyMonomial q F N k c) zero)) ≐
      inst2 towerBody k (crossData q F R S X (polyMonomial q F N k c) zero) :=
    (scalar_right_congr q F one (tower_summand _ _ _ _ _ _ _)).eqTrans
      ((one_product _ _ _ _ _ _ hq).eqTrans (tower_summand _ _ _ _ _ _ _).eqSymm)
  have hhit := coeff_sum_single_hit towerBody q F N k
    (crossData q F R S X (polyMonomial q F N k c) zero) hq hk hred ?_
  · refine hhit.eqTrans ((tower_summand _ _ _ _ _ _ _).eqTrans ?_)
    exact (mul_pair_congr q F R S (.eqRefl _) (poly_monomial_hit q F N k c hk)).eqTrans
      ((coeff_scalar_right q F R S one (coeffPower q F R S X k) c hq hF).eqTrans
        (one_product q F R S (coeffPower q F R S X k) c hq))
  · ipra_enter [hi, hne] with [hq] using [subst_crossData, subst_polyMonomial, subst_coeffZero]
    ipra_scope i sh Δ shifting [q, F, R, S, X, N, k, c]
    exact (tower_summand q' F' R' S' X' _ i).eqTrans
      ((mul_pair_congr q' F' R' S' (.eqRefl _) (poly_monomial_miss q' F' N' k' c' i hq hi hne)).eqTrans
        (empty_product q' F' R' S' _))

/-- Evaluating the product `(c · T^k) * B` at `X` yields `(X^k · c) · towerEval b B`. -/
theorem poly_eval_monomial_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N k c B b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hkb : Γ ⊢[PRAAx] le (k + b) N) (hB : Γ ⊢[PRAAx] polyTrunc q F N B b ≐ B) :
    Γ ⊢[PRAAx] towerEval q F R S X N (jetMul q F R S N (polyMonomial q F N k c) B) ≐
      coeffMul q F R S (coeffMul q F R S (coeffPower q F R S X k) c)
        (towerEval q F R S X b B) := by
  have pos := le_trans Common.one_le_two hq
  let M := polyMonomial q F N k c
  have hM_t : Γ ⊢[PRAAx] polyTrunc q F N M (succ k) ≐ M :=
    poly_trunc_monomial q F N k c (succ k) pos (le_refl (succ k))
  have hMB_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N M B) (k + b) ≐ jetMul q F R S N M B :=
    poly_trunc_mul_succ_left q F R S N M B k b pos hM_t hB
  have hsplit := (poly_eval_trunc_eq q F R S X N (jetMul q F R S N M B) (k + b) hq hF hR hkb hMB_t).eqTrans
    (tower_eval_split q F R S X k b (jetMul q F R S N M B) hq hF hR)
  have hlow : Γ ⊢[PRAAx] towerEval q F R S X k (jetMul q F R S N M B) ≐ coeffZero q F := by
    unfold towerEval towerTail
    refine fold_zero towerBody q F k
      (crossData q F R S X (jetMul q F R S N (polyMonomial q F N k c) B) zero) ?_
    ipra_enter [hi] with [pos, hkb] using [subst_crossData, subst_jetMul, subst_polyMonomial, subst_coeffZero]
    ipra_scope i sh Δ shifting [q, F, R, S, X, N, k, c, B, b]
    have hiN : Δ ⊢[PRAAx] lt i N' := lt_of_lt_of_le (lt_of_lt_of_le hi (le_add_right k' b')) hkb
    exact (tower_summand q' F' R' S' X' _ i).eqTrans
      ((mul_pair_congr q' F' R' S' (.eqRefl _) (poly_monomial_mul_low q' F' R' S' N' k' c' B' i pos hiN hi)).eqTrans
        (empty_product q' F' R' S' _))
  have htail : Γ ⊢[PRAAx] towerTail q F R S X k b (jetMul q F R S N M B) ≐
      coeffMul q F R S c (towerEval q F R S X b B) := by
    unfold towerTail towerEval
    refine Prf.eqSymm (fold_product towerBody towerBody q F R S c b
      (crossData q F R S X B zero)
      (crossData q F R S X (jetMul q F R S N (polyMonomial q F N k c) B) k) pos ?_)
    ipra_enter [hj] with [pos, hq, hF, hR, hkb] using
      [subst_crossData, subst_coeffMul, subst_jetMul, subst_polyMonomial, pw]
    ipra_scope j sh Δ shifting [q, F, R, S, X, N, k, c, B, b]
    have hkjN : Δ ⊢[PRAAx] lt (k' + j) N' :=
      le_trans (le_congr (add_succ k' j) (.eqRefl _) (add_le_add_left k' hj)) hkb
    have hm := (poly_monomial_mul_at q' F' R' S' N' k' c' B' (k' + j) pos hkjN (le_add_right k' j)).eqTrans
      (mul_pair_congr q' F' R' S' (.eqRefl c') (entry_congr (.eqRefl B') (monus_add_cancel_right j k')))
    refine (mul_pair_congr q' F' R' S' (.eqRefl c') (tower_summand q' F' R' S' X' B' j)).eqTrans ?_
    refine (coeff_mul_comm q' F' R' S' c' _ pos hF).eqTrans ?_
    refine (coeff_mul_assoc q' F' R' S' (coeffPower q' F' R' S' X' j) (entry B' j) c' hq hF hR).eqTrans ?_
    refine (mul_pair_congr q' F' R' S' (.eqRefl _) (coeff_mul_comm q' F' R' S' (entry B' j) c' pos hF)).eqTrans ?_
    exact (mul_pair_congr q' F' R' S' (.eqRefl _) hm.eqSymm).eqTrans
      (tower_body_at q' F' R' S' X' (jetMul q' F' R' S' N' (polyMonomial q' F' N' k' c') B') k' j).eqSymm
  have hRHS_eq : Γ ⊢[PRAAx]
      coeffAdd q F (towerEval q F R S X k (jetMul q F R S N M B))
        (coeffMul q F R S (coeffPower q F R S X k) (towerTail q F R S X k b (jetMul q F R S N M B))) ≐
      coeffMul q F R S (coeffMul q F R S (coeffPower q F R S X k) c) (towerEval q F R S X b B) := by
    refine (sum_congr q F hlow ((mul_pair_congr q F R S (.eqRefl _) htail).eqTrans
      (coeff_mul_assoc q F R S (coeffPower q F R S X k) c (towerEval q F R S X b B) hq hF hR).eqSymm)).eqTrans ?_
    exact coeff_zero_add_of_red q F _ pos (one_product q F R S _ _ pos)
  exact hsplit.eqTrans hRHS_eq

private theorem poly_eval_trunc_same (q F R S X N A d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hdN : Γ ⊢[PRAAx] le d N) :
    Γ ⊢[PRAAx] towerEval q F R S X d (polyTrunc q F N A d) ≐ towerEval q F R S X d A := by
  unfold towerEval towerTail
  refine fold_congr towerBody towerBody q F d
    (crossData q F R S X (polyTrunc q F N A d) zero) (crossData q F R S X A zero) ?_
  ipra_enter [hj] with [hq, hF, hdN] using [subst_crossData, subst_polyTrunc]
  ipra_scope j sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S, X1 := X, N1 := N, A1 := A, d1 := d]
  have hjN : Δ ⊢[PRAAx] lt j N1 := lt_of_lt_of_le hj hdN
  refine (tower_summand q1 F1 R1 S1 X1 (polyTrunc q1 F1 N1 A1 d1) j).eqTrans ?_
  refine (mul_pair_congr q1 F1 R1 S1 (.eqRefl _) (poly_trunc_low q1 F1 N1 A1 d1 j hjN hj)).eqTrans ?_
  exact ((coeff_scalar_right q1 F1 R1 S1 one _ (entry A1 j) hq hF).eqTrans
    (one_product q1 F1 R1 S1 _ (entry A1 j) hq)).eqTrans
    (tower_summand q1 F1 R1 S1 X1 A1 j).eqSymm

private theorem poly_trunc_succ_split [ModularCoefficients] (q F N A k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] polyTrunc q F N A (succ k) ≐
      jetAdd q F N (polyTrunc q F N A k) (polyMonomial q F N k (entry A k)) := by
  refine poly_eq_of_entries q F N _ _ (poly_trunc_red q F N A (succ k) hq)
    (poly_add_red q F N (polyTrunc q F N A k) (polyMonomial q F N k (entry A k)) hq
      (poly_trunc_red q F N A k hq) (poly_monomial_red q F N k (entry A k) hq)) ?_
  ipra_enter [hi] with [hq, hk] using
    [subst_polyTrunc, subst_jetAdd, subst_polyMonomial, subst_entry, subst_coeffZero]
  ipra_scope i sh Δ shifting [q1 := q, F1 := F, N1 := N, A1 := A, k1 := k]
  ipra_cases (lt_or_le i k1) as [hlo, hhi] with [hq, hk, hi]
  · have hsk := lt_of_lt_of_le hlo (le_succ_self k1)
    have hLHS := poly_trunc_low q1 F1 N1 A1 (succ k1) i hi hsk
    have hRHS := (jet_add_at q1 F1 N1 _ _ i hi).eqTrans
      ((sum_congr q1 F1 (poly_trunc_low q1 F1 N1 A1 k1 i hi hlo)
        (poly_monomial_miss q1 F1 N1 k1 (entry A1 k1) i hq hi (Common.ne_of_lt hlo))).eqTrans
        (coeff_add_zero_of_red q1 F1 _ hq (coeff_scale_one_scale q1 F1 one (entry A1 i) hq)))
    exact hLHS.eqTrans hRHS.eqSymm
  · ipra_cases (lt_or_le i (succ k1)) as [hsk, hge] with [hq, hk, hi, hhi]
    · refine .orE (Order.lt_succ_cases hsk) ?_ ?_
      · exact le_lt_absurd _ hhi.wk Prf.hyp0
      · refine (poly_trunc_low q1 F1 N1 A1 (succ k1) i hi.wk hsk.wk).eqTrans ?_
        refine Prf.eqSymm ((jet_add_at q1 F1 N1 (polyTrunc q1 F1 N1 A1 k1)
            (polyMonomial q1 F1 N1 k1 (entry A1 k1)) i hi.wk).eqTrans ?_)
        refine (sum_congr q1 F1 (poly_trunc_high q1 F1 N1 A1 k1 i hq.wk hi.wk hhi.wk) ?_).eqTrans
          (coeff_zero_add_of_red q1 F1 (coeffScale q1 F1 one (entry A1 i)) hq.wk
            (coeff_scale_one_scale q1 F1 one (entry A1 i) hq.wk))
        exact (entry_congr (.eqRefl (polyMonomial q1 F1 N1 k1 (entry A1 k1))) Prf.hyp0).eqTrans
          ((poly_monomial_hit q1 F1 N1 k1 (entry A1 k1) hk.wk).eqTrans
            (scalar_right_congr q1 F1 one (entry_congr (.eqRefl A1) Prf.hyp0.eqSymm)))
    · have hLHS := poly_trunc_high q1 F1 N1 A1 (succ k1) i hq hi hge
      have hRHS := (jet_add_at q1 F1 N1 _ _ i hi).eqTrans
        ((sum_congr q1 F1
          (poly_trunc_high q1 F1 N1 A1 k1 i hq hi (le_trans (le_succ_self k1) hge))
          (poly_monomial_miss q1 F1 N1 k1 (entry A1 k1) i hq hi
            (Order.ne_symm (Common.ne_of_lt hge)))).eqTrans
          (empty_add_empty q1 F1))
      exact hLHS.eqTrans hRHS.eqSymm

/-- Multiplicativity of bounded polynomial evaluation `towerEval` under `deg A + deg B ≤ N`. -/
theorem poly_eval_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N A B a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hab : Γ ⊢[PRAAx] le (a + b) N)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A a ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B b ≐ B) :
    Γ ⊢[PRAAx] towerEval q F R S X N (jetMul q F R S N A B) ≐
      coeffMul q F R S (towerEval q F R S X N A) (towerEval q F R S X N B) := by
  have pos := le_trans Common.one_le_two hq
  have hB_eq : Γ ⊢[PRAAx] towerEval q F R S X N B ≐ towerEval q F R S X b B :=
    poly_eval_trunc_eq q F R S X N B b hq hF hR (le_trans (le_add_left b a) hab) hB
  have hInd : Γ ⊢[PRAAx]
      le (a + b) N ⟶
      towerEval q F R S X N (jetMul q F R S N (polyTrunc q F N A a) B) ≐
        coeffMul q F R S (towerEval q F R S X N (polyTrunc q F N A a))
          (towerEval q F R S X N B) := by
    ipra_induct a using [subst_polyTrunc, subst_towerEval, subst_jetMul, subst_coeffMul]
    · refine .impI ?_
      let Δ0 := le (zero + b) N :: Γ
      have hAz : Δ0 ⊢[PRAAx] polyTrunc q F N A zero ≐ jetZero q F N :=
        poly_zero_of_trunc_zero q F N (polyTrunc q F N A zero) pos.wk
          (poly_trunc_idemp q F N A zero pos.wk)
      have hM0 : Δ0 ⊢[PRAAx] jetMul q F R S N (polyTrunc q F N A zero) B ≐ jetZero q F N :=
        (jet_mul_congr q F R S N hAz (.eqRefl B)).eqTrans
          ((jet_mul_comm q F R S N (jetZero q F N) B pos.wk hF.wk).eqTrans (jet_mul_zero q F R S N B))
      have hEvan : Δ0 ⊢[PRAAx] towerEval q F R S X N (jetZero q F N) ≐ coeffZero q F := by
        refine tower_eval_vanish q F R S X N (jetZero q F N) pos.wk hF.wk ?_
        ipra_enter [hj] using [subst_jetZero, subst_coeffScale, subst_coeffZero]
        exact (scalar_right_congr _ _ _ (jet_zero_at _ _ _ _ hj)).eqTrans (scalar_zero_vec _ _ _)
      have hLHS := (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) hM0).eqTrans hEvan
      have hEA0 := (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) hAz).eqTrans hEvan
      exact hLHS.eqTrans ((mul_pair_congr q F R S hEA0 (.eqRefl _)).eqTrans (empty_left_product q F R S _)).eqSymm
    · ipra_step [ih] with [pos, hq, hF, hR, hB, hB_eq] using
        [subst_polyTrunc, subst_towerEval, subst_jetMul, subst_coeffMul, pw]
      ipra_scope k sh Δ shifting [q, F, R, S, X, N, A, B, b]
      refine .impI ?_
      let Δ1 := le (succ k + b') N' :: Δ
      have hskb : Δ1 ⊢[PRAAx] le (succ k + b') N' := Prf.hyp0
      have hkb_lt : Δ1 ⊢[PRAAx] lt (k + b') N' := le_congr (succ_add k b') (.eqRefl N') hskb
      have hkb_le : Δ1 ⊢[PRAAx] le (k + b') N' := le_of_lt hkb_lt
      have hkN : Δ1 ⊢[PRAAx] lt k N' := lt_of_le_of_lt (le_add_right k b') hkb_lt
      have hkN_le : Δ1 ⊢[PRAAx] le k N' := le_of_lt hkN
      let Ak := polyTrunc q' F' N' A' k
      let Ask := polyTrunc q' F' N' A' (succ k)
      let M := polyMonomial q' F' N' k (entry A' k)
      have hSplit : Δ1 ⊢[PRAAx] Ask ≐ jetAdd q' F' N' Ak M :=
        poly_trunc_succ_split q' F' N' A' k pos.wk hkN
      have hih := ih.wk.impE hkb_le
      have hM_eval := (poly_eval_monomial_mul q' F' R' S' X' N' k (entry A' k) B' b'
        hq.wk hF.wk hR.wk hkb_le hB.wk).eqTrans
        (mul_pair_congr q' F' R' S' (.eqRefl _) hB_eq.wk.eqSymm)
      have hLHS : Δ1 ⊢[PRAAx] towerEval q' F' R' S' X' N' (jetMul q' F' R' S' N' Ask B') ≐
          coeffMul q' F' R' S'
            (coeffAdd q' F' (towerEval q' F' R' S' X' N' Ak)
              (coeffMul q' F' R' S' (coeffPower q' F' R' S' X' k) (entry A' k)))
            (towerEval q' F' R' S' X' N' B') := by
        refine (tower_eval_congr q' F' R' S' (.eqRefl X') (.eqRefl N')
          ((jet_mul_congr q' F' R' S' N' hSplit (.eqRefl B')).eqTrans
            (jet_add_mul q' F' R' S' N' Ak M B' pos.wk))).eqTrans ?_
        refine (tower_eval_add q' F' R' S' X' N' (jetMul q' F' R' S' N' Ak B') (jetMul q' F' R' S' N' M B') pos.wk).eqTrans ?_
        exact (sum_congr q' F' hih hM_eval).eqTrans (add_mul_vec q' F' R' S' _ _ _ pos.wk).eqSymm
      have hAk_tr : Δ1 ⊢[PRAAx] towerEval q' F' R' S' X' N' Ak ≐ towerEval q' F' R' S' X' k A' :=
        (poly_eval_trunc_eq q' F' R' S' X' N' Ak k hq.wk hF.wk hR.wk hkN_le
          (poly_trunc_idemp q' F' N' A' k pos.wk)).eqTrans
          (poly_eval_trunc_same q' F' R' S' X' N' A' k pos.wk hF.wk hkN_le)
      have hAsk_tr : Δ1 ⊢[PRAAx] towerEval q' F' R' S' X' N' Ask ≐ towerEval q' F' R' S' X' (succ k) A' :=
        (poly_eval_trunc_eq q' F' R' S' X' N' Ask (succ k) hq.wk hF.wk hR.wk hkN
          (poly_trunc_idemp q' F' N' A' (succ k) pos.wk)).eqTrans
          (poly_eval_trunc_same q' F' R' S' X' N' A' (succ k) pos.wk hF.wk hkN)
      have hEA' : Δ1 ⊢[PRAAx] coeffAdd q' F' (towerEval q' F' R' S' X' N' Ak)
            (coeffMul q' F' R' S' (coeffPower q' F' R' S' X' k) (entry A' k)) ≐
          towerEval q' F' R' S' X' N' Ask :=
        (sum_congr q' F' hAk_tr (.eqRefl _)).eqTrans
          ((tower_eval_succ q' F' R' S' X' k A').eqSymm.eqTrans hAsk_tr.eqSymm)
      exact hLHS.eqTrans (mul_pair_congr q' F' R' S' hEA' (.eqRefl _))
  have hres := hInd.impE hab
  exact (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N)
      (jet_mul_congr q F R S N hA (.eqRefl B))).eqSymm.eqTrans
    (hres.eqTrans (mul_pair_congr q F R S
      (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) hA) (.eqRefl _)))

/-- Monic linear polynomial `T - r` in `R[T]/(T^N)`. -/
def polyLinear (q F R S N r : PTm n) : PTm n :=
  jetAdd q F N (polyMonomial q F N one (coeffUnit q F R S)) (polyMonomial q F N zero (coeffNeg q F r))
omit [Coefficients] in
ipra_subst polyLinear [subst_jetAdd, subst_polyMonomial, subst_coeffUnit, subst_coeffNeg]

/-- `polyLinear r` is monic of degree `1` whenever `1 < N`. -/
theorem poly_linear_monic [ModularCoefficients] [UnitalCoefficients]
    (q F R S N r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt one N) :
    Γ ⊢[PRAAx] polyMonic q F R S N (polyLinear q F R S N r) one := by
  have pos := le_trans Common.one_le_two hq
  have hT : Γ ⊢[PRAAx] polyTrunc q F N (polyLinear q F R S N r) two ≐ polyLinear q F R S N r :=
    poly_trunc_add q F N _ _ two pos
      (poly_trunc_monomial q F N one (coeffUnit q F R S) two pos (le_refl two))
      (poly_trunc_monomial q F N zero (coeffNeg q F r) two pos Common.one_le_two)
  have h1 : Γ ⊢[PRAAx] entry (polyLinear q F R S N r) one ≐ coeffUnit q F R S :=
    (jet_add_at q F N _ _ one hN).eqTrans
      ((sum_congr q F
          ((poly_monomial_hit q F N one (coeffUnit q F R S) hN).eqTrans (coeff_unit_one q F R S hq hF hR))
          (poly_monomial_miss q F N zero (coeffNeg q F r) one pos hN
            (Order.ne_symm (Common.ne_of_lt (le_refl one))))).eqTrans
        (coeff_add_zero_of_red q F (coeffUnit q F R S) pos (coeff_unit_one q F R S hq hF hR)))
  exact .andI hN (.andI hT h1)

/-- Constant coefficient `entry (polyLinear r) 0 ≐ -r`. -/
theorem poly_linear_zero_at [ModularCoefficients]
    (q F R S N r : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] lt one N) :
    Γ ⊢[PRAAx] entry (polyLinear q F R S N r) zero ≐ coeffNeg q F r := by
  have h0N : Γ ⊢[PRAAx] lt zero N := lt_of_lt_of_le (le_refl one) (le_of_lt hN)
  exact (jet_add_at q F N _ _ zero h0N).eqTrans
    ((sum_congr q F
        (poly_monomial_miss q F N one (coeffUnit q F R S) zero hq h0N (Common.ne_of_lt (le_refl one)))
        ((poly_monomial_hit q F N zero (coeffNeg q F r) h0N).eqTrans (coeff_neg_red q F r hq))).eqTrans
      (coeff_zero_add_of_red q F (coeffNeg q F r) hq (coeff_neg_red q F r hq)))

/-- Evaluating `polyLinear r` at `X` gives `X - r`. -/
theorem poly_eval_linear_at [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt one N)
    (hX : Γ ⊢[PRAAx] coeffScale q F one X ≐ X) :
    Γ ⊢[PRAAx] towerEval q F R S X N (polyLinear q F R S N r) ≐ coeffSub q F X r := by
  have pos := le_trans Common.one_le_two hq
  have h0N : Γ ⊢[PRAAx] lt zero N := lt_of_lt_of_le (le_refl one) (le_of_lt hN)
  have h1 : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S X one) (coeffUnit q F R S) ≐ X :=
    (mul_pair_congr q F R S (coeff_power_one_of_red q F R S X hq hF hR hX) (.eqRefl _)).eqTrans
      ((coeff_mul_comm q F R S X (coeffUnit q F R S) pos hF).eqTrans
        ((UnitalCoefficients.unit_action q F R S X hq hF hR).eqTrans hX))
  have h2 : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S X zero) (coeffNeg q F r) ≐ coeffNeg q F r :=
    (mul_pair_congr q F R S (coeff_power_zero q F R S X) (.eqRefl _)).eqTrans
      ((UnitalCoefficients.unit_action q F R S (coeffNeg q F r) hq hF hR).eqTrans
        (coeff_neg_red q F r pos))
  exact (tower_eval_add q F R S X N _ _ pos).eqTrans
    (sum_congr q F
      ((poly_eval_monomial q F R S X N one (coeffUnit q F R S) pos hF hN).eqTrans h1)
      ((poly_eval_monomial q F R S X N zero (coeffNeg q F r) pos hF h0N).eqTrans h2))

/-- `r` is an exact root of `polyLinear r`. -/
theorem poly_eval_linear_self [ModularCoefficients] [UnitalCoefficients]
    (q F R S N r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt one N)
    (hr : Γ ⊢[PRAAx] coeffScale q F one r ≐ r) :
    Γ ⊢[PRAAx] towerEval q F R S r N (polyLinear q F R S N r) ≐ coeffZero q F :=
  (poly_eval_linear_at q F R S r N r hq hF hR hN hr).eqTrans
    (coeff_sub_self_of_red q F r (le_trans Common.one_le_two hq) hr)

/-- Polynomial remainder theorem: `towerEval r N P` equals the constant entry of `P mod (T - r)`. -/
theorem poly_eval_eq_rem_linear [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P r s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt one N) (hsN : Γ ⊢[PRAAx] le (one + s) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P (one + s) ≐ P)
    (hr : Γ ⊢[PRAAx] coeffScale q F one r ≐ r) :
    Γ ⊢[PRAAx] towerEval q F R S r N P ≐
      entry (polyDivR q F R S N (polyLinear q F R S N r) one P s) zero := by
  have pos := le_trans Common.one_le_two hq
  let L := polyLinear q F R S N r
  have hL := poly_linear_monic q F R S N r hq hF hR hN
  have sp := poly_div_spec q F R S N L one P s hq hF hR hL hP hsN
  let Q := polyDivQ q F R S N L one P s
  let Rem := polyDivR q F R S N L one P s
  have hadd := (tower_eval_congr q F R S (.eqRefl r) (.eqRefl N) sp.andE₂.andE₂).eqTrans
    (tower_eval_add q F R S r N (jetMul q F R S N Q L) Rem pos)
  have h1N : Γ ⊢[PRAAx] le one N := le_of_lt hN
  have h0N : Γ ⊢[PRAAx] lt zero N := lt_of_lt_of_le (le_refl one) h1N
  have hQL0 : Γ ⊢[PRAAx] towerEval q F R S r N (jetMul q F R S N Q L) ≐ coeffZero q F := by
    let M1 := polyMonomial q F N one (coeffUnit q F R S)
    let M0 := polyMonomial q F N zero (coeffNeg q F r)
    have hcomm : Γ ⊢[PRAAx] jetMul q F R S N Q L ≐ jetMul q F R S N L Q :=
      jet_mul_comm q F R S N Q L pos hF
    have hdist : Γ ⊢[PRAAx] jetMul q F R S N (jetAdd q F N M1 M0) Q ≐
        jetAdd q F N (jetMul q F R S N M1 Q) (jetMul q F R S N M0 Q) :=
      jet_add_mul q F R S N M1 M0 Q pos
    have hev_add := (tower_eval_congr q F R S (.eqRefl r) (.eqRefl N)
      (hcomm.eqTrans hdist)).eqTrans
      (tower_eval_add q F R S r N (jetMul q F R S N M1 Q) (jetMul q F R S N M0 Q) pos)
    have hM1Q := poly_eval_monomial_mul q F R S r N one (coeffUnit q F R S) Q s hq hF hR hsN sp.andE₁
    have hc1 : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S r one) (coeffUnit q F R S) ≐ r :=
      (mul_pair_congr q F R S (coeff_power_one_of_red q F R S r hq hF hR hr) (.eqRefl _)).eqTrans
        (coeff_mul_unit_of_red q F R S r hq hF hR hr)
    have ht1 : Γ ⊢[PRAAx] towerEval q F R S r N (jetMul q F R S N M1 Q) ≐
        coeffMul q F R S r (towerEval q F R S r s Q) :=
      hM1Q.eqTrans (mul_pair_congr q F R S hc1 (.eqRefl _))
    have h0sN : Γ ⊢[PRAAx] le (zero + s) N :=
      le_congr (zero_add s).eqSymm (.eqRefl N)
        (le_trans (le_congr (zero_add s) (.eqRefl (one + s))
          (add_le_add₂ (zero_monus one) (le_refl s))) hsN)
    have hM0Q := poly_eval_monomial_mul q F R S r N zero (coeffNeg q F r) Q s hq hF hR h0sN sp.andE₁
    have hc0 : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S r zero) (coeffNeg q F r) ≐ coeffNeg q F r :=
      (mul_pair_congr q F R S (coeff_power_zero q F R S r) (.eqRefl _)).eqTrans
        (coeff_unit_mul_of_red q F R S (coeffNeg q F r) hq hF hR (coeff_neg_red q F r pos))
    have ht2 : Γ ⊢[PRAAx] towerEval q F R S r N (jetMul q F R S N M0 Q) ≐
        coeffMul q F R S (coeffNeg q F r) (towerEval q F R S r s Q) :=
      hM0Q.eqTrans (mul_pair_congr q F R S hc0 (.eqRefl _))
    have hsum := (hev_add.eqTrans (sum_congr q F ht1 ht2)).eqTrans
      (add_mul_vec q F R S r (coeffNeg q F r) (towerEval q F R S r s Q) pos).eqSymm
    exact hsum.eqTrans
      ((mul_pair_congr q F R S (coeff_add_neg_of_red q F r pos hr) (.eqRefl _)).eqTrans
        (empty_left_product q F R S _))
  have hred0 : Γ ⊢[PRAAx] coeffScale q F one (entry Rem zero) ≐ entry Rem zero :=
    polyRed_at q F N Rem zero (poly_red_of_trunc q F N Rem one pos sp.andE₂.andE₁) h0N
  have hRem1 : Γ ⊢[PRAAx] towerEval q F R S r N Rem ≐ entry Rem zero := by
    have htr := poly_eval_trunc_eq q F R S r N Rem one hq hF hR h1N sp.andE₂.andE₁
    have hs1 : Γ ⊢[PRAAx] one ≐ succ zero := (succ_eq_add_one zero).eqTrans (zero_add one) |>.eqSymm
    have hexp := (tower_eval_congr q F R S (.eqRefl r) hs1 (.eqRefl Rem)).eqTrans
      (tower_eval_succ q F R S r zero Rem)
    have h0 : Γ ⊢[PRAAx] towerEval q F R S r zero Rem ≐ coeffZero q F :=
      tower_eval_zero q F R S r Rem
    have hp0 : Γ ⊢[PRAAx] coeffPower q F R S r zero ≐ coeffUnit q F R S :=
      coeff_power_zero q F R S r
    have hu := UnitalCoefficients.unit_action q F R S (entry Rem zero) hq hF hR
    have hm0 := (mul_pair_congr q F R S hp0 (.eqRefl (entry Rem zero))).eqTrans (hu.eqTrans hred0)
    exact htr.eqTrans (hexp.eqTrans ((sum_congr q F h0 hm0).eqTrans
      (coeff_zero_add_of_red q F (entry Rem zero) pos hred0)))
  exact hadd.eqTrans ((sum_congr q F hQL0 hRem1).eqTrans
    (coeff_zero_add_of_red q F (entry Rem zero) pos hred0))

omit [Coefficients] in
private theorem succ_succ_ge_two (x : PTm n) : Γ ⊢[PRAAx] le two (succ (succ x)) :=
  le_congr (.eqRefl two)
    (((succ_eq_add_one (succ x)).eqTrans (congrAdd (succ_eq_add_one x) (.eqRefl one))).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] (x + one) + one ≐ two + x)).eqSymm
    (le_add_right two x)

/-- A lifted monic linear Hensel factor `(G, H)` yields an exact root `r = -G₀` of `P`. -/
theorem hensel_root_of_linear_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d2 z K G0 H0 U0 V0 A0 B0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hN : Γ ⊢[PRAAx] le (two * (one + d2)) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P (succ (one + d2)) ≐ P)
    (hG0 : Γ ⊢[PRAAx] polyMonic q F R S N G0 one)
    (hH0 : Γ ⊢[PRAAx] polyTrunc q F N H0 (succ d2) ≐ H0)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 d2 ≐ U0)
    (hV0 : Γ ⊢[PRAAx] polyTrunc q F N V0 one ≐ V0)
    (hE0 : Γ ⊢[PRAAx] polySub q F N P (jetMul q F R S N G0 H0) ≐ jetAct q F R S N z A0)
    (hEB0 : Γ ⊢[PRAAx] polySub q F N
      (jetAdd q F N (jetMul q F R S N U0 G0) (jetMul q F R S N V0 H0)) (jetUnit q F R S N) ≐
      jetAct q F R S N z B0) :
    let G := henselFactorG q F R S N P one d2 G0 H0 U0 V0 K
    let r := coeffNeg q F (entry G zero)
    Γ ⊢[PRAAx] coeffScale q F one r ≐ r ⋏
      G ≐ polyLinear q F R S N r ⋏
      towerEval q F R S r N P ≐ coeffZero q F := by
  intro G r
  have pos := le_trans Common.one_le_two hq
  have hl := hensel_factor_lift q F R S N P one d2 z K G0 H0 U0 V0 A0 B0
    hq hF hR hz hzK (le_refl one) hN hP hG0 hH0 hU0 hV0 hE0 hEB0
  let H := henselFactorH q F R S N P one d2 G0 H0 U0 V0 K
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G one := hl.andE₁
  have hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ d2) ≐ H := hl.andE₂.andE₁
  have hPGH : Γ ⊢[PRAAx] P ≐ jetMul q F R S N G H := hl.andE₂.andE₂.andE₂.andE₂.andE₁
  have hr : Γ ⊢[PRAAx] coeffScale q F one r ≐ r := coeff_neg_red q F (entry G zero) pos
  have h1ltN : Γ ⊢[PRAAx] lt one N := hG.andE₁
  have h0ltN : Γ ⊢[PRAAx] lt zero N := lt_of_lt_of_le (le_refl one) (le_of_lt h1ltN)
  have hL : Γ ⊢[PRAAx] polyMonic q F R S N (polyLinear q F R S N r) one :=
    poly_linear_monic q F R S N r hq hF hR h1ltN
  have hGeqL : Γ ⊢[PRAAx] G ≐ polyLinear q F R S N r := by
    refine poly_eq_of_entries q F N G (polyLinear q F R S N r)
      (poly_red_of_trunc q F N G two pos hG.andE₂.andE₁)
      (poly_red_of_trunc q F N (polyLinear q F R S N r) two pos hL.andE₂.andE₁) ?_
    have hr_def : Γ ⊢[PRAAx] r ≐ coeffNeg q F (entry G zero) := .eqRefl r
    ipra_enter [hi] with [pos, hG, hL, h1ltN, h0ltN, hr_def] using
      [subst_polyMonic, subst_polyLinear, subst_polyTrunc, subst_entry, subst_coeffNeg]
    ipra_scope i sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S, N1 := N, G1 := G, r1 := r]
    ipra_cases (zero_or_succ i) as [hz_i, hs_i] with [pos, hG, hL, h1ltN, h0ltN, hr_def, hi]
    · have hGred0 := polyRed_at q1 F1 N1 G1 zero
        (poly_red_of_trunc q1 F1 N1 G1 two pos hG.andE₂.andE₁) h0ltN
      have hnn := coeff_neg_neg_of_red q1 F1 (entry G1 zero) pos hGred0
      have hL0 := (poly_linear_zero_at q1 F1 R1 S1 N1 r1 pos h1ltN).eqTrans
        (coeffNeg_congr q1 F1 hr_def)
      exact (entry_congr (.eqRefl G1) hz_i).eqTrans
        (hnn.eqSymm.eqTrans (hL0.eqSymm.eqTrans (entry_congr (.eqRefl _) hz_i.eqSymm)))
    · ipra_cases (zero_or_succ (pred i)) as [hpz, hps] with [pos, hG, hL, hi, hs_i]
      · have hone_i := hs_i.eqTrans ((congrSucc hpz).eqTrans ((succ_eq_add_one zero).eqTrans (zero_add one)))
        exact (entry_congr (.eqRefl G1) hone_i).eqTrans
          (hG.andE₂.andE₂.eqTrans (hL.andE₂.andE₂.eqSymm.eqTrans
            (entry_congr (.eqRefl _) hone_i.eqSymm)))
      · have hle2 := le_congr (.eqRefl two) (hs_i.eqTrans (congrSucc hps)).eqSymm
          (succ_succ_ge_two (pred (pred i)))
        exact (poly_entry_zero_of_trunc q1 F1 N1 G1 two i pos hG.andE₂.andE₁ hi hle2).eqTrans
          (poly_entry_zero_of_trunc q1 F1 N1 (polyLinear q1 F1 R1 S1 N1 r1) two i
            pos hL.andE₂.andE₁ hi hle2).eqSymm
  have hsN : Γ ⊢[PRAAx] le (one + succ d2) N :=
    hf_bound_d1_succ one d2 N (le_refl one) hN
  have hP_s : Γ ⊢[PRAAx] polyTrunc q F N P (one + succ d2) ≐ P :=
    (poly_trunc_congr q F N (.eqRefl P) (add_succ one d2)).eqTrans hP
  let L := polyLinear q F R S N r
  have sp := poly_div_spec q F R S N L one P (succ d2) hq hF hR hL hP_s hsN
  have hP_LH : Γ ⊢[PRAAx]
      jetAdd q F N (jetMul q F R S N (polyDivQ q F R S N L one P (succ d2)) L)
        (polyDivR q F R S N L one P (succ d2)) ≐
      jetAdd q F N (jetMul q F R S N H L) (jetZero q F N) :=
    sp.andE₂.andE₂.eqSymm.eqTrans
      (hPGH.eqTrans ((jet_mul_comm q F R S N G H pos hF).eqTrans
        ((jet_mul_congr q F R S N (.eqRefl H) hGeqL).eqTrans
          (poly_add_zero q F N _ pos (poly_mul_red q F R S N H L pos)).eqSymm)))
  have huniq := poly_div_unique q F R S N L
    (polyDivQ q F R S N L one P (succ d2)) (polyDivR q F R S N L one P (succ d2))
    H (jetZero q F N) (succ d2) one hq hF hR hL sp.andE₁ hH
    sp.andE₂.andE₁ (poly_trunc_zero q F N one pos)
    (le_congr (add_comm one (succ d2)) (.eqRefl N) hsN) hP_LH
  have hrem := poly_eval_eq_rem_linear q F R S N P r (succ d2) hq hF hR h1ltN hsN hP_s hr
  exact .andI hr (.andI hGeqL (hrem.eqTrans
    ((entry_congr huniq.andE₂ (.eqRefl zero)).eqTrans (jet_zero_at q F N zero h0ltN))))

end HenselFactorApplications

end LeanProofs.IPRA.Algebra.FiniteSeries


