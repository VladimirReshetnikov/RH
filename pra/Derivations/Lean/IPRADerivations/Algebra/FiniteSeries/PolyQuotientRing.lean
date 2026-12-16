import IPRADerivations.Algebra.FiniteSeries.HenselFactorization

/-! # Constructive Polynomial Quotient Rings `R[X] / (G)`

General algebraic infrastructure for constructive truncated polynomial quotient rings `R[X] / (G)`
modulo any monic polynomial `G` of degree `d` inside `R[T] / (T^N)` (over `[Coefficients]`,
`[ModularCoefficients]`, `[UnitalCoefficients]`, with zero `GRH` imports):

- Degree closure for monic multiplication and powers (`poly_monic_unit`, `poly_monic_mul`,
  `poly_monic_power`, `poly_trunc_power_succ`, `poly_trunc_power`).
- Constructive remainder/quotient maps `polyMod` and `polyModQuot` with uniqueness and full
  commutative ring operations (`polyModMul`, `polyModPow`), including sharp associativity
  (`poly_modMul_assoc`) under `le (two * d) N`.
- Evaluation homomorphisms at roots of `G` (`poly_eval_unit`, `poly_eval_mod_of_root`,
  `poly_eval_modMul_of_root`, `poly_eval_modPow_of_root`), canonical projections onto divisor factors
  (`poly_mod_of_mul_factor`, `poly_modMul_of_mul_factor`, `poly_modPow_of_mul_factor`), and
  `jetMap` functoriality (`jet_map_polyMod`, `jet_map_polyModQuot`, `jet_map_polyModMul`,
  `jet_map_polyModPow`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Arithmetic & Normalization Helpers -/

omit [Coefficients] in
private theorem hq_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

omit [Coefficients] in
private theorem hq_le_monus_add (a b c : PTm n) (h : Γ ⊢[PRAAx] le (a + b) c) :
    Γ ⊢[PRAAx] le b (monus c a) := by
  have ha : Γ ⊢[PRAAx] le a c := le_trans (le_add_right a b) h
  have hc := hq_add_monus a c ha
  ipra_le! with [h, hc]

omit [Coefficients] in
private theorem hq_two_mul (a : PTm n) :
    Γ ⊢[PRAAx] two * a ≐ a + a := by
  ipra_ring

omit [Coefficients] in
private theorem hq_mul_succ_right (a b : PTm n) :
    Γ ⊢[PRAAx] a * succ b ≐ a * b + a := by
  ipra_ring

omit [Coefficients] in
private theorem hq_mul_le_succ (a b : PTm n) :
    Γ ⊢[PRAAx] le (a * b) (a * succ b) :=
  le_congr (.eqRefl _) (hq_mul_succ_right a b).eqSymm (le_add_right (a * b) a)

omit [Coefficients] in
private theorem hq_mul_zero (a : PTm n) :
    Γ ⊢[PRAAx] a * zero ≐ zero := by
  ipra_ring

omit [Coefficients] in
private theorem hq_zero_or_one_le (d : PTm n) :
    Γ ⊢[PRAAx] d ≐ zero ⋎ le one d := by
  ipra_cases (zero_or_succ d) as [hz, hs]
  · exact .orI₁ hz
  · exact .orI₂ (le_congr (.eqRefl one) hs.eqSymm (zero_lt_succ (pred d)))

omit [Coefficients] in
private theorem hq_succ_le_of_lt (a b : PTm n) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le (succ a) b := by
  ipra_le! with [h]

omit [Coefficients] in
private theorem hq_one_le_monus_of_lt (a b : PTm n) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le one (monus b a) := by
  have hb := hq_add_monus a b (le_of_lt h)
  ipra_le! with [h, hb]

omit [Coefficients] in
private theorem hq_mul_le_of_le (d k m : PTm n) (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] le (d * k) (d * m) := by
  have hk := hq_add_monus k m hkm
  ipra_le! with [hk]

theorem poly_eq_sub_of_add_eq [ModularCoefficients] (q F N X Y Z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] jetScale q F N one X ≐ X)
    (hY : Γ ⊢[PRAAx] jetScale q F N one Y ≐ Y)
    (h : Γ ⊢[PRAAx] jetAdd q F N X Y ≐ Z) :
    Γ ⊢[PRAAx] X ≐ polySub q F N Z Y :=
  (poly_add_sub_cancel q F N X Y hq hX hY).eqSymm.eqTrans (poly_sub_congr q F N h (.eqRefl Y))

theorem poly_monic_congr_both (q F R S N : PTm n) {G G' d d' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hd : Γ ⊢[PRAAx] d ≐ d')
    (hm : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMonic q F R S N G' d' :=
  .andI (lt_congr hd (.eqRefl N) hm.andE₁)
    (.andI ((poly_trunc_congr q F N hG.eqSymm (congrSucc hd.eqSymm)).eqTrans
        (hm.andE₂.andE₁.eqTrans hG))
      ((entry_congr hG.eqSymm hd.eqSymm).eqTrans hm.andE₂.andE₂))

/-! ## Section 1: `PolyQuotientRing` -/

/-- Any polynomial already reduced modulo `(q, F)` on `[0, N)` equals its `N`-truncation. -/
theorem poly_trunc_N_of_red [ModularCoefficients] (q F N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] polyTrunc q F N A N ≐ A := by
  refine poly_eq_of_entries q F N _ A (poly_trunc_red q F N A N hq) hA ?_
  ipra_enter [hi] with [hq, hA] using [subst_polyTrunc, subst_jetScale]
  ipra_scope i sh Δ shifting [q, F, N, A]
  exact (poly_trunc_low q' F' N' A' N' i hi hi).eqTrans (polyRed_at q' F' N' A' i hA hi)

/-- `jetScale q F N one` acts idempotently on all polynomial tables. -/
theorem poly_scale_one_idemp [ModularCoefficients] (q F N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (jetScale q F N one A) ≐ jetScale q F N one A :=
  poly_scale_red q F N one A hq

/-- Congruence for `jetPower` in both the base polynomial and exponent. -/
theorem poly_power_congr (q F R S N : PTm n) {A A' m m' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] jetPower q F R S N A m ≐ jetPower q F R S N A' m' := by
  ipra_congr (jetPower (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hA, hm]

private theorem poly_unit_entry_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] entry (jetUnit q F R S N) zero ≐ coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  have hm := poly_trunc_monomial q F N zero (coeffUnit q F R S) one pos (zero_lt_succ zero)
  have hmon : Γ ⊢[PRAAx] polyMonic q F R S N (polyMonomial q F N zero (coeffUnit q F R S)) zero :=
    .andI hN (.andI hm
      ((poly_monomial_hit q F N zero (coeffUnit q F R S) hN).eqTrans
        (coeff_unit_one q F R S hq hF hR)))
  have h00 : Γ ⊢[PRAAx] lt (zero + zero) N :=
    lt_congr (by ipra_ring : Γ ⊢[PRAAx] zero ≐ zero + zero) (.eqRefl N) hN
  have hlead := poly_mul_leading_at q F R S N (jetUnit q F R S N)
    (polyMonomial q F N zero (coeffUnit q F R S)) zero zero hq hF hR hmon
    (poly_trunc_unit q F R S N one hq hF hR (le_refl one)) h00
  have hmul : Γ ⊢[PRAAx] jetMul q F R S N (jetUnit q F R S N)
      (polyMonomial q F N zero (coeffUnit q F R S)) ≐
      polyMonomial q F N zero (coeffUnit q F R S) :=
    poly_unit_mul_of_red q F R S N _ hq hF hR (poly_monomial_red q F N zero _ pos)
  exact hlead.eqSymm.eqTrans ((entry_congr hmul (by ipra_ring : Γ ⊢[PRAAx] zero + zero ≐ zero)).eqTrans
    hmon.andE₂.andE₂)

/-- The multiplicative unit `jetUnit` is monic of degree `0` whenever `0 < N`. -/
theorem poly_monic_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] polyMonic q F R S N (jetUnit q F R S N) zero :=
  .andI hN (.andI (poly_trunc_unit q F R S N one hq hF hR (le_refl one))
    (poly_unit_entry_zero q F R S N hq hF hR hN))

/-- Product of two monic polynomials of degrees `d1`, `d2` (`d1 + d2 < N`) is monic of degree `d1 + d2`. -/
theorem poly_monic_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G1 G2 d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG1 : Γ ⊢[PRAAx] polyMonic q F R S N G1 d1)
    (hG2 : Γ ⊢[PRAAx] polyMonic q F R S N G2 d2)
    (hdeg : Γ ⊢[PRAAx] lt (d1 + d2) N) :
    Γ ⊢[PRAAx] polyMonic q F R S N (jetMul q F R S N G1 G2) (d1 + d2) := by
  have pos := le_trans Common.one_le_two hq
  have htr := poly_trunc_mul_succ_both q F R S N G1 G2 d1 d2 pos hG1.andE₂.andE₁ hG2.andE₂.andE₁
  have hlead := poly_mul_leading_at q F R S N G1 G2 d1 d2 hq hF hR hG2 hG1.andE₂.andE₁ hdeg
  exact .andI hdeg (.andI htr (hlead.eqTrans hG1.andE₂.andE₂))

/-- Any power `G^m` of a monic polynomial of degree `d` (`d * m < N`, `0 < N`) is monic of degree `d * m`. -/
theorem poly_monic_power [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt zero N)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hm : Γ ⊢[PRAAx] lt (d * m) N) :
    Γ ⊢[PRAAx] polyMonic q F R S N (jetPower q F R S N G m) (d * m) := by
  have himp : Γ ⊢[PRAAx] lt (d * m) N ⟶
      polyMonic q F R S N (jetPower q F R S N G m) (d * m) := by
    ipra_induct m using [subst_polyMonic, subst_jetPower]
    · ipra_enter [_h0] with [hq, hF, hR, hN] using [subst_polyMonic, subst_jetPower]
      exact poly_monic_congr_both q F R S N (jet_power_zero q F R S N G).eqSymm
        (hq_mul_zero d).eqSymm (poly_monic_unit q F R S N hq hF hR hN)
    · ipra_step [ih] with [hq, hF, hR, hN, hG] using [subst_polyMonic, subst_jetPower]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d]
      ipra_enter [hm'] with [ih, hq, hF, hR, hN, hG] using [subst_polyMonic, subst_jetPower]
      have hprev_lt : _ ⊢[PRAAx] lt (d' * m') N' := lt_of_le_of_lt (hq_mul_le_succ d' m') hm'
      have hprev := ih.impE hprev_lt
      have hsum_lt : _ ⊢[PRAAx] lt (d' * m' + d') N' :=
        lt_congr (hq_mul_succ_right d' m') (.eqRefl N') hm'
      have hmul := poly_monic_mul q' F' R' S' N' _ G' (d' * m') d' hq hF hR hprev hG hsum_lt
      exact poly_monic_congr_both q' F' R' S' N' (jet_power_succ q' F' R' S' N' G' m').eqSymm
        (hq_mul_succ_right d' m').eqSymm hmul
  exact himp.impE hm

/-- `polyTrunc` closure for `jetPower A m` when `polyTrunc q F N A (succ d) ≐ A`. -/
theorem poly_trunc_power_succ [ModularCoefficients] [UnitalCoefficients]
    (q F R S N A d m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ d) ≐ A) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N A m) (succ (d * m)) ≐
      jetPower q F R S N A m := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyTrunc, subst_jetPower]
  · refine (poly_trunc_congr q F N (jet_power_zero q F R S N A) (congrSucc (hq_mul_zero d))).eqTrans ?_
    exact (poly_trunc_unit q F R S N one hq hF hR (le_refl one)).eqTrans
      (jet_power_zero q F R S N A).eqSymm
  · ipra_step [ih] with [pos, hA] using [subst_polyTrunc, subst_jetPower]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, A, d]
    have hmul := poly_trunc_mul_succ_both q' F' R' S' N' _ A' (d' * m') d' pos ih hA
    refine (poly_trunc_congr q' F' N' (jet_power_succ q' F' R' S' N' A' m')
      (congrSucc (hq_mul_succ_right d' m'))).eqTrans ?_
    exact hmul.eqTrans (jet_power_succ q' F' R' S' N' A' m').eqSymm

/-- `polyTrunc` closure for `jetPower A m` when `polyTrunc q F N A d ≐ A` and `1 ≤ m`. -/
theorem poly_trunc_power [ModularCoefficients] [UnitalCoefficients]
    (q F R S N A d m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N A m) (d * m) ≐
      jetPower q F R S N A m := by
  have pos := le_trans Common.one_le_two hq
  have hsuc : Γ ⊢[PRAAx] succ (pred m) ≐ m := (Common.pos_of_one_le hm).eqSymm
  have hstep (k : PTm n) : Γ ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N A (succ k))
      (d * succ k) ≐ jetPower q F R S N A (succ k) := by
    ipra_induct k using [subst_polyTrunc, subst_jetPower]
    · have h1 : Γ ⊢[PRAAx] jetPower q F R S N A (succ zero) ≐ A :=
        (jet_power_succ q F R S N A zero).eqTrans
          ((jet_mul_congr q F R S N (jet_power_zero q F R S N A) (.eqRefl A)).eqTrans
            (poly_unit_mul_of_red q F R S N A hq hF hR (poly_red_of_trunc q F N A d pos hA)))
      have hd1 : Γ ⊢[PRAAx] d * succ zero ≐ d := by ipra_ring
      exact (poly_trunc_congr q F N h1 hd1).eqTrans (hA.eqTrans h1.eqSymm)
    · ipra_step [ih] with [pos, hA] using [subst_polyTrunc, subst_jetPower]
      ipra_scope k' sh Δ shifting [q, F, R, S, N, A, d]
      have hmul := poly_trunc_mul q' F' R' S' N' _ A' (d' * succ k') d' pos ih hA
      have hd2 : Δ ⊢[PRAAx] d' * succ (succ k') ≐ d' * succ k' + d' := hq_mul_succ_right d' (succ k')
      exact (poly_trunc_congr q' F' N' (jet_power_succ q' F' R' S' N' A' (succ k')) hd2).eqTrans
        (hmul.eqTrans (jet_power_succ q' F' R' S' N' A' (succ k')).eqSymm)
  exact (poly_trunc_congr q F N (poly_power_congr q F R S N (.eqRefl A) hsuc.eqSymm)
    (congrMul (.eqRefl d) hsuc.eqSymm)).eqTrans
    ((hstep (pred m)).eqTrans (poly_power_congr q F R S N (.eqRefl A) hsuc))

/-- Constructive remainder of `A` modulo monic `G` of degree `d` over `[0, N)`. -/
def polyMod (q F R S N G d A : PTm n) : PTm n :=
  polyDivR q F R S N G d A (monus N d)
omit [Coefficients] in
ipra_subst polyMod [subst_polyDivR, PTm.subst_monus]

/-- Constructive Euclidean quotient of `A` divided by monic `G` of degree `d` over `[0, N)`. -/
def polyModQuot (q F R S N G d A : PTm n) : PTm n :=
  polyDivQ q F R S N G d A (monus N d)
omit [Coefficients] in
ipra_subst polyModQuot [subst_polyDivQ, PTm.subst_monus]

theorem poly_mod_congr (q F R S N G d : PTm n) {A A' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] polyMod q F R S N G d A ≐ polyMod q F R S N G d A' :=
  (poly_div_congr q F R S N d (monus N d) (.eqRefl G) hA).andE₂

theorem poly_modQuot_congr (q F R S N G d : PTm n) {A A' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] polyModQuot q F R S N G d A ≐ polyModQuot q F R S N G d A' :=
  (poly_div_congr q F R S N d (monus N d) (.eqRefl G) hA).andE₁

private theorem poly_divPair_jetScale [ModularCoefficients]
    (q F R S N G d A s j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyDivPair q F R S N G d (jetScale q F N one A) s j ≐
      polyDivPair q F R S N G d A s j := by
  ipra_induct j using [subst_polyDivPair, subst_jetScale]
  · refine (polyDivPair_zero q F R S N G d (jetScale q F N one A) s).eqTrans ?_
    refine (congrPairT (.eqRefl _) (poly_scale_one_idemp q F N A hq)).eqTrans ?_
    exact (polyDivPair_zero q F R S N G d A s).eqSymm
  · ipra_step [ih] with [hq] using [subst_polyDivPair, subst_jetScale]
    ipra_scope j' sh Δ shifting [q, F, R, S, N, G, d, A, s]
    refine (polyDivPair_succ q' F' R' S' N' G' d' (jetScale q' F' N' one A') s' j').eqTrans ?_
    refine .eqTrans ?_ (polyDivPair_succ q' F' R' S' N' G' d' A' s' j').eqSymm
    have hq_step : Δ ⊢[PRAAx] polyDivStepQ q' F' N' d' s' j'
          (fstT (polyDivPair q' F' R' S' N' G' d' (jetScale q' F' N' one A') s' j'))
          (sndT (polyDivPair q' F' R' S' N' G' d' (jetScale q' F' N' one A') s' j')) ≐
        polyDivStepQ q' F' N' d' s' j'
          (fstT (polyDivPair q' F' R' S' N' G' d' A' s' j'))
          (sndT (polyDivPair q' F' R' S' N' G' d' A' s' j')) := by
      ipra_rw [congrFst ih, congrSnd ih] using [subst_polyDivStepQ]
    have hr_step : Δ ⊢[PRAAx] polyDivStepR q' F' R' S' N' G' d' s' j'
          (sndT (polyDivPair q' F' R' S' N' G' d' (jetScale q' F' N' one A') s' j')) ≐
        polyDivStepR q' F' R' S' N' G' d' s' j'
          (sndT (polyDivPair q' F' R' S' N' G' d' A' s' j')) := by
      ipra_rw [congrSnd ih] using [subst_polyDivStepR]
    exact congrPairT hq_step hr_step

theorem poly_mod_jetScale [ModularCoefficients]
    (q F R S N G d A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetScale q F N one A) ≐ polyMod q F R S N G d A :=
  congrSnd (poly_divPair_jetScale q F R S N G d A (monus N d) (monus N d) hq)

theorem poly_modQuot_jetScale [ModularCoefficients]
    (q F R S N G d A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyModQuot q F R S N G d (jetScale q F N one A) ≐ polyModQuot q F R S N G d A :=
  congrFst (poly_divPair_jetScale q F R S N G d A (monus N d) (monus N d) hq)

/-- Fundamental specification of `polyMod` / `polyModQuot` for reduced inputs `jetScale one A ≐ A`. -/
theorem poly_mod_spec [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModQuot q F R S N G d A) (monus N d) ≐
        polyModQuot q F R S N G d A ⋏
      polyTrunc q F N (polyMod q F R S N G d A) d ≐ polyMod q F R S N G d A ⋏
      A ≐ jetAdd q F N (jetMul q F R S N (polyModQuot q F R S N G d A) G)
        (polyMod q F R S N G d A) := by
  have pos := le_trans Common.one_le_two hq
  have hsum := hq_add_monus d N (le_of_lt hG.andE₁)
  have hAN : Γ ⊢[PRAAx] polyTrunc q F N A (d + monus N d) ≐ A :=
    (poly_trunc_congr q F N (.eqRefl A) hsum).eqTrans (poly_trunc_N_of_red q F N A pos hA)
  exact poly_div_spec q F R S N G d A (monus N d) hq hF hR hG hAN (le_congr hsum.eqSymm (.eqRefl N) (le_refl N))

/-- Unconditional specification of `polyMod` / `polyModQuot` on any input table `A`. -/
theorem poly_mod_spec_raw [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModQuot q F R S N G d A) (monus N d) ≐
        polyModQuot q F R S N G d A ⋏
      polyTrunc q F N (polyMod q F R S N G d A) d ≐ polyMod q F R S N G d A ⋏
      jetScale q F N one A ≐ jetAdd q F N (jetMul q F R S N (polyModQuot q F R S N G d A) G)
        (polyMod q F R S N G d A) := by
  have pos := le_trans Common.one_le_two hq
  have sp := poly_mod_spec q F R S N G d (jetScale q F N one A) hq hF hR hG
    (poly_scale_one_idemp q F N A pos)
  have hq_eq := poly_modQuot_jetScale q F R S N G d A pos
  have hr_eq := poly_mod_jetScale q F R S N G d A pos
  refine .andI ((poly_trunc_congr q F N hq_eq.eqSymm (.eqRefl _)).eqTrans (sp.andE₁.eqTrans hq_eq)) ?_
  refine .andI ((poly_trunc_congr q F N hr_eq.eqSymm (.eqRefl _)).eqTrans (sp.andE₂.andE₁.eqTrans hr_eq)) ?_
  exact sp.andE₂.andE₂.eqTrans (jet_add_congr q F N (jet_mul_congr q F R S N hq_eq (.eqRefl G)) hr_eq)

theorem poly_mod_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyMod q F R S N G d A) d ≐ polyMod q F R S N G d A :=
  (poly_mod_spec_raw q F R S N G d A hq hF hR hG).andE₂.andE₁

theorem poly_mod_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetScale q F N one (polyMod q F R S N G d A) ≐ polyMod q F R S N G d A :=
  poly_red_of_trunc q F N _ d (le_trans Common.one_le_two hq)
    (poly_mod_trunc q F R S N G d A hq hF hR hG)

theorem poly_modQuot_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModQuot q F R S N G d A) (monus N d) ≐
      polyModQuot q F R S N G d A :=
  (poly_mod_spec_raw q F R S N G d A hq hF hR hG).andE₁

/-- Uniqueness of `(polyModQuot, polyMod)` decomposition. -/
theorem poly_mod_unique [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G Q1 R1 d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hQ1 : Γ ⊢[PRAAx] polyTrunc q F N Q1 (monus N d) ≐ Q1)
    (hR1 : Γ ⊢[PRAAx] polyTrunc q F N R1 d ≐ R1)
    (hEq : Γ ⊢[PRAAx] jetScale q F N one A ≐ jetAdd q F N (jetMul q F R S N Q1 G) R1) :
    Γ ⊢[PRAAx] polyModQuot q F R S N G d A ≐ Q1 ⋏ polyMod q F R S N G d A ≐ R1 := by
  have sp := poly_mod_spec_raw q F R S N G d A hq hF hR hG
  have hsum := hq_add_monus d N (le_of_lt hG.andE₁)
  have hkN : Γ ⊢[PRAAx] le (monus N d + d) N := by
    have hc : Γ ⊢[PRAAx] monus N d + d ≐ d + monus N d := add_comm _ _
    exact le_congr hc.eqSymm (.eqRefl N) (le_congr hsum.eqSymm (.eqRefl N) (le_refl N))
  exact poly_div_unique q F R S N G (polyModQuot q F R S N G d A) (polyMod q F R S N G d A)
    Q1 R1 (monus N d) d hq hF hR hG sp.andE₁ hQ1 sp.andE₂.andE₁ hR1 hkN
    (sp.andE₂.andE₂.eqSymm.eqTrans hEq)

/-- Quotient and remainder at any smaller step bound `s ≤ monus N d` agree with `polyModQuot`/`polyMod`. -/
theorem poly_mod_of_trunc_step [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d + s) ≐ A)
    (hsd : Γ ⊢[PRAAx] le (d + s) N) :
    Γ ⊢[PRAAx] polyModQuot q F R S N G d A ≐ polyDivQ q F R S N G d A s ⋏
      polyMod q F R S N G d A ≐ polyDivR q F R S N G d A s := by
  have pos := le_trans Common.one_le_two hq
  have sp := poly_div_spec q F R S N G d A s hq hF hR hG hA hsd
  have hsm := hq_le_monus_add d s N hsd
  have hQt := poly_trunc_mono q F N (polyDivQ q F R S N G d A s) s (monus N d) pos sp.andE₁ hsm
  have hAred := poly_red_of_trunc q F N A (d + s) pos hA
  exact poly_mod_unique q F R S N G (polyDivQ q F R S N G d A s) (polyDivR q F R S N G d A s)
    d A hq hF hR hG hQt sp.andE₂.andE₁ (hAred.eqTrans sp.andE₂.andE₂)

/-- Sharp truncation bound on `polyModQuot` when `A` has `polyTrunc A (d + s) ≐ A`. -/
theorem poly_modQuot_trunc_of_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d + s) ≐ A)
    (hsd : Γ ⊢[PRAAx] le (d + s) N) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModQuot q F R S N G d A) s ≐
      polyModQuot q F R S N G d A := by
  have sp := poly_div_spec q F R S N G d A s hq hF hR hG hA hsd
  have hq_eq := (poly_mod_of_trunc_step q F R S N G d A s hq hF hR hG hA hsd).andE₁
  exact (poly_trunc_congr q F N hq_eq (.eqRefl s)).eqTrans (sp.andE₁.eqTrans hq_eq.eqSymm)

/-- If `A` already has truncation `< d`, then `polyMod q F R S N G d A ≐ A`. -/
theorem poly_mod_eq_self_of_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A) :
    Γ ⊢[PRAAx] polyMod q F R S N G d A ≐ A := by
  have pos := le_trans Common.one_le_two hq
  have hred := poly_red_of_trunc q F N A d pos hA
  have hEq : Γ ⊢[PRAAx] jetScale q F N one A ≐
      jetAdd q F N (jetMul q F R S N (jetZero q F N) G) A :=
    hred.eqTrans ((poly_zero_add q F N A pos hred).eqSymm.eqTrans
      (jet_add_congr q F N ((jet_mul_comm q F R S N (jetZero q F N) G pos hF).eqTrans
        (jet_mul_zero q F R S N G)).eqSymm (.eqRefl A)))
  exact (poly_mod_unique q F R S N G (jetZero q F N) A d A hq hF hR hG
    (poly_trunc_zero q F N (monus N d) pos) hA hEq).andE₂

theorem poly_mod_idemp [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (polyMod q F R S N G d A) ≐ polyMod q F R S N G d A :=
  poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
    (poly_mod_trunc q F R S N G d A hq hF hR hG)

theorem poly_mod_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetZero q F N) ≐ jetZero q F N :=
  poly_mod_eq_self_of_trunc q F R S N G d (jetZero q F N) hq hF hR hG
    (poly_trunc_zero q F N d (le_trans Common.one_le_two hq))

theorem poly_mod_mul_left_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d Q : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hQ : Γ ⊢[PRAAx] polyTrunc q F N Q (monus N d) ≐ Q) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetMul q F R S N Q G) ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have hmul_red := poly_mul_red q F R S N Q G pos
  have hEq : Γ ⊢[PRAAx] jetScale q F N one (jetMul q F R S N Q G) ≐
      jetAdd q F N (jetMul q F R S N Q G) (jetZero q F N) :=
    hmul_red.eqTrans (poly_add_zero q F N _ pos hmul_red).eqSymm
  exact (poly_mod_unique q F R S N G Q (jetZero q F N) d _ hq hF hR hG hQ
    (poly_trunc_zero q F N d pos) hEq).andE₂

theorem poly_mod_mul_right_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d Q : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hQ : Γ ⊢[PRAAx] polyTrunc q F N Q (monus N d) ≐ Q) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetMul q F R S N G Q) ≐ jetZero q F N :=
  (poly_mod_congr q F R S N G d (jet_mul_comm q F R S N G Q (le_trans Common.one_le_two hq) hF)).eqTrans
    (poly_mod_mul_left_zero q F R S N G d Q hq hF hR hG hQ)

theorem poly_mod_self [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d G ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have h1m := hq_one_le_monus_of_lt d N hG.andE₁
  have hu := poly_trunc_unit q F R S N (monus N d) hq hF hR h1m
  have hG_red := poly_red_of_trunc q F N G (succ d) pos hG.andE₂.andE₁
  exact (poly_mod_congr q F R S N G d
    (poly_unit_mul_of_red q F R S N G hq hF hR hG_red).eqSymm).eqTrans
    (poly_mod_mul_left_zero q F R S N G d (jetUnit q F R S N) hq hF hR hG hu)

theorem poly_mod_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetUnit q F R S N) ≐ jetUnit q F R S N :=
  poly_mod_eq_self_of_trunc q F R S N G d (jetUnit q F R S N) hq hF hR hG
    (poly_trunc_unit q F R S N d hq hF hR hd)

theorem poly_mod_add [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetAdd q F N A B) ≐
      jetAdd q F N (polyMod q F R S N G d A) (polyMod q F R S N G d B) := by
  have pos := le_trans Common.one_le_two hq
  have spA := poly_mod_spec_raw q F R S N G d A hq hF hR hG
  have spB := poly_mod_spec_raw q F R S N G d B hq hF hR hG
  let QA := polyModQuot q F R S N G d A
  let QB := polyModQuot q F R S N G d B
  let RA := polyMod q F R S N G d A
  let RB := polyMod q F R S N G d B
  have hQ : Γ ⊢[PRAAx] polyTrunc q F N (jetAdd q F N QA QB) (monus N d) ≐ jetAdd q F N QA QB :=
    poly_trunc_add q F N QA QB (monus N d) pos spA.andE₁ spB.andE₁
  have hR' : Γ ⊢[PRAAx] polyTrunc q F N (jetAdd q F N RA RB) d ≐ jetAdd q F N RA RB :=
    poly_trunc_add q F N RA RB d pos spA.andE₂.andE₁ spB.andE₂.andE₁
  have hscale : Γ ⊢[PRAAx] jetScale q F N one (jetAdd q F N A B) ≐
      jetAdd q F N (jetScale q F N one A) (jetScale q F N one B) := by
    refine poly_eq_of_entries q F N _ _ (poly_scale_red q F N one _ pos)
      (poly_add_red q F N _ _ pos (poly_scale_one_idemp q F N A pos) (poly_scale_one_idemp q F N B pos)) ?_
    ipra_enter [hi] with [pos] using [subst_jetScale, subst_jetAdd]
    ipra_scope i sh Δ shifting [q, F, N, A, B]
    refine (jet_scale_at q' F' N' one _ i hi).eqTrans ?_
    refine .eqTrans ?_ (jet_add_at q' F' N' _ _ i hi).eqSymm
    refine (scalar_right_congr q' F' one (jet_add_at q' F' N' A' B' i hi)).eqTrans ?_
    refine (scalar_sum_vec q' F' one _ _ pos).eqTrans ?_
    exact sum_congr q' F' (jet_scale_at q' F' N' one A' i hi).eqSymm
      (jet_scale_at q' F' N' one B' i hi).eqSymm
  have hmul_sum : Γ ⊢[PRAAx] jetAdd q F N (jetAdd q F N (jetMul q F R S N QA G) RA)
      (jetAdd q F N (jetMul q F R S N QB G) RB) ≐
      jetAdd q F N (jetMul q F R S N (jetAdd q F N QA QB) G) (jetAdd q F N RA RB) := by
    let X := jetMul q F R S N QA G
    let Y := jetMul q F R S N QB G
    have h4 := (jet_add_assoc q F N X RA (jetAdd q F N Y RB) pos).eqTrans
      ((jet_add_congr q F N (.eqRefl X)
        ((jet_add_assoc q F N RA Y RB pos).eqSymm.eqTrans
          ((jet_add_congr q F N (jet_add_comm q F N RA Y) (.eqRefl RB)).eqTrans
            (jet_add_assoc q F N Y RA RB pos)))).eqTrans
        (jet_add_assoc q F N X Y (jetAdd q F N RA RB) pos).eqSymm)
    exact h4.eqTrans (jet_add_congr q F N (jet_add_mul q F R S N QA QB G pos).eqSymm (.eqRefl _))
  have hEq := hscale.eqTrans ((jet_add_congr q F N spA.andE₂.andE₂ spB.andE₂.andE₂).eqTrans hmul_sum)
  exact (poly_mod_unique q F R S N G (jetAdd q F N QA QB) (jetAdd q F N RA RB) d
    (jetAdd q F N A B) hq hF hR hG hQ hR' hEq).andE₂

theorem poly_mod_add_mod [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetAdd q F N (polyMod q F R S N G d A) (polyMod q F R S N G d B)) ≐
      polyMod q F R S N G d (jetAdd q F N A B) :=
  (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
    (poly_trunc_add q F N _ _ d (le_trans Common.one_le_two hq)
      (poly_mod_trunc q F R S N G d A hq hF hR hG)
      (poly_mod_trunc q F R S N G d B hq hF hR hG))).eqTrans
    (poly_mod_add q F R S N G d A B hq hF hR hG).eqSymm

private theorem poly_act_jetScale_one [ModularCoefficients] [UnitalCoefficients]
    (q F R S N z A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S N z (jetScale q F N one A) ≐ jetAct q F R S N z A := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_act_congr q F R S N (.eqRefl z) (poly_act_unit_coeff q F R S N A hq hF hR).eqSymm).eqTrans ?_
  refine (jet_act_pair q F R S N z (coeffUnit q F R S) A hq hF hR).eqTrans ?_
  refine (jet_act_congr q F R S N (coeff_mul_comm q F R S z (coeffUnit q F R S) pos hF) (.eqRefl A)).eqTrans ?_
  refine (jet_act_pair q F R S N (coeffUnit q F R S) z A hq hF hR).eqSymm.eqTrans ?_
  exact (poly_act_unit_coeff q F R S N (jetAct q F R S N z A) hq hF hR).eqTrans
    (poly_act_red q F R S N z A pos)

theorem poly_mod_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d z A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetAct q F R S N z A) ≐
      jetAct q F R S N z (polyMod q F R S N G d A) := by
  have pos := le_trans Common.one_le_two hq
  have sp := poly_mod_spec_raw q F R S N G d A hq hF hR hG
  let Q := polyModQuot q F R S N G d A
  let Rm := polyMod q F R S N G d A
  have hQ : Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N z Q) (monus N d) ≐
      jetAct q F R S N z Q :=
    poly_trunc_act q F R S N z Q (monus N d) pos sp.andE₁
  have hRm : Γ ⊢[PRAAx] polyTrunc q F N (jetAct q F R S N z Rm) d ≐ jetAct q F R S N z Rm :=
    poly_trunc_act q F R S N z Rm d pos sp.andE₂.andE₁
  have hEq : Γ ⊢[PRAAx] jetScale q F N one (jetAct q F R S N z A) ≐
      jetAdd q F N (jetMul q F R S N (jetAct q F R S N z Q) G) (jetAct q F R S N z Rm) := by
    refine (poly_act_red q F R S N z A pos).eqTrans ?_
    refine (poly_act_jetScale_one q F R S N z A hq hF hR).eqSymm.eqTrans ?_
    refine (jet_act_congr q F R S N (.eqRefl z) sp.andE₂.andE₂).eqTrans ?_
    refine (poly_act_add_poly q F R S N z (jetMul q F R S N Q G) Rm pos).eqTrans ?_
    exact jet_add_congr q F N (jet_act_mul q F R S N z Q G hq hF hR).eqSymm (.eqRefl _)
  exact (poly_mod_unique q F R S N G (jetAct q F R S N z Q) (jetAct q F R S N z Rm) d
    (jetAct q F R S N z A) hq hF hR hG hQ hRm hEq).andE₂

theorem poly_mod_scale [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d a A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetScale q F N a A) ≐
      jetScale q F N a (polyMod q F R S N G d A) := by
  let z := coeffScale q F a (coeffUnit q F R S)
  refine (poly_mod_congr q F R S N G d
    (poly_act_scale_unit q F R S N a A hq hF hR).eqSymm).eqTrans ?_
  exact (poly_mod_act q F R S N G d z A hq hF hR hG).eqTrans
    (poly_act_scale_unit q F R S N a (polyMod q F R S N G d A) hq hF hR)

theorem poly_mod_neg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (polyNeg q F N A) ≐
      polyNeg q F N (polyMod q F R S N G d A) := by
  have pos := le_trans Common.one_le_two hq
  have hsum : Γ ⊢[PRAAx] jetAdd q F N (polyMod q F R S N G d A)
      (polyMod q F R S N G d (polyNeg q F N A)) ≐ jetZero q F N :=
    (poly_mod_add q F R S N G d A (polyNeg q F N A) hq hF hR hG).eqSymm.eqTrans
      ((poly_mod_congr q F R S N G d (poly_add_neg q F N A pos hA)).eqTrans
        (poly_mod_zero q F R S N G d hq hF hR hG))
  have hsub := poly_eq_sub_of_add_eq q F N (polyMod q F R S N G d (polyNeg q F N A))
    (polyMod q F R S N G d A) (jetZero q F N) pos
    (poly_mod_red q F R S N G d (polyNeg q F N A) hq hF hR hG)
    (poly_mod_red q F R S N G d A hq hF hR hG)
    ((jet_add_comm q F N _ _).eqTrans hsum)
  exact hsub.eqTrans (poly_zero_sub q F N _ pos)

theorem poly_mod_sub [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (polySub q F N A B) ≐
      polySub q F N (polyMod q F R S N G d A) (polyMod q F R S N G d B) :=
  (poly_mod_add q F R S N G d A (polyNeg q F N B) hq hF hR hG).eqTrans
    (jet_add_congr q F N (.eqRefl _) (poly_mod_neg q F R S N G d B hq hF hR hG hB))

theorem poly_mod_sub_mod [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (polySub q F N (polyMod q F R S N G d A) (polyMod q F R S N G d B)) ≐
      polySub q F N (polyMod q F R S N G d A) (polyMod q F R S N G d B) :=
  poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
    (poly_trunc_sub q F N _ _ d (le_trans Common.one_le_two hq)
      (poly_mod_trunc q F R S N G d A hq hF hR hG)
      (poly_mod_trunc q F R S N G d B hq hF hR hG))

/-- Congruence of remainders modulo `G` when the difference is divisible by `G`. -/
theorem poly_mod_eq_of_sub_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B Q : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (_hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hQ : Γ ⊢[PRAAx] polyTrunc q F N Q (monus N d) ≐ Q)
    (hsub : Γ ⊢[PRAAx] polySub q F N A B ≐ jetMul q F R S N Q G) :
    Γ ⊢[PRAAx] polyMod q F R S N G d A ≐ polyMod q F R S N G d B := by
  have pos := le_trans Common.one_le_two hq
  have hmod0 : Γ ⊢[PRAAx] polyMod q F R S N G d (polySub q F N A B) ≐ jetZero q F N :=
    (poly_mod_congr q F R S N G d hsub).eqTrans
      (poly_mod_mul_left_zero q F R S N G d Q hq hF hR hG hQ)
  have hsub_zero := (poly_mod_sub q F R S N G d A B hq hF hR hG hB).eqSymm.eqTrans hmod0
  exact poly_eq_of_sub_zero q F N _ _ pos
    (poly_mod_red q F R S N G d A hq hF hR hG)
    (poly_mod_red q F R S N G d B hq hF hR hG) hsub_zero

theorem poly_mod_zero_iff_div [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hz : Γ ⊢[PRAAx] polyMod q F R S N G d A ≐ jetZero q F N) :
    Γ ⊢[PRAAx] A ≐ jetMul q F R S N (polyModQuot q F R S N G d A) G := by
  have pos := le_trans Common.one_le_two hq
  have sp := poly_mod_spec q F R S N G d A hq hF hR hG hA
  exact sp.andE₂.andE₂.eqTrans
    ((jet_add_congr q F N (.eqRefl _) hz).eqTrans
      (poly_add_zero q F N _ pos (poly_mul_red q F R S N _ G pos)))

/-- Constructive quotient multiplication in `R[X]/(G)` over `[0, N)`. -/
def polyModMul (q F R S N G d A B : PTm n) : PTm n :=
  polyMod q F R S N G d
    (jetMul q F R S N (polyMod q F R S N G d A) (polyMod q F R S N G d B))
omit [Coefficients] in
ipra_subst polyModMul [subst_polyMod, subst_jetMul]

theorem poly_modMul_congr (q F R S N G d : PTm n) {A B A' B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A B ≐ polyModMul q F R S N G d A' B' :=
  poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N (poly_mod_congr q F R S N G d hA) (poly_mod_congr q F R S N G d hB))

theorem poly_modMul_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModMul q F R S N G d A B) d ≐
      polyModMul q F R S N G d A B :=
  poly_mod_trunc q F R S N G d _ hq hF hR hG

theorem poly_modMul_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetScale q F N one (polyModMul q F R S N G d A B) ≐
      polyModMul q F R S N G d A B :=
  poly_mod_red q F R S N G d _ hq hF hR hG

theorem poly_modMul_mod_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (polyMod q F R S N G d A) B ≐
      polyModMul q F R S N G d A B :=
  poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N (poly_mod_idemp q F R S N G d A hq hF hR hG) (.eqRefl _))

theorem poly_modMul_mod_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (polyMod q F R S N G d B) ≐
      polyModMul q F R S N G d A B :=
  poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N (.eqRefl _) (poly_mod_idemp q F R S N G d B hq hF hR hG))

theorem poly_modMul_mod_self [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (polyModMul q F R S N G d A B) ≐
      polyModMul q F R S N G d A B :=
  poly_mod_idemp q F R S N G d _ hq hF hR hG

theorem poly_modMul_eq_mod_of_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B d ≐ B) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A B ≐
      polyMod q F R S N G d (jetMul q F R S N A B) :=
  poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N
      (poly_mod_eq_self_of_trunc q F R S N G d A hq hF hR hG hA)
      (poly_mod_eq_self_of_trunc q F R S N G d B hq hF hR hG hB))

/-- Reducing left factor modulo `G` inside `jetMul` when no degree overflow past `N` occurs. -/
theorem poly_mod_mul_left_of_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B sA kB : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d + sA) ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B kB ≐ B)
    (hdeg : Γ ⊢[PRAAx] le ((d + sA) + kB) N) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetMul q F R S N A B) ≐
      polyMod q F R S N G d (jetMul q F R S N (polyMod q F R S N G d A) B) := by
  have pos := le_trans Common.one_le_two hq
  have hdsA : Γ ⊢[PRAAx] le (d + sA) N := le_trans (le_add_right (d + sA) kB) hdeg
  have hQA_tr := poly_modQuot_trunc_of_trunc q F R S N G d A sA hq hF hR hG hA hdsA
  have hQAB_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N (polyModQuot q F R S N G d A) B)
      (monus N d) ≐ jetMul q F R S N (polyModQuot q F R S N G d A) B := by
    refine poly_trunc_mono q F N _ (sA + kB) (monus N d) pos
      (poly_trunc_mul q F R S N _ B sA kB pos hQA_tr hB) ?_
    exact hq_le_monus_add d (sA + kB) N (le_congr (by ipra_ring : Γ ⊢[PRAAx] (d + sA) + kB ≐ d + (sA + kB)) (.eqRefl N) hdeg)
  have spA := poly_mod_spec q F R S N G d A hq hF hR hG (poly_red_of_trunc q F N A (d + sA) pos hA)
  have hmul : Γ ⊢[PRAAx] jetMul q F R S N A B ≐
      jetAdd q F N
        (jetMul q F R S N (jetMul q F R S N (polyModQuot q F R S N G d A) B) G)
        (jetMul q F R S N (polyMod q F R S N G d A) B) := by
    refine (jet_mul_congr q F R S N spA.andE₂.andE₂ (.eqRefl B)).eqTrans ?_
    refine (jet_add_mul q F R S N _ _ B pos).eqTrans ?_
    exact jet_add_congr q F N
      ((jet_mul_assoc q F R S N (polyModQuot q F R S N G d A) G B hq hF hR).eqTrans
        ((jet_mul_congr q F R S N (.eqRefl _) (jet_mul_comm q F R S N G B pos hF)).eqTrans
          (jet_mul_assoc q F R S N _ B G hq hF hR).eqSymm))
      (.eqRefl _)
  have hsub := (poly_sub_congr q F N hmul (.eqRefl _)).eqTrans
    (poly_add_sub_cancel q F N _ _ pos
      (poly_mul_red q F R S N _ G pos) (poly_mul_red q F R S N _ B pos))
  exact poly_mod_eq_of_sub_mul q F R S N G d _ _ _ hq hF hR hG
    (poly_mul_red q F R S N A B pos) (poly_mul_red q F R S N _ B pos) hQAB_tr hsub

/-- For degree-bounded inputs `(d + sA) + (d + sB) ≤ N`, `polyMod (A * B) = polyModMul A B`. -/
theorem poly_mod_mul_eq_modMul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B sA sB : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (d + sA) ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B (d + sB) ≐ B)
    (hdeg : Γ ⊢[PRAAx] le ((d + sA) + (d + sB)) N) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetMul q F R S N A B) ≐
      polyModMul q F R S N G d A B := by
  have pos := le_trans Common.one_le_two hq
  have hL := poly_mod_mul_left_of_trunc q F R S N G d A B sA (d + sB) hq hF hR hG hA hB hdeg
  have hdeg2 : Γ ⊢[PRAAx] le ((d + sB) + d) N := by
    have h1 : Γ ⊢[PRAAx] le d (d + sA) := le_add_right d sA
    ipra_le! with [h1, hdeg]
  have hR' := poly_mod_mul_left_of_trunc q F R S N G d B (polyMod q F R S N G d A) sB d
    hq hF hR hG hB (poly_mod_trunc q F R S N G d A hq hF hR hG) hdeg2
  refine hL.eqTrans ?_
  refine (poly_mod_congr q F R S N G d (jet_mul_comm q F R S N (polyMod q F R S N G d A) B pos hF)).eqTrans ?_
  refine hR'.eqTrans ?_
  exact poly_mod_congr q F R S N G d (jet_mul_comm q F R S N (polyMod q F R S N G d B) (polyMod q F R S N G d A) pos hF)

theorem poly_modMul_comm [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A B ≐ polyModMul q F R S N G d B A :=
  poly_mod_congr q F R S N G d
    (jet_mul_comm q F R S N (polyMod q F R S N G d A) (polyMod q F R S N G d B)
      (le_trans Common.one_le_two hq) hF)

theorem poly_modMul_zero_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (jetZero q F N) B ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  refine (poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N (poly_mod_zero q F R S N G d hq hF hR hG) (.eqRefl _))).eqTrans ?_
  refine (poly_mod_congr q F R S N G d
    ((jet_mul_comm q F R S N (jetZero q F N) _ pos hF).eqTrans (jet_mul_zero q F R S N _))).eqTrans ?_
  exact poly_mod_zero q F R S N G d hq hF hR hG

theorem poly_modMul_zero_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (jetZero q F N) ≐ jetZero q F N :=
  (poly_modMul_comm q F R S N G d A (jetZero q F N) hq hF).eqTrans
    (poly_modMul_zero_left q F R S N G d A hq hF hR hG)

theorem poly_modMul_unit_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (jetUnit q F R S N) A ≐ polyMod q F R S N G d A := by
  refine (poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N (poly_mod_unit q F R S N G d hq hF hR hG hd) (.eqRefl _))).eqTrans ?_
  refine (poly_mod_congr q F R S N G d
    (poly_unit_mul_of_red q F R S N _ hq hF hR (poly_mod_red q F R S N G d A hq hF hR hG))).eqTrans ?_
  exact poly_mod_idemp q F R S N G d A hq hF hR hG

theorem poly_modMul_unit_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (jetUnit q F R S N) ≐ polyMod q F R S N G d A :=
  (poly_modMul_comm q F R S N G d A (jetUnit q F R S N) hq hF).eqTrans
    (poly_modMul_unit_left q F R S N G d A hq hF hR hG hd)

theorem poly_modMul_add_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (jetAdd q F N A B) C ≐
      jetAdd q F N (polyModMul q F R S N G d A C) (polyModMul q F R S N G d B C) := by
  have pos := le_trans Common.one_le_two hq
  refine (poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N (poly_mod_add q F R S N G d A B hq hF hR hG) (.eqRefl _))).eqTrans ?_
  refine (poly_mod_congr q F R S N G d
    (jet_add_mul q F R S N (polyMod q F R S N G d A) (polyMod q F R S N G d B)
      (polyMod q F R S N G d C) pos)).eqTrans ?_
  exact poly_mod_add q F R S N G d _ _ hq hF hR hG

theorem poly_modMul_add_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (jetAdd q F N B C) ≐
      jetAdd q F N (polyModMul q F R S N G d A B) (polyModMul q F R S N G d A C) :=
  (poly_modMul_comm q F R S N G d A (jetAdd q F N B C) hq hF).eqTrans
    ((poly_modMul_add_left q F R S N G d B C A hq hF hR hG).eqTrans
      (jet_add_congr q F N (poly_modMul_comm q F R S N G d B A hq hF)
        (poly_modMul_comm q F R S N G d C A hq hF)))

theorem poly_modMul_neg_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (polyNeg q F N A) B ≐
      polyNeg q F N (polyModMul q F R S N G d A B) := by
  have pos := le_trans Common.one_le_two hq
  refine (poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N (poly_mod_neg q F R S N G d A hq hF hR hG hA) (.eqRefl _))).eqTrans ?_
  refine (poly_mod_congr q F R S N G d (poly_mul_neg_left q F R S N _ _ pos)).eqTrans ?_
  exact poly_mod_neg q F R S N G d _ hq hF hR hG
    (poly_mul_red q F R S N (polyMod q F R S N G d A) (polyMod q F R S N G d B) pos)

theorem poly_modMul_neg_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (polyNeg q F N B) ≐
      polyNeg q F N (polyModMul q F R S N G d A B) :=
  (poly_modMul_comm q F R S N G d A (polyNeg q F N B) hq hF).eqTrans
    ((poly_modMul_neg_left q F R S N G d B A hq hF hR hG hB).eqTrans
      (poly_neg_congr q F N (poly_modMul_comm q F R S N G d B A hq hF)))

theorem poly_modMul_sub_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (polySub q F N A B) C ≐
      polySub q F N (polyModMul q F R S N G d A C) (polyModMul q F R S N G d B C) :=
  (poly_modMul_add_left q F R S N G d A (polyNeg q F N B) C hq hF hR hG).eqTrans
    (jet_add_congr q F N (.eqRefl _) (poly_modMul_neg_left q F R S N G d B C hq hF hR hG hB))

theorem poly_modMul_sub_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hC : Γ ⊢[PRAAx] jetScale q F N one C ≐ C) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (polySub q F N B C) ≐
      polySub q F N (polyModMul q F R S N G d A B) (polyModMul q F R S N G d A C) :=
  (poly_modMul_add_right q F R S N G d A B (polyNeg q F N C) hq hF hR hG).eqTrans
    (jet_add_congr q F N (.eqRefl _) (poly_modMul_neg_right q F R S N G d A C hq hF hR hG hC))

theorem poly_modMul_scale_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d a A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (jetScale q F N a A) B ≐
      jetScale q F N a (polyModMul q F R S N G d A B) := by
  have pos := le_trans Common.one_le_two hq
  refine (poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N (poly_mod_scale q F R S N G d a A hq hF hR hG) (.eqRefl _))).eqTrans ?_
  refine (poly_mod_congr q F R S N G d (jet_scale_mul q F R S N a _ _ pos)).eqTrans ?_
  exact poly_mod_scale q F R S N G d a _ hq hF hR hG

theorem poly_modMul_act_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d z A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (jetAct q F R S N z A) B ≐
      jetAct q F R S N z (polyModMul q F R S N G d A B) := by
  refine (poly_mod_congr q F R S N G d
    (jet_mul_congr q F R S N (poly_mod_act q F R S N G d z A hq hF hR hG) (.eqRefl _))).eqTrans ?_
  refine (poly_mod_congr q F R S N G d (jet_act_mul q F R S N z _ _ hq hF hR)).eqTrans ?_
  exact poly_mod_act q F R S N G d z _ hq hF hR hG

theorem poly_modMul_div_left_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hz : Γ ⊢[PRAAx] polyMod q F R S N G d A ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A B ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  refine (poly_mod_congr q F R S N G d (jet_mul_congr q F R S N hz (.eqRefl _))).eqTrans ?_
  refine (poly_mod_congr q F R S N G d
    ((jet_mul_comm q F R S N (jetZero q F N) _ pos hF).eqTrans (jet_mul_zero q F R S N _))).eqTrans ?_
  exact poly_mod_zero q F R S N G d hq hF hR hG

/-! ### Prefix lifting for sharp `polyModMul` associativity at `le (two * d) N` -/

private theorem poly_lift_entry [ModularCoefficients]
    (q F N M X k i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hNM : Γ ⊢[PRAAx] le N M) (_hkN : Γ ⊢[PRAAx] le k N)
    (hX : Γ ⊢[PRAAx] polyTrunc q F N X k ≐ X) (hiN : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (polyTrunc q F M X k) i ≐ entry X i := by
  have hiM : Γ ⊢[PRAAx] lt i M := lt_of_lt_of_le hiN hNM
  have hXr := poly_red_of_trunc q F N X k hq hX
  ipra_cases (lt_or_le i k) as [hik, hki] with [hq, hiM, hiN, hXr, hX]
  · exact (poly_trunc_low q F M X k i hiM hik).eqTrans (polyRed_at q F N X i hXr hiN)
  · exact (poly_trunc_high q F M X k i hq hiM hki).eqTrans
      ((poly_trunc_high q F N X k i hq hiN hki).eqSymm.eqTrans (entry_congr hX (.eqRefl i)))

private theorem poly_lift_monic [ModularCoefficients] [UnitalCoefficients]
    (q F R S N M G d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hNM : Γ ⊢[PRAAx] le N M)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMonic q F R S M (polyTrunc q F M G (succ d)) d := by
  have pos := le_trans Common.one_le_two hq
  have hdM : Γ ⊢[PRAAx] lt d M := lt_of_lt_of_le hG.andE₁ hNM
  have htr : Γ ⊢[PRAAx] polyTrunc q F M (polyTrunc q F M G (succ d)) (succ d) ≐
      polyTrunc q F M G (succ d) :=
    poly_trunc_idemp q F M G (succ d) pos
  have hent : Γ ⊢[PRAAx] entry (polyTrunc q F M G (succ d)) d ≐ coeffUnit q F R S :=
    (poly_trunc_low q F M G (succ d) d hdM (Common.lt_succ_of_le (le_refl d))).eqTrans
      ((scalar_right_congr q F one hG.andE₂.andE₂).eqTrans (coeff_unit_one q F R S hq hF hR))
  exact .andI hdM (.andI htr hent)

private theorem poly_lift_read [ModularCoefficients]
    (q F N M X k i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hNM : Γ ⊢[PRAAx] le N M) (hkN : Γ ⊢[PRAAx] le k N)
    (hX : Γ ⊢[PRAAx] polyTrunc q F N X k ≐ X) (hiN : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ i)) ⟶
      inst2 jetEntry (var 0) (Syn.shift (polyTrunc q F M X k)) ≐
      inst2 jetEntry (var 0) (Syn.shift X)) := by
  ipra_enter [hj] with [hq, hNM, hkN, hX, hiN] using [subst_polyTrunc]
  ipra_scope j sh Δ shifting [q, F, N, M, X, k, i]
  have hjN : Δ ⊢[PRAAx] lt j N' := lt_of_le_of_lt (Common.le_of_lt_succ hj) hiN
  exact (jet_entry _ j).eqTrans ((poly_lift_entry q' F' N' M' X' k' j hq hNM hkN hX hjN).eqTrans
    (jet_entry _ j).eqSymm)

private theorem poly_lift_mul_core [ModularCoefficients] [UnitalCoefficients]
    (q F R S N M X Y k l kl : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (_hF : Γ ⊢[PRAAx] le one F)
    (hNM : Γ ⊢[PRAAx] le N M) (hkN : Γ ⊢[PRAAx] le k N) (hlN : Γ ⊢[PRAAx] le l N)
    (hklN : Γ ⊢[PRAAx] le kl N)
    (hX : Γ ⊢[PRAAx] polyTrunc q F N X k ≐ X)
    (hY : Γ ⊢[PRAAx] polyTrunc q F N Y l ≐ Y)
    (hprodM : Γ ⊢[PRAAx] polyTrunc q F M
      (jetMul q F R S M (polyTrunc q F M X k) (polyTrunc q F M Y l)) kl ≐
      jetMul q F R S M (polyTrunc q F M X k) (polyTrunc q F M Y l)) :
    Γ ⊢[PRAAx] jetMul q F R S M (polyTrunc q F M X k) (polyTrunc q F M Y l) ≐
      polyTrunc q F M (jetMul q F R S N X Y) kl := by
  have pos := le_trans Common.one_le_two hq
  refine poly_eq_of_entries q F M _ _ (poly_mul_red q F R S M _ _ pos)
    (poly_trunc_red q F M _ kl pos) ?_
  ipra_enter [hiM] with [pos, hNM, hkN, hlN, hklN, hX, hY, hprodM]
    using [subst_jetMul, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, R, S, N, M, X, Y, k, l, kl]
  ipra_cases (lt_or_le i kl') as [hikl, hkli] with [pos, hNM, hkN, hlN, hklN, hX, hY, hprodM, hiM]
  · have hiN := lt_of_lt_of_le hikl hklN
    have hL_at := jet_mul_at q' F' R' S' M' (polyTrunc q' F' M' X' k') (polyTrunc q' F' M' Y' l') i hiM
    have hN_at := jet_mul_at q' F' R' S' N' X' Y' i hiN
    have hR_at := (poly_trunc_low q' F' M' (jetMul q' F' R' S' N' X' Y') kl' i hiM hikl).eqTrans
      (polyRed_at q' F' N' (jetMul q' F' R' S' N' X' Y') i (poly_mul_red q' F' R' S' N' X' Y' pos) hiN)
    have hread1 := poly_lift_read q' F' N' M' X' k' i pos hNM hkN hX hiN
    have hread2 := poly_lift_read q' F' N' M' Y' l' i pos hNM hlN hY hiN
    have hcau := cauchy_congr jetEntry jetEntry jetEntry jetEntry q' F' R' S'
      (polyTrunc q' F' M' X' k') (polyTrunc q' F' M' Y' l') X' Y' i hread1 hread2
    exact hL_at.eqTrans (hcau.eqTrans (hN_at.eqSymm.eqTrans hR_at.eqSymm))
  · exact (entry_congr hprodM.eqSymm (.eqRefl i)).eqTrans
      ((poly_trunc_high q' F' M' _ kl' i pos hiM hkli).eqTrans
        (poly_trunc_high q' F' M' _ kl' i pos hiM hkli).eqSymm)

private theorem poly_lift_add [ModularCoefficients]
    (q F N M X Y k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (_hNM : Γ ⊢[PRAAx] le N M) (hkN : Γ ⊢[PRAAx] le k N)
    (hX : Γ ⊢[PRAAx] polyTrunc q F N X k ≐ X)
    (hY : Γ ⊢[PRAAx] polyTrunc q F N Y k ≐ Y) :
    Γ ⊢[PRAAx] jetAdd q F M (polyTrunc q F M X k) (polyTrunc q F M Y k) ≐
      polyTrunc q F M (jetAdd q F N X Y) k := by
  have hXr := poly_red_of_trunc q F N X k hq hX
  have hYr := poly_red_of_trunc q F N Y k hq hY
  refine poly_eq_of_entries q F M _ _ (poly_add_red q F M _ _ hq (poly_trunc_red q F M X k hq)
    (poly_trunc_red q F M Y k hq)) (poly_trunc_red q F M _ k hq) ?_
  ipra_enter [hiM] with [hq, hkN, hXr, hYr] using [subst_jetAdd, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, N, M, X, Y, k]
  ipra_cases (lt_or_le i k') as [hik, hki] with [hq, hkN, hXr, hYr, hiM]
  · have hiN : _ ⊢[PRAAx] lt i N' := lt_of_lt_of_le hik hkN
    refine (jet_add_at q' F' M' _ _ i hiM).eqTrans ?_
    refine (sum_congr q' F'
      ((poly_trunc_low q' F' M' X' k' i hiM hik).eqTrans (polyRed_at q' F' N' X' i hXr hiN))
      ((poly_trunc_low q' F' M' Y' k' i hiM hik).eqTrans (polyRed_at q' F' N' Y' i hYr hiN))).eqTrans ?_
    refine ((jet_add_at q' F' N' X' Y' i hiN).eqSymm.eqTrans
      (polyRed_at q' F' N' (jetAdd q' F' N' X' Y') i (poly_add_red q' F' N' X' Y' hq hXr hYr) hiN).eqSymm).eqTrans ?_
    exact (poly_trunc_low q' F' M' (jetAdd q' F' N' X' Y') k' i hiM hik).eqSymm
  · refine (jet_add_at q' F' M' _ _ i hiM).eqTrans ?_
    refine (sum_congr q' F' (poly_trunc_high q' F' M' X' k' i hq hiM hki)
      (poly_trunc_high q' F' M' Y' k' i hq hiM hki)).eqTrans ?_
    exact (empty_add_empty q' F').eqTrans (poly_trunc_high q' F' M' _ k' i hq hiM hki).eqSymm

private theorem poly_lift_trunc_double [ModularCoefficients]
    (q F N M Rm d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (_hNM : Γ ⊢[PRAAx] le N M) (hddN : Γ ⊢[PRAAx] le (d + d) N)
    (hRm : Γ ⊢[PRAAx] polyTrunc q F N Rm d ≐ Rm) :
    Γ ⊢[PRAAx] polyTrunc q F M Rm (d + d) ≐ polyTrunc q F M Rm d := by
  refine poly_eq_of_entries q F M _ _ (poly_trunc_red q F M _ (d + d) hq)
    (poly_trunc_red q F M _ d hq) ?_
  ipra_enter [hiM] with [hq, hddN, hRm] using [subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, N, M, Rm, d]
  ipra_cases (lt_or_le i d') as [hid, hdi] with [hq, hddN, hRm, hiM]
  · exact (poly_trunc_low q' F' M' Rm' (d' + d') i hiM (lt_of_lt_of_le hid (le_add_right d' d'))).eqTrans
      (poly_trunc_low q' F' M' Rm' d' i hiM hid).eqSymm
  · ipra_cases (lt_or_le i (d' + d')) as [hidd, hddi] with [hq, hddN, hRm, hiM, hdi]
    · have hiN := lt_of_lt_of_le hidd hddN
      exact (poly_trunc_low q' F' M' Rm' (d' + d') i hiM hidd).eqTrans
        ((scalar_right_congr q' F' one ((entry_congr hRm.eqSymm (.eqRefl i)).eqTrans
            (poly_trunc_high q' F' N' Rm' d' i hq hiN hdi))).eqTrans
          ((scalar_zero_vec q' F' one).eqTrans
            (poly_trunc_high q' F' M' Rm' d' i hq hiM hdi).eqSymm))
    · exact (poly_trunc_high q' F' M' Rm' (d' + d') i hq hiM hddi).eqTrans
        (poly_trunc_high q' F' M' Rm' d' i hq hiM hdi).eqSymm

private theorem poly_lift_div_eq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N M G d X Y Q Rm : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hNM : Γ ⊢[PRAAx] le N M) (hdN : Γ ⊢[PRAAx] le d N) (hsdN : Γ ⊢[PRAAx] le (succ d) N)
    (hddN : Γ ⊢[PRAAx] le (d + d) N)
    (hG : Γ ⊢[PRAAx] polyTrunc q F N G (succ d) ≐ G)
    (hX : Γ ⊢[PRAAx] polyTrunc q F N X d ≐ X)
    (hY : Γ ⊢[PRAAx] polyTrunc q F N Y d ≐ Y)
    (hQ : Γ ⊢[PRAAx] polyTrunc q F N Q d ≐ Q)
    (hRm : Γ ⊢[PRAAx] polyTrunc q F N Rm d ≐ Rm)
    (heq : Γ ⊢[PRAAx] jetMul q F R S N X Y ≐ jetAdd q F N (jetMul q F R S N Q G) Rm) :
    Γ ⊢[PRAAx] jetMul q F R S M (polyTrunc q F M X d) (polyTrunc q F M Y d) ≐
      jetAdd q F M (jetMul q F R S M (polyTrunc q F M Q d) (polyTrunc q F M G (succ d)))
        (polyTrunc q F M Rm d) := by
  have pos := le_trans Common.one_le_two hq
  have h1 := poly_lift_mul_core q F R S N M X Y d d (d + d) hq hF hNM hdN hdN hddN hX hY
    (poly_trunc_mul q F R S M (polyTrunc q F M X d) (polyTrunc q F M Y d) d d pos
      (poly_trunc_idemp q F M X d pos) (poly_trunc_idemp q F M Y d pos))
  have h2 := poly_lift_mul_core q F R S N M Q G d (succ d) (d + d) hq hF hNM hdN hsdN hddN hQ hG
    (poly_trunc_mul_succ_right q F R S M (polyTrunc q F M Q d) (polyTrunc q F M G (succ d)) d d pos
      (poly_trunc_idemp q F M Q d pos) (poly_trunc_idemp q F M G (succ d) pos))
  have h3 := poly_lift_add q F N M (jetMul q F R S N Q G) Rm (d + d) pos hNM hddN
    (poly_trunc_mul_succ_right q F R S N Q G d d pos hQ hG)
    (poly_trunc_mono q F N Rm d (d + d) pos hRm (le_add_right d d))
  have hRm_up := poly_lift_trunc_double q F N M Rm d pos hNM hddN hRm
  refine h1.eqTrans ((poly_trunc_congr q F M heq (.eqRefl (d + d))).eqTrans ?_)
  exact h3.eqSymm.eqTrans (jet_add_congr q F M h2.eqSymm hRm_up)

private theorem poly_modMul_assoc_of_lifted [ModularCoefficients] [UnitalCoefficients]
    (q F R S N M G d A0 B0 C0 Q1 MAB Q2 L Q3 MBC Q4 Rm : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hNM : Γ ⊢[PRAAx] le N M) (h3dM : Γ ⊢[PRAAx] le ((d + d) + d) M)
    (hA0 : Γ ⊢[PRAAx] polyTrunc q F N A0 d ≐ A0) (hB0 : Γ ⊢[PRAAx] polyTrunc q F N B0 d ≐ B0)
    (hC0 : Γ ⊢[PRAAx] polyTrunc q F N C0 d ≐ C0)
    (hQ1 : Γ ⊢[PRAAx] polyTrunc q F N Q1 d ≐ Q1) (hMAB : Γ ⊢[PRAAx] polyTrunc q F N MAB d ≐ MAB)
    (hQ2 : Γ ⊢[PRAAx] polyTrunc q F N Q2 d ≐ Q2) (hL : Γ ⊢[PRAAx] polyTrunc q F N L d ≐ L)
    (hQ3 : Γ ⊢[PRAAx] polyTrunc q F N Q3 d ≐ Q3) (hMBC : Γ ⊢[PRAAx] polyTrunc q F N MBC d ≐ MBC)
    (hQ4 : Γ ⊢[PRAAx] polyTrunc q F N Q4 d ≐ Q4) (hRm : Γ ⊢[PRAAx] polyTrunc q F N Rm d ≐ Rm)
    (hspAB : Γ ⊢[PRAAx] jetMul q F R S N A0 B0 ≐ jetAdd q F N (jetMul q F R S N Q1 G) MAB)
    (hspBC : Γ ⊢[PRAAx] jetMul q F R S N B0 C0 ≐ jetAdd q F N (jetMul q F R S N Q3 G) MBC)
    (hspMC : Γ ⊢[PRAAx] jetMul q F R S N MAB C0 ≐ jetAdd q F N (jetMul q F R S N Q2 G) L)
    (hspAM : Γ ⊢[PRAAx] jetMul q F R S N A0 MBC ≐ jetAdd q F N (jetMul q F R S N Q4 G) Rm)
    (hGm_mon : Γ ⊢[PRAAx] polyMonic q F R S M (polyTrunc q F M G (succ d)) d) :
    Γ ⊢[PRAAx] L ≐ Rm := by
  have pos := le_trans Common.one_le_two hq
  have hdN : Γ ⊢[PRAAx] le d N := le_of_lt hG.andE₁
  have hsdN : Γ ⊢[PRAAx] le (succ d) N := hq_succ_le_of_lt d N hG.andE₁
  have hddN : Γ ⊢[PRAAx] le (d + d) N := le_congr (hq_two_mul d) (.eqRefl N) h2d
  let Gm := polyTrunc q F M G (succ d)
  have liftE := fun X Y Q Rl hX hY hQ hRl heq =>
    poly_lift_div_eq q F R S N M G d X Y Q Rl hq hF hNM hdN hsdN hddN
      hG.andE₂.andE₁ hX hY hQ hRl heq
  have hAB_M := liftE A0 B0 Q1 MAB hA0 hB0 hQ1 hMAB hspAB
  have hBC_M := liftE B0 C0 Q3 MBC hB0 hC0 hQ3 hMBC hspBC
  have hMC_M := liftE MAB C0 Q2 L hMAB hC0 hQ2 hL hspMC
  have hAM_M := liftE A0 MBC Q4 Rm hA0 hMBC hQ4 hRm hspAM
  let A_M := polyTrunc q F M A0 d
  let B_M := polyTrunc q F M B0 d
  let C_M := polyTrunc q F M C0 d
  let Q1_M := polyTrunc q F M Q1 d
  let MAB_M := polyTrunc q F M MAB d
  let Q2_M := polyTrunc q F M Q2 d
  let L_M := polyTrunc q F M L d
  let Q3_M := polyTrunc q F M Q3 d
  let MBC_M := polyTrunc q F M MBC d
  let Q4_M := polyTrunc q F M Q4 d
  let Rm_M := polyTrunc q F M Rm d
  have hLHS_M : Γ ⊢[PRAAx] jetMul q F R S M (jetMul q F R S M A_M B_M) C_M ≐
      jetAdd q F M (jetMul q F R S M (jetAdd q F M (jetMul q F R S M Q1_M C_M) Q2_M) Gm) L_M := by
    refine (jet_mul_congr q F R S M hAB_M (.eqRefl C_M)).eqTrans ?_
    refine (jet_add_mul q F R S M (jetMul q F R S M Q1_M Gm) MAB_M C_M pos).eqTrans ?_
    refine (jet_add_congr q F M
      ((jet_mul_assoc q F R S M Q1_M Gm C_M hq hF hR).eqTrans
        ((jet_mul_congr q F R S M (.eqRefl Q1_M) (jet_mul_comm q F R S M Gm C_M pos hF)).eqTrans
          (jet_mul_assoc q F R S M Q1_M C_M Gm hq hF hR).eqSymm))
      hMC_M).eqTrans ?_
    exact (jet_add_assoc q F M (jetMul q F R S M (jetMul q F R S M Q1_M C_M) Gm)
      (jetMul q F R S M Q2_M Gm) L_M pos).eqSymm.eqTrans
      (jet_add_congr q F M (jet_add_mul q F R S M (jetMul q F R S M Q1_M C_M) Q2_M Gm pos).eqSymm (.eqRefl L_M))
  have hRHS_M : Γ ⊢[PRAAx] jetMul q F R S M A_M (jetMul q F R S M B_M C_M) ≐
      jetAdd q F M (jetMul q F R S M (jetAdd q F M (jetMul q F R S M A_M Q3_M) Q4_M) Gm) Rm_M := by
    refine (jet_mul_congr q F R S M (.eqRefl A_M) hBC_M).eqTrans ?_
    refine (jet_mul_add q F R S M A_M (jetMul q F R S M Q3_M Gm) MBC_M pos).eqTrans ?_
    refine (jet_add_congr q F M (jet_mul_assoc q F R S M A_M Q3_M Gm hq hF hR).eqSymm hAM_M).eqTrans ?_
    exact (jet_add_assoc q F M (jetMul q F R S M (jetMul q F R S M A_M Q3_M) Gm)
      (jetMul q F R S M Q4_M Gm) Rm_M pos).eqSymm.eqTrans
      (jet_add_congr q F M (jet_add_mul q F R S M (jetMul q F R S M A_M Q3_M) Q4_M Gm pos).eqSymm (.eqRefl Rm_M))
  have hAssoc_M := (hLHS_M.eqSymm.eqTrans (jet_mul_assoc q F R S M A_M B_M C_M hq hF hR)).eqTrans hRHS_M
  have hK1_tr : Γ ⊢[PRAAx] polyTrunc q F M (jetAdd q F M (jetMul q F R S M Q1_M C_M) Q2_M) (d + d) ≐
      jetAdd q F M (jetMul q F R S M Q1_M C_M) Q2_M :=
    poly_trunc_add q F M _ Q2_M (d + d) pos
      (poly_trunc_mul q F R S M Q1_M C_M d d pos (poly_trunc_idemp q F M Q1 d pos) (poly_trunc_idemp q F M C0 d pos))
      (poly_trunc_mono q F M Q2_M d (d + d) pos (poly_trunc_idemp q F M Q2 d pos) (le_add_right d d))
  have hK2_tr : Γ ⊢[PRAAx] polyTrunc q F M (jetAdd q F M (jetMul q F R S M A_M Q3_M) Q4_M) (d + d) ≐
      jetAdd q F M (jetMul q F R S M A_M Q3_M) Q4_M :=
    poly_trunc_add q F M _ Q4_M (d + d) pos
      (poly_trunc_mul q F R S M A_M Q3_M d d pos (poly_trunc_idemp q F M A0 d pos) (poly_trunc_idemp q F M Q3 d pos))
      (poly_trunc_mono q F M Q4_M d (d + d) pos (poly_trunc_idemp q F M Q4 d pos) (le_add_right d d))
  have hLR_M_eq : Γ ⊢[PRAAx] polyTrunc q F M L d ≐ polyTrunc q F M Rm d :=
    (poly_div_unique q F R S M Gm
      (jetAdd q F M (jetMul q F R S M Q1_M C_M) Q2_M) L_M
      (jetAdd q F M (jetMul q F R S M A_M Q3_M) Q4_M) Rm_M
      (d + d) d hq hF hR hGm_mon hK1_tr hK2_tr
      (poly_trunc_idemp q F M L d pos) (poly_trunc_idemp q F M Rm d pos)
      h3dM hAssoc_M).andE₂
  refine poly_eq_of_entries q F N L Rm
    (poly_red_of_trunc q F N L d pos hL)
    (poly_red_of_trunc q F N Rm d pos hRm) ?_
  ipra_enter [hiN] with [pos, hNM, hdN, hL, hRm, hLR_M_eq] using [subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, N, M, L, Rm, d]
  exact (poly_lift_entry q' F' N' M' L' d' i pos hNM hdN hL hiN).eqSymm.eqTrans
    ((entry_congr hLR_M_eq (.eqRefl i)).eqTrans
      (poly_lift_entry q' F' N' M' Rm' d' i pos hNM hdN hRm hiN))

/-- Sharp associativity of quotient multiplication `polyModMul` under `le (two * d) N`. -/
theorem poly_modMul_assoc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (polyModMul q F R S N G d A B) C ≐
      polyModMul q F R S N G d A (polyModMul q F R S N G d B C) := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (hq_zero_or_one_le d) as [hd0, _hd1] with [pos, hq, hF, hR, hG, h2d]
  · have hm1 : _ ⊢[PRAAx] polyMod q F R S N G d (polyModMul q F R S N G d A B) ≐ jetZero q F N :=
      poly_zero_of_trunc_zero q F N _ pos
        ((poly_trunc_congr q F N (.eqRefl _) hd0.eqSymm).eqTrans
          (poly_mod_trunc q F R S N G d _ hq hF hR hG))
    have hm2 : _ ⊢[PRAAx] polyMod q F R S N G d A ≐ jetZero q F N :=
      poly_zero_of_trunc_zero q F N _ pos
        ((poly_trunc_congr q F N (.eqRefl _) hd0.eqSymm).eqTrans
          (poly_mod_trunc q F R S N G d A hq hF hR hG))
    let C0 := polyMod q F R S N G d C
    let BC0 := polyMod q F R S N G d (polyModMul q F R S N G d B C)
    have hL : _ ⊢[PRAAx] polyModMul q F R S N G d (polyModMul q F R S N G d A B) C ≐ jetZero q F N :=
      (poly_mod_congr q F R S N G d (jet_mul_congr q F R S N hm1 (.eqRefl C0))).eqTrans
        ((poly_mod_congr q F R S N G d
          ((jet_mul_comm q F R S N (jetZero q F N) C0 pos hF).eqTrans
            (jet_mul_zero q F R S N C0))).eqTrans
          (poly_mod_zero q F R S N G d hq hF hR hG))
    have hR' : _ ⊢[PRAAx] polyModMul q F R S N G d A (polyModMul q F R S N G d B C) ≐ jetZero q F N :=
      (poly_mod_congr q F R S N G d (jet_mul_congr q F R S N hm2 (.eqRefl BC0))).eqTrans
        ((poly_mod_congr q F R S N G d
          ((jet_mul_comm q F R S N (jetZero q F N) BC0 pos hF).eqTrans
            (jet_mul_zero q F R S N BC0))).eqTrans
          (poly_mod_zero q F R S N G d hq hF hR hG))
    exact hL.eqTrans hR'.eqSymm
  · have hddN : _ ⊢[PRAAx] le (d + d) N := le_congr (hq_two_mul d) (.eqRefl N) h2d
    let A0 := polyMod q F R S N G d A
    let B0 := polyMod q F R S N G d B
    let C0 := polyMod q F R S N G d C
    have hA0 := poly_mod_trunc q F R S N G d A hq hF hR hG
    have hB0 := poly_mod_trunc q F R S N G d B hq hF hR hG
    have hC0 := poly_mod_trunc q F R S N G d C hq hF hR hG
    have spAB_tr := poly_trunc_mul q F R S N A0 B0 d d pos hA0 hB0
    have spBC_tr := poly_trunc_mul q F R S N B0 C0 d d pos hB0 hC0
    have hspAB := poly_mod_spec_raw q F R S N G d (jetMul q F R S N A0 B0) hq hF hR hG
    have hspBC := poly_mod_spec_raw q F R S N G d (jetMul q F R S N B0 C0) hq hF hR hG
    let Q1 := polyModQuot q F R S N G d (jetMul q F R S N A0 B0)
    let M_AB := polyModMul q F R S N G d A B
    let Q3 := polyModQuot q F R S N G d (jetMul q F R S N B0 C0)
    let M_BC := polyModMul q F R S N G d B C
    have hQ1 : _ ⊢[PRAAx] polyTrunc q F N Q1 d ≐ Q1 :=
      poly_modQuot_trunc_of_trunc q F R S N G d (jetMul q F R S N A0 B0) d hq hF hR hG spAB_tr hddN
    have hQ3 : _ ⊢[PRAAx] polyTrunc q F N Q3 d ≐ Q3 :=
      poly_modQuot_trunc_of_trunc q F R S N G d (jetMul q F R S N B0 C0) d hq hF hR hG spBC_tr hddN
    have hMAB : _ ⊢[PRAAx] polyTrunc q F N M_AB d ≐ M_AB := hspAB.andE₂.andE₁
    have hMBC : _ ⊢[PRAAx] polyTrunc q F N M_BC d ≐ M_BC := hspBC.andE₂.andE₁
    have spMC_tr := poly_trunc_mul q F R S N M_AB C0 d d pos hMAB hC0
    have spAM_tr := poly_trunc_mul q F R S N A0 M_BC d d pos hA0 hMBC
    have hspMC := poly_mod_spec_raw q F R S N G d (jetMul q F R S N M_AB C0) hq hF hR hG
    have hspAM := poly_mod_spec_raw q F R S N G d (jetMul q F R S N A0 M_BC) hq hF hR hG
    let Q2 := polyModQuot q F R S N G d (jetMul q F R S N M_AB C0)
    let L := polyModMul q F R S N G d (polyModMul q F R S N G d A B) C
    let Q4 := polyModQuot q F R S N G d (jetMul q F R S N A0 M_BC)
    let Rm := polyModMul q F R S N G d A (polyModMul q F R S N G d B C)
    have hQ2 : _ ⊢[PRAAx] polyTrunc q F N Q2 d ≐ Q2 :=
      poly_modQuot_trunc_of_trunc q F R S N G d (jetMul q F R S N M_AB C0) d hq hF hR hG spMC_tr hddN
    have hQ4 : _ ⊢[PRAAx] polyTrunc q F N Q4 d ≐ Q4 :=
      poly_modQuot_trunc_of_trunc q F R S N G d (jetMul q F R S N A0 M_BC) d hq hF hR hG spAM_tr hddN
    have hL : _ ⊢[PRAAx] polyTrunc q F N L d ≐ L := poly_modMul_trunc q F R S N G d _ C hq hF hR hG
    have hRm : _ ⊢[PRAAx] polyTrunc q F N Rm d ≐ Rm := poly_modMul_trunc q F R S N G d A _ hq hF hR hG
    have hL_eq : _ ⊢[PRAAx] L ≐ polyMod q F R S N G d (jetMul q F R S N M_AB C0) :=
      poly_mod_congr q F R S N G d (jet_mul_congr q F R S N (poly_mod_idemp q F R S N G d _ hq hF hR hG) (.eqRefl _))
    have hR_eq : _ ⊢[PRAAx] Rm ≐ polyMod q F R S N G d (jetMul q F R S N A0 M_BC) :=
      poly_mod_congr q F R S N G d (jet_mul_congr q F R S N (.eqRefl _) (poly_mod_idemp q F R S N G d _ hq hF hR hG))
    let M := N + d
    have h3dM : _ ⊢[PRAAx] le ((d + d) + d) M := Common.add_le_add hddN (le_refl d)
    have hGm_mon := poly_lift_monic q F R S N M G d hq hF hR (le_add_right N d) hG
    have hspAB_eq := (poly_mul_red q F R S N A0 B0 pos).eqSymm.eqTrans hspAB.andE₂.andE₂
    have hspBC_eq := (poly_mul_red q F R S N B0 C0 pos).eqSymm.eqTrans hspBC.andE₂.andE₂
    have hMC_eq := ((poly_mul_red q F R S N M_AB C0 pos).eqSymm.eqTrans hspMC.andE₂.andE₂).eqTrans
      (jet_add_congr q F N (.eqRefl _) hL_eq.eqSymm)
    have hAM_eq := ((poly_mul_red q F R S N A0 M_BC pos).eqSymm.eqTrans hspAM.andE₂.andE₂).eqTrans
      (jet_add_congr q F N (.eqRefl _) hR_eq.eqSymm)
    exact poly_modMul_assoc_of_lifted q F R S N M G d
      A0 B0 C0 Q1 M_AB Q2 L Q3 M_BC Q4 Rm hq hF hR hG h2d (le_add_right N d) h3dM
      hA0 hB0 hC0 hQ1 hMAB hQ2 hL hQ3 hMBC hQ4 hRm
      hspAB_eq hspBC_eq hMC_eq hAM_eq hGm_mon

/-! ### Quotient Exponentiation `polyModPow` -/

/-- Packed data for repeated quotient exponentiation modulo `G`. -/
def polyModPowData (q F R S N G d A : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d A))
omit [Coefficients] in
ipra_subst polyModPowData

private def polyModPowStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let rs := sndT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  let dA := sndT (sndT (var 0))
  polyMod (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG) (sndT nG) (fstT dA)
    (jetUnit (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG))

private def polyModPowStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let nG := fstT (sndT (var 2))
  let dA := sndT (sndT (var 2))
  polyModMul (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG) (sndT nG) (fstT dA)
    (var 1) (sndT dA)

/-- Constructive `m`-th power of `A` in `R[X]/(G)` modulo monic `G` of degree `d`. -/
def polyModPow (q F R S N G d A m : PTm n) : PTm n :=
  ap2 (rec2 polyModPowStart polyModPowStep) m (polyModPowData q F R S N G d A)
omit [Coefficients] in
ipra_subst polyModPow [subst_ap2, subst_polyModPowData]

theorem poly_modPow_congr (q F R S N G d : PTm n) {A A' m m' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A m ≐ polyModPow q F R S N G d A' m' := by
  ipra_congr (polyModPow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d, hA, hm]

theorem poly_modPow_zero (q F R S N G d A : PTm n) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A zero ≐
      polyMod q F R S N G d (jetUnit q F R S N) := by
  refine (rec2_zero polyModPowStart polyModPowStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyModPowStart (polyModPowData q F R S N G d A) ≐ _
  ipra_eval [inst1, polyModPowStart, polyModPowData, subst_polyMod, subst_jetUnit]

theorem poly_modPow_succ (q F R S N G d A m : PTm n) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A (succ m) ≐
      polyModMul q F R S N G d (polyModPow q F R S N G d A m) A := by
  refine (rec2_succ polyModPowStart polyModPowStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyModPowStep m (polyModPow q F R S N G d A m)
    (polyModPowData q F R S N G d A) ≐ _
  ipra_eval [polyModPowStep, polyModPowData, subst_polyModMul]

theorem poly_modPow_zero_of_one [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A zero ≐ jetUnit q F R S N :=
  (poly_modPow_zero q F R S N G d A).eqTrans (poly_mod_unit q F R S N G d hq hF hR hG hd)

theorem poly_modPow_one [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A one ≐ polyMod q F R S N G d A :=
  (poly_modPow_succ q F R S N G d A zero).eqTrans
    ((poly_modMul_congr q F R S N G d (poly_modPow_zero_of_one q F R S N G d A hq hF hR hG hd) (.eqRefl A)).eqTrans
      (poly_modMul_unit_left q F R S N G d A hq hF hR hG hd))

theorem poly_modPow_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModPow q F R S N G d A m) d ≐
      polyModPow q F R S N G d A m := by
  ipra_cases (zero_or_succ m) as [hz, hs] with [hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N (poly_modPow_congr q F R S N G d (.eqRefl A) hz) (.eqRefl d)).eqTrans ?_
    refine (poly_trunc_congr q F N (poly_modPow_zero q F R S N G d A) (.eqRefl d)).eqTrans ?_
    exact (poly_mod_trunc q F R S N G d (jetUnit q F R S N) hq hF hR hG).eqTrans
      ((poly_modPow_zero q F R S N G d A).eqSymm.eqTrans
        (poly_modPow_congr q F R S N G d (.eqRefl A) hz.eqSymm))
  · refine (poly_trunc_congr q F N (poly_modPow_congr q F R S N G d (.eqRefl A) hs) (.eqRefl d)).eqTrans ?_
    refine (poly_trunc_congr q F N (poly_modPow_succ q F R S N G d A (pred m)) (.eqRefl d)).eqTrans ?_
    exact (poly_modMul_trunc q F R S N G d _ A hq hF hR hG).eqTrans
      ((poly_modPow_succ q F R S N G d A (pred m)).eqSymm.eqTrans
        (poly_modPow_congr q F R S N G d (.eqRefl A) hs.eqSymm))

theorem poly_modPow_mod [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (polyModPow q F R S N G d A m) ≐
      polyModPow q F R S N G d A m :=
  poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
    (poly_modPow_trunc q F R S N G d A m hq hF hR hG)

theorem poly_modPow_mod_arg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (polyMod q F R S N G d A) m ≐
      polyModPow q F R S N G d A m := by
  ipra_induct m using [subst_polyModPow, subst_polyMod]
  · exact (poly_modPow_zero q F R S N G d _).eqTrans (poly_modPow_zero q F R S N G d A).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG] using [subst_polyModPow, subst_polyMod]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, A]
    refine (poly_modPow_succ q' F' R' S' N' G' d' _ m').eqTrans ?_
    refine (poly_modMul_congr q' F' R' S' N' G' d' ih
      (.eqRefl (polyMod q' F' R' S' N' G' d' A'))).eqTrans ?_
    exact (poly_modMul_mod_right q' F' R' S' N' G' d' _ A' hq hF hR hG).eqTrans
      (poly_modPow_succ q' F' R' S' N' G' d' A' m').eqSymm

theorem poly_modPow_add [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A k m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A (k + m) ≐
      polyModMul q F R S N G d (polyModPow q F R S N G d A k) (polyModPow q F R S N G d A m) := by
  ipra_induct m using [subst_polyModPow, subst_polyModMul]
  · refine (poly_modPow_congr q F R S N G d (.eqRefl A)
      (by ipra_ring : Γ ⊢[PRAAx] k + zero ≐ k)).eqTrans ?_
    refine (poly_modPow_mod q F R S N G d A k hq hF hR hG).eqSymm.eqTrans ?_
    refine (poly_modMul_unit_right q F R S N G d _ hq hF hR hG hd).eqSymm.eqTrans ?_
    exact poly_modMul_congr q F R S N G d (.eqRefl _)
      (poly_modPow_zero_of_one q F R S N G d A hq hF hR hG hd).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG, h2d] using [subst_polyModPow, subst_polyModMul]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, A, k]
    refine (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') (add_succ k' m')).eqTrans ?_
    refine (poly_modPow_succ q' F' R' S' N' G' d' A' (k' + m')).eqTrans ?_
    refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl A')).eqTrans ?_
    refine (poly_modMul_assoc q' F' R' S' N' G' d' _ _ A' hq hF hR hG h2d).eqTrans ?_
    exact poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
      (poly_modPow_succ q' F' R' S' N' G' d' A' m').eqSymm

theorem poly_modPow_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (polyModMul q F R S N G d A B) m ≐
      polyModMul q F R S N G d (polyModPow q F R S N G d A m) (polyModPow q F R S N G d B m) := by
  ipra_induct m using [subst_polyModPow, subst_polyModMul]
  · refine (poly_modPow_zero_of_one q F R S N G d _ hq hF hR hG hd).eqTrans ?_
    refine ((poly_modMul_unit_left q F R S N G d (jetUnit q F R S N) hq hF hR hG hd).eqTrans
      (poly_mod_unit q F R S N G d hq hF hR hG hd)).eqSymm.eqTrans ?_
    exact poly_modMul_congr q F R S N G d
      (poly_modPow_zero_of_one q F R S N G d A hq hF hR hG hd).eqSymm
      (poly_modPow_zero_of_one q F R S N G d B hq hF hR hG hd).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG, h2d] using [subst_polyModPow, subst_polyModMul]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, A, B]
    let Am := polyModPow q' F' R' S' N' G' d' A' m'
    let Bm := polyModPow q' F' R' S' N' G' d' B' m'
    refine (poly_modPow_succ q' F' R' S' N' G' d' _ m').eqTrans ?_
    refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans ?_
    refine (poly_modMul_assoc q' F' R' S' N' G' d' Am Bm (polyModMul q' F' R' S' N' G' d' A' B') hq hF hR hG h2d).eqTrans ?_
    refine (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl Am)
      ((poly_modMul_assoc q' F' R' S' N' G' d' Bm A' B' hq hF hR hG h2d).eqSymm.eqTrans
        ((poly_modMul_congr q' F' R' S' N' G' d' (poly_modMul_comm q' F' R' S' N' G' d' Bm A' hq hF) (.eqRefl B')).eqTrans
          (poly_modMul_assoc q' F' R' S' N' G' d' A' Bm B' hq hF hR hG h2d)))).eqTrans ?_
    refine (poly_modMul_assoc q' F' R' S' N' G' d' Am A' (polyModMul q' F' R' S' N' G' d' Bm B') hq hF hR hG h2d).eqSymm.eqTrans ?_
    exact poly_modMul_congr q' F' R' S' N' G' d'
      (poly_modPow_succ q' F' R' S' N' G' d' A' m').eqSymm
      (poly_modPow_succ q' F' R' S' N' G' d' B' m').eqSymm

theorem poly_modPow_eq_mod_power [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A) :
    Γ ⊢[PRAAx] le (d * m) N ⟶
      polyModPow q F R S N G d A m ≐ polyMod q F R S N G d (jetPower q F R S N A m) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyModPow, subst_polyMod, subst_jetPower]
  · ipra_enter [_h0] with [hq, hF, hR, hG, hd] using [subst_polyModPow, subst_polyMod, subst_jetPower]
    exact (poly_modPow_zero q F R S N G d A).eqTrans
      (poly_mod_congr q F R S N G d (jet_power_zero q F R S N A).eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, hA] using [subst_polyModPow, subst_polyMod, subst_jetPower]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, A]
    ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG, hd, hA] using [subst_polyModPow, subst_polyMod, subst_jetPower]
    have hprev : _ ⊢[PRAAx] polyModPow q' F' R' S' N' G' d' A' m' ≐
        polyMod q' F' R' S' N' G' d' (jetPower q' F' R' S' N' A' m') :=
      ih.impE (le_trans (hq_mul_le_succ d' m') hm')
    have hPow_eq : _ ⊢[PRAAx] polyModPow q' F' R' S' N' G' d' A' (succ m') ≐
        polyMod q' F' R' S' N' G' d' (jetMul q' F' R' S' N'
          (polyMod q' F' R' S' N' G' d' (jetPower q' F' R' S' N' A' m')) A') :=
      (poly_modPow_succ q' F' R' S' N' G' d' A' m').eqTrans
        (poly_mod_congr q' F' R' S' N' G' d' (jet_mul_congr q' F' R' S' N'
          ((poly_modPow_mod q' F' R' S' N' G' d' A' m' hq hF hR hG).eqTrans hprev)
          (poly_mod_eq_self_of_trunc q' F' R' S' N' G' d' A' hq hF hR hG hA)))
    have hsum : _ ⊢[PRAAx] le (d' * m' + d') N' := le_congr (hq_mul_succ_right d' m') (.eqRefl N') hm'
    ipra_cases (zero_or_succ m') as [hz, hs] with [pos, hq, hF, hR, hG, hd, hA, hPow_eq, hsum]
    · have hp0 : _ ⊢[PRAAx] jetPower q' F' R' S' N' A' m' ≐ jetUnit q' F' R' S' N' :=
        (poly_power_congr q' F' R' S' N' (.eqRefl A') hz).eqTrans (jet_power_zero q' F' R' S' N' A')
      have h1 : _ ⊢[PRAAx] jetPower q' F' R' S' N' A' (succ m') ≐ A' :=
        (jet_power_succ q' F' R' S' N' A' m').eqTrans
          ((jet_mul_congr q' F' R' S' N' hp0 (.eqRefl A')).eqTrans
            (poly_unit_mul_of_red q' F' R' S' N' A' hq hF hR (poly_red_of_trunc q' F' N' A' d' pos hA)))
      exact (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') (congrSucc hz)).eqTrans
        ((poly_modPow_one q' F' R' S' N' G' d' A' hq hF hR hG hd).eqTrans
          (poly_mod_congr q' F' R' S' N' G' d' h1.eqSymm))
    · have h1m : _ ⊢[PRAAx] le one m' := le_congr (.eqRefl one) hs.eqSymm (zero_lt_succ (pred m'))
      have hPm_tr : _ ⊢[PRAAx] polyTrunc q' F' N' (jetPower q' F' R' S' N' A' m') (d' * m') ≐
          jetPower q' F' R' S' N' A' m' :=
        poly_trunc_power q' F' R' S' N' A' d' m' hq hF hR h1m hA
      have hdm1 : _ ⊢[PRAAx] le d' (d' * m') :=
        le_congr (by ipra_ring) (.eqRefl _) (hq_mul_le_of_le d' one m' h1m)
      have hd_m_eq : _ ⊢[PRAAx] d' + monus (d' * m') d' ≐ d' * m' := hq_add_monus d' (d' * m') hdm1
      have hPm_tr' : _ ⊢[PRAAx] polyTrunc q' F' N' (jetPower q' F' R' S' N' A' m')
          (d' + monus (d' * m') d') ≐ jetPower q' F' R' S' N' A' m' :=
        (poly_trunc_congr q' F' N' (.eqRefl _) hd_m_eq).eqTrans hPm_tr
      have hle_sum' : _ ⊢[PRAAx] le ((d' + monus (d' * m') d') + d') N' :=
        le_congr (congrAdd hd_m_eq.eqSymm (.eqRefl d')) (.eqRefl N') hsum
      have hlm := poly_mod_mul_left_of_trunc q' F' R' S' N' G' d'
        (jetPower q' F' R' S' N' A' m') A' (monus (d' * m') d') d'
        hq hF hR hG hPm_tr' hA hle_sum'
      exact hPow_eq.eqTrans (hlm.eqSymm.eqTrans
        (poly_mod_congr q' F' R' S' N' G' d' (jet_power_succ q' F' R' S' N' A' m').eqSymm))

/-! ### Evaluation Homomorphisms at Roots & Factor Projections -/

theorem poly_eval_zero_add [ModularCoefficients] [UnitalCoefficients]
    (q F R S X D A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffZero q F) (towerEval q F R S X D A) ≐
      towerEval q F R S X D A := by
  have pos := le_trans Common.one_le_two hq
  exact (sum_congr q F (.eqRefl (coeffZero q F)) (tower_eval_unit q F R S X D A hq hF hR).eqSymm).eqTrans
    ((zero_add_product q F R S _ _ pos).eqTrans (tower_eval_unit q F R S X D A hq hF hR))

theorem poly_eval_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] towerEval q F R S X N (jetZero q F N) ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  exact (poly_eval_trunc_eq q F R S X N (jetZero q F N) zero hq hF hR (zero_le N)
    (poly_trunc_zero q F N zero pos)).eqTrans (tower_eval_zero q F R S X _)

theorem poly_eval_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] towerEval q F R S X N (jetUnit q F R S N) ≐ coeffUnit q F R S := by
  have h1N := hq_succ_le_of_lt zero N hN
  refine (poly_eval_trunc_eq q F R S X N (jetUnit q F R S N) one hq hF hR h1N
    (poly_trunc_unit q F R S N one hq hF hR (le_refl one))).eqTrans ?_
  refine (tower_eval_succ q F R S X zero (jetUnit q F R S N)).eqTrans ?_
  refine (sum_congr q F (tower_eval_zero q F R S X _)
    (mul_pair_congr q F R S (coeff_power_zero q F R S X)
      (poly_unit_entry_zero q F R S N hq hF hR hN))).eqTrans ?_
  exact (zero_add_product q F R S (coeffUnit q F R S) (coeffUnit q F R S)
    (le_trans Common.one_le_two hq)).eqTrans (unit_square q F R S hq hF hR)

theorem poly_eval_act_upto [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N D z A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hDN : Γ ⊢[PRAAx] le D N) :
    Γ ⊢[PRAAx] towerEval q F R S X D (jetAct q F R S N z A) ≐
      coeffMul q F R S z (towerEval q F R S X D A) := by
  have pos := le_trans Common.one_le_two hq
  have himp : Γ ⊢[PRAAx] le D N ⟶
      towerEval q F R S X D (jetAct q F R S N z A) ≐
      coeffMul q F R S z (towerEval q F R S X D A) := by
    ipra_induct D using [subst_towerEval, subst_jetAct]
    · ipra_enter [_h0] with [pos] using [subst_towerEval, subst_jetAct]
      exact (tower_eval_zero q F R S X _).eqTrans
        ((empty_product q F R S z).eqSymm.eqTrans
          (mul_pair_congr q F R S (.eqRefl z) (tower_eval_zero q F R S X A).eqSymm))
    · ipra_step [ih] with [pos, hq, hF, hR] using [subst_towerEval, subst_jetAct]
      ipra_scope D' sh Δ shifting [q, F, R, S, X, N, z, A]
      ipra_enter [hD] with [ih, pos, hq, hF, hR] using [subst_towerEval, subst_jetAct]
      have hprev := ih.impE (le_trans (le_succ_self D') hD)
      have hDN_lt : _ ⊢[PRAAx] lt D' N' := lt_of_lt_of_le (Common.lt_succ_of_le (le_refl D')) hD
      have hterm : _ ⊢[PRAAx] coeffMul q' F' R' S' (coeffPower q' F' R' S' X' D')
          (entry (jetAct q' F' R' S' N' z' A') D') ≐
          coeffMul q' F' R' S' z' (coeffMul q' F' R' S' (coeffPower q' F' R' S' X' D') (entry A' D')) :=
        (mul_pair_congr q' F' R' S' (.eqRefl (coeffPower q' F' R' S' X' D'))
          (jet_act_at q' F' R' S' N' z' A' D' hDN_lt)).eqTrans
          ((coeff_mul_assoc q' F' R' S' (coeffPower q' F' R' S' X' D') z' (entry A' D') hq hF hR).eqSymm.eqTrans
            ((mul_pair_congr q' F' R' S' (coeff_mul_comm q' F' R' S' (coeffPower q' F' R' S' X' D') z' pos hF)
              (.eqRefl (entry A' D'))).eqTrans
              (coeff_mul_assoc q' F' R' S' z' (coeffPower q' F' R' S' X' D') (entry A' D') hq hF hR)))
      exact (tower_eval_succ q' F' R' S' X' D' (jetAct q' F' R' S' N' z' A')).eqTrans
        ((sum_congr q' F' hprev hterm).eqTrans
          ((mul_add_vec q' F' R' S' z' (towerEval q' F' R' S' X' D' A')
            (coeffMul q' F' R' S' (coeffPower q' F' R' S' X' D') (entry A' D')) pos).eqSymm.eqTrans
            (mul_pair_congr q' F' R' S' (.eqRefl z') (tower_eval_succ q' F' R' S' X' D' A').eqSymm)))
  exact himp.impE hDN

theorem poly_eval_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N z A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] towerEval q F R S X N (jetAct q F R S N z A) ≐
      coeffMul q F R S z (towerEval q F R S X N A) :=
  poly_eval_act_upto q F R S X N N z A hq hF hR (le_refl N)

theorem poly_eval_mul_monic_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N Q G a d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hQ : Γ ⊢[PRAAx] polyTrunc q F N Q a ≐ Q)
    (had : Γ ⊢[PRAAx] le (a + d) N) :
    Γ ⊢[PRAAx] towerEval q F R S X N (jetMul q F R S N Q G) ≐
      coeffMul q F R S (towerEval q F R S X N Q) (towerEval q F R S X N G) := by
  have pos := le_trans Common.one_le_two hq
  have hdN := hG.andE₁
  have hsplit := poly_split_top q F N G d pos hG.andE₂.andE₁ hdN
  let G_lo := polyTrunc q F N G d
  let G_hi := polyMonomial q F N d (entry G d)
  have hmul_split : Γ ⊢[PRAAx] jetMul q F R S N Q G ≐
      jetAdd q F N (jetMul q F R S N Q G_lo) (jetMul q F R S N G_hi Q) :=
    (jet_mul_congr q F R S N (.eqRefl Q) hsplit).eqTrans
      ((jet_mul_add q F R S N Q G_lo G_hi pos).eqTrans
        (jet_add_congr q F N (.eqRefl _) (jet_mul_comm q F R S N Q G_hi pos hF)))
  have he1 : Γ ⊢[PRAAx] towerEval q F R S X N (jetMul q F R S N Q G_lo) ≐
      coeffMul q F R S (towerEval q F R S X N Q) (towerEval q F R S X N G_lo) :=
    poly_eval_mul q F R S X N Q G_lo a d hq hF hR had hQ (poly_trunc_idemp q F N G d pos)
  have he2 : Γ ⊢[PRAAx] towerEval q F R S X N (jetMul q F R S N G_hi Q) ≐
      coeffMul q F R S (towerEval q F R S X N Q) (towerEval q F R S X N G_hi) := by
    have hda : Γ ⊢[PRAAx] le (d + a) N := le_congr (add_comm a d) (.eqRefl N) had
    have haN : Γ ⊢[PRAAx] le a N := le_trans (le_add_right a d) had
    have hmm := poly_eval_monomial_mul q F R S X N d (entry G d) Q a hq hF hR hda hQ
    have hmon := poly_eval_monomial q F R S X N d (entry G d) pos hF hdN
    have hteq := poly_eval_trunc_eq q F R S X N Q a hq hF hR haN hQ
    exact hmm.eqTrans ((mul_pair_congr q F R S hmon.eqSymm hteq.eqSymm).eqTrans
      (coeff_mul_comm q F R S _ _ pos hF))
  have he_sum : Γ ⊢[PRAAx] towerEval q F R S X N (jetMul q F R S N Q G) ≐
      coeffAdd q F
        (coeffMul q F R S (towerEval q F R S X N Q) (towerEval q F R S X N G_lo))
        (coeffMul q F R S (towerEval q F R S X N Q) (towerEval q F R S X N G_hi)) :=
    (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) hmul_split).eqTrans
      ((tower_eval_add q F R S X N _ _ pos).eqTrans (sum_congr q F he1 he2))
  exact he_sum.eqTrans ((mul_add_vec q F R S _ _ _ pos).eqSymm.eqTrans
    (mul_pair_congr q F R S (.eqRefl _)
      ((tower_eval_add q F R S X N G_lo G_hi pos).eqSymm.eqTrans
        (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) hsplit.eqSymm))))

/-- Evaluation homomorphism modulo `G` at any root `X` of `G` in the coefficient ring. -/
theorem poly_eval_mod_of_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S X N G ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerEval q F R S X N (polyMod q F R S N G d A) ≐
      towerEval q F R S X N A := by
  have pos := le_trans Common.one_le_two hq
  have sp := poly_mod_spec q F R S N G d A hq hF hR hG hA
  have hsum : Γ ⊢[PRAAx] le (monus N d + d) N :=
    le_congr (add_comm d (monus N d)) (.eqRefl N)
      (le_congr (hq_add_monus d N (le_of_lt hG.andE₁)).eqSymm (.eqRefl N) (le_refl N))
  have hmul_eval : Γ ⊢[PRAAx] towerEval q F R S X N
      (jetMul q F R S N (polyModQuot q F R S N G d A) G) ≐ coeffZero q F :=
    (poly_eval_mul_monic_right q F R S X N _ G (monus N d) d hq hF hR hG sp.andE₁ hsum).eqTrans
      ((mul_pair_congr q F R S (.eqRefl _) hroot).eqTrans (empty_product q F R S _))
  have hev : Γ ⊢[PRAAx] towerEval q F R S X N A ≐
      coeffAdd q F (coeffZero q F) (towerEval q F R S X N (polyMod q F R S N G d A)) :=
    (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) sp.andE₂.andE₂).eqTrans
      ((tower_eval_add q F R S X N _ _ pos).eqTrans (sum_congr q F hmul_eval (.eqRefl _)))
  exact (hev.eqTrans (poly_eval_zero_add q F R S X N _ hq hF hR)).eqSymm

theorem poly_eval_modMul_of_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S X N G ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerEval q F R S X N (polyModMul q F R S N G d A B) ≐
      coeffMul q F R S (towerEval q F R S X N A) (towerEval q F R S X N B) := by
  have hddN : Γ ⊢[PRAAx] le (d + d) N := le_congr (hq_two_mul d) (.eqRefl N) h2d
  refine (poly_eval_mod_of_root q F R S X N G d _ hq hF hR hG
    (poly_mul_red q F R S N _ _ (le_trans Common.one_le_two hq)) hroot).eqTrans ?_
  refine (poly_eval_mul q F R S X N _ _ d d hq hF hR hddN
    (poly_mod_trunc q F R S N G d A hq hF hR hG)
    (poly_mod_trunc q F R S N G d B hq hF hR hG)).eqTrans ?_
  exact mul_pair_congr q F R S
    (poly_eval_mod_of_root q F R S X N G d A hq hF hR hG hA hroot)
    (poly_eval_mod_of_root q F R S X N G d B hq hF hR hG hB hroot)

theorem poly_eval_modPow_of_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S X N G d A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hd : Γ ⊢[PRAAx] le one d) (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S X N G ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerEval q F R S X N (polyModPow q F R S N G d A m) ≐
      coeffPower q F R S (towerEval q F R S X N A) m := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyModPow, subst_coeffPower]
  · refine (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N)
      (poly_modPow_zero_of_one q F R S N G d A hq hF hR hG hd)).eqTrans ?_
    refine (poly_eval_unit q F R S X N hq hF hR (lt_of_le_of_lt (zero_le d) hG.andE₁)).eqTrans ?_
    exact (coeff_power_zero q F R S _).eqSymm
  · ipra_step [ih] with [pos, hq, hF, hR, hG, h2d, hA, hroot] using [subst_polyModPow, subst_coeffPower]
    ipra_scope m' sh Δ shifting [q, F, R, S, X, N, G, d, A]
    refine (tower_eval_congr q' F' R' S' (.eqRefl X') (.eqRefl N')
      (poly_modPow_succ q' F' R' S' N' G' d' A' m')).eqTrans ?_
    refine (poly_eval_modMul_of_root q' F' R' S' X' N' G' d' _ A' hq hF hR hG h2d
      (poly_red_of_trunc q' F' N' _ d' pos (poly_modPow_trunc q' F' R' S' N' G' d' A' m' hq hF hR hG))
      hA hroot).eqTrans ?_
    exact (mul_pair_congr q' F' R' S' ih (.eqRefl _)).eqTrans
      (coeff_power_succ q' F' R' S' _ m').eqSymm

/-- Canonical projection `R[X]/(P) -> R[X]/(G)` when `P = G * H`. -/
theorem poly_mod_of_mul_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P G H dP dG dH A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N P dP)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G dG)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ dH) ≐ H)
    (hdeg : Γ ⊢[PRAAx] dP ≐ dG + dH)
    (hfac : Γ ⊢[PRAAx] P ≐ jetMul q F R S N G H) :
    Γ ⊢[PRAAx] polyMod q F R S N G dG (polyMod q F R S N P dP A) ≐
      polyMod q F R S N G dG A := by
  have pos := le_trans Common.one_le_two hq
  have spP := poly_mod_spec_raw q F R S N P dP A hq hF hR hP
  let QP := polyModQuot q F R S N P dP A
  let RP := polyMod q F R S N P dP A
  have hQPH_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N QP H) (monus N dG) ≐
      jetMul q F R S N QP H := by
    have hsum : Γ ⊢[PRAAx] le (monus N dP + dH) (monus N dG) := by
      have hpN := hq_add_monus dP N (le_of_lt hP.andE₁)
      have hgN := hq_add_monus dG N (le_of_lt hG.andE₁)
      ipra_le! with [hdeg, hpN, hgN]
    exact poly_trunc_mono q F N _ (monus N dP + dH) (monus N dG) pos
      (poly_trunc_mul_succ_right q F R S N QP H (monus N dP) dH pos spP.andE₁ hH) hsum
  have hsub : Γ ⊢[PRAAx] polySub q F N (jetScale q F N one A) RP ≐
      jetMul q F R S N (jetMul q F R S N QP H) G := by
    have hmul : Γ ⊢[PRAAx] jetMul q F R S N QP P ≐
        jetMul q F R S N (jetMul q F R S N QP H) G :=
      (jet_mul_congr q F R S N (.eqRefl QP) hfac).eqTrans
        ((jet_mul_congr q F R S N (.eqRefl QP) (jet_mul_comm q F R S N G H pos hF)).eqTrans
          (jet_mul_assoc q F R S N QP H G hq hF hR).eqSymm)
    have heq := spP.andE₂.andE₂.eqTrans (jet_add_congr q F N hmul (.eqRefl RP))
    exact (poly_sub_congr q F N heq (.eqRefl RP)).eqTrans
      (poly_add_sub_cancel q F N _ RP pos (poly_mul_red q F R S N _ G pos)
        (poly_mod_red q F R S N P dP A hq hF hR hP))
  exact (poly_mod_eq_of_sub_mul q F R S N G dG (jetScale q F N one A) RP
    (jetMul q F R S N QP H) hq hF hR hG (poly_scale_one_idemp q F N A pos)
    (poly_mod_red q F R S N P dP A hq hF hR hP) hQPH_tr hsub).eqSymm.eqTrans
    (poly_mod_jetScale q F R S N G dG A pos)

theorem poly_modMul_of_mul_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P G H dP dG dH A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N P dP)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G dG)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ dH) ≐ H)
    (hdeg : Γ ⊢[PRAAx] dP ≐ dG + dH)
    (hfac : Γ ⊢[PRAAx] P ≐ jetMul q F R S N G H)
    (h2P : Γ ⊢[PRAAx] le (two * dP) N) :
    Γ ⊢[PRAAx] polyMod q F R S N G dG (polyModMul q F R S N P dP A B) ≐
      polyModMul q F R S N G dG A B := by
  have hPA : Γ ⊢[PRAAx] polyTrunc q F N (polyMod q F R S N P dP A) (dG + dH) ≐
      polyMod q F R S N P dP A :=
    (poly_trunc_congr q F N (.eqRefl _) hdeg.eqSymm).eqTrans
      (poly_mod_trunc q F R S N P dP A hq hF hR hP)
  have hPB : Γ ⊢[PRAAx] polyTrunc q F N (polyMod q F R S N P dP B) (dG + dH) ≐
      polyMod q F R S N P dP B :=
    (poly_trunc_congr q F N (.eqRefl _) hdeg.eqSymm).eqTrans
      (poly_mod_trunc q F R S N P dP B hq hF hR hP)
  have h2sum : Γ ⊢[PRAAx] le ((dG + dH) + (dG + dH)) N := by ipra_le! with [hdeg, h2P]
  refine (poly_mod_of_mul_factor q F R S N P G H dP dG dH _ hq hF hR hP hG hH hdeg hfac).eqTrans ?_
  refine (poly_mod_mul_eq_modMul q F R S N G dG
    (polyMod q F R S N P dP A) (polyMod q F R S N P dP B) dH dH hq hF hR hG hPA hPB h2sum).eqTrans ?_
  exact poly_mod_congr q F R S N G dG
    (jet_mul_congr q F R S N
      (poly_mod_of_mul_factor q F R S N P G H dP dG dH A hq hF hR hP hG hH hdeg hfac)
      (poly_mod_of_mul_factor q F R S N P G H dP dG dH B hq hF hR hP hG hH hdeg hfac))

theorem poly_modPow_of_mul_factor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P G H dP dG dH A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] polyMonic q F R S N P dP)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G dG)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ dH) ≐ H)
    (hdeg : Γ ⊢[PRAAx] dP ≐ dG + dH)
    (hfac : Γ ⊢[PRAAx] P ≐ jetMul q F R S N G H)
    (h2P : Γ ⊢[PRAAx] le (two * dP) N) :
    Γ ⊢[PRAAx] polyMod q F R S N G dG (polyModPow q F R S N P dP A m) ≐
      polyModPow q F R S N G dG A m := by
  ipra_induct m using [subst_polyMod, subst_polyModPow]
  · refine (poly_mod_congr q F R S N G dG (poly_modPow_zero q F R S N P dP A)).eqTrans ?_
    exact (poly_mod_of_mul_factor q F R S N P G H dP dG dH (jetUnit q F R S N)
      hq hF hR hP hG hH hdeg hfac).eqTrans
      (poly_modPow_zero q F R S N G dG A).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hP, hG, hH, hdeg, hfac, h2P] using [subst_polyMod, subst_polyModPow]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, P, G, H, dP, dG, dH, A]
    refine (poly_mod_congr q' F' R' S' N' G' dG' (poly_modPow_succ q' F' R' S' N' P' dP' A' m')).eqTrans ?_
    refine (poly_modMul_of_mul_factor q' F' R' S' N' P' G' H' dP' dG' dH' _ A'
      hq hF hR hP hG hH hdeg hfac h2P).eqTrans ?_
    exact (poly_modMul_mod_left q' F' R' S' N' G' dG' _ A' hq hF hR hG).eqSymm.eqTrans
      ((poly_modMul_congr q' F' R' S' N' G' dG' ih (.eqRefl A')).eqTrans
        (poly_modPow_succ q' F' R' S' N' G' dG' A' m').eqSymm)

/-! ### `jetMap` Naturality for Quotient Rings -/

theorem jet_map_polyMod_pair [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyModQuot q F R S N G d A) ≐
        polyModQuot q' F' R' S' N (jetMap φ N x G) d (jetMap φ N x A) ⋏
      jetMap φ N x (polyMod q F R S N G d A) ≐
        polyMod q' F' R' S' N (jetMap φ N x G) d (jetMap φ N x A) := by
  have pos := le_trans Common.one_le_two hq
  have pos' := le_trans Common.one_le_two hq'
  let As := jetScale q F N one A
  have hAs_tr : Γ ⊢[PRAAx] polyTrunc q F N As (d + monus N d) ≐ As :=
    (poly_trunc_congr q F N (.eqRefl As) (hq_add_monus d N (le_of_lt hG.andE₁))).eqTrans
      (poly_trunc_N_of_red q F N As pos (poly_scale_one_idemp q F N A pos))
  have hsum : Γ ⊢[PRAAx] le (d + monus N d) N :=
    le_congr (hq_add_monus d N (le_of_lt hG.andE₁)).eqSymm (.eqRefl N) (le_refl N)
  have hdiv := jet_map_polyDiv φ q F R S q' F' R' S' x N G d As (monus N d)
    hq hF hR hq' hF' hR' hφ hG hAs_tr hsum
  have hAs_map : Γ ⊢[PRAAx] jetMap φ N x As ≐ jetScale q' F' N one (jetMap φ N x A) :=
    jet_map_scale_of_hom φ q F R S q' F' R' S' x N one A hq hF hR hq' hF' hR' hφ
  have hcong := poly_div_congr q' F' R' S' N d (monus N d) (.eqRefl (jetMap φ N x G)) hAs_map
  refine .andI ?_ ?_
  · exact (jet_map_congr φ N x (poly_modQuot_jetScale q F R S N G d A pos).eqSymm).eqTrans
      (hdiv.andE₁.eqTrans (hcong.andE₁.eqTrans
        (poly_modQuot_jetScale q' F' R' S' N (jetMap φ N x G) d (jetMap φ N x A) pos')))
  · exact (jet_map_congr φ N x (poly_mod_jetScale q F R S N G d A pos).eqSymm).eqTrans
      (hdiv.andE₂.eqTrans (hcong.andE₂.eqTrans
        (poly_mod_jetScale q' F' R' S' N (jetMap φ N x G) d (jetMap φ N x A) pos')))

theorem jet_map_polyMod [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyMod q F R S N G d A) ≐
      polyMod q' F' R' S' N (jetMap φ N x G) d (jetMap φ N x A) :=
  (jet_map_polyMod_pair φ q F R S q' F' R' S' x N G d A hq hF hR hq' hF' hR' hφ hG).andE₂

theorem jet_map_polyModQuot [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N G d A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyModQuot q F R S N G d A) ≐
      polyModQuot q' F' R' S' N (jetMap φ N x G) d (jetMap φ N x A) :=
  (jet_map_polyMod_pair φ q F R S q' F' R' S' x N G d A hq hF hR hq' hF' hR' hφ hG).andE₁

theorem jet_map_polyModMul [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyModMul q F R S N G d A B) ≐
      polyModMul q' F' R' S' N (jetMap φ N x G) d (jetMap φ N x A) (jetMap φ N x B) := by
  refine (jet_map_polyMod φ q F R S q' F' R' S' x N G d _ hq hF hR hq' hF' hR' hφ hG).eqTrans ?_
  exact poly_mod_congr q' F' R' S' N (jetMap φ N x G) d
    ((jet_map_mul φ q F R S q' F' R' S' x N _ _ hφ).eqTrans
      (jet_mul_congr q' F' R' S' N
        (jet_map_polyMod φ q F R S q' F' R' S' x N G d A hq hF hR hq' hF' hR' hφ hG)
        (jet_map_polyMod φ q F R S q' F' R' S' x N G d B hq hF hR hq' hF' hR' hφ hG)))

theorem jet_map_polyModPow [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d A m : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyModPow q₁ F₁ R₁ S₁ N G d A m) ≐
      polyModPow q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x A) m := by
  ipra_induct m using [subst_jetMap, subst_polyModPow]
  · refine (jet_map_congr φ N x (poly_modPow_zero q₁ F₁ R₁ S₁ N G d A)).eqTrans ?_
    refine (jet_map_polyMod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d (jetUnit q₁ F₁ R₁ S₁ N)
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
    exact (poly_mod_congr q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
      (jet_map_unit φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ)).eqTrans
      (poly_modPow_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x A)).eqSymm
  · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using [subst_jetMap, subst_polyModPow]
    ipra_scope m' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, A]
    refine (jet_map_congr φ N' x' (poly_modPow_succ q₁' F₁' R₁' S₁' N' G' d' A' m')).eqTrans ?_
    refine (jet_map_polyModMul φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _ A'
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
    exact (poly_modMul_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' ih
      (.eqRefl (jetMap φ N' x' A'))).eqTrans
      (poly_modPow_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' (jetMap φ N' x' A') m').eqSymm


end LeanProofs.IPRA.Algebra.FiniteSeries
