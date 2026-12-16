import IPRADerivations.Algebra.FiniteSeries.PolyQuotientRing

/-!
# Formal Polynomial Derivatives and `polyModPow` Taylor Quotients

Constructive formal polynomial derivatives `polyDeriv` over `Coefficients` and
`ModularCoefficients`, together with first-order and Taylor remainder quotients for
`polyModPow` in `(R[T] / (T^N)) / (G)` over `UnitalCoefficients`, with zero
`GRH` dependencies.

## Main Definitions & Theorems
- **Section 1 (`polyDeriv`)**: `polyDeriv`, congruence, entrywise formulas, `1`-reduction,
  linearity (`zero`, `of_trunc_one`, `unit`, `const`, `add`, `scale`, `neg`, `sub`, `act`),
  monomial and truncation rules (`poly_deriv_monomial_zero`, `poly_deriv_monomial_succ`,
  `poly_deriv_monomial_high`, `poly_deriv_trunc`, `poly_deriv_trunc_pred`), Leibniz rule
  (`poly_deriv_mul_at`, `poly_deriv_mul_trunc`, `poly_deriv_mul`), power rule
  (`poly_deriv_power_trunc`, `poly_deriv_power_succ`, `poly_deriv_power`), and
  `jet_map_polyDeriv`.
- **Section 2 (`polyModPow` Taylor expansions)**: `polyModPowFirstQuot`,
  `poly_modPow_add_first`, `polyModPowTaylorQuot`, `poly_modPow_firstQuot_taylor`,
  `poly_modPow_taylor`, and `jetMap` naturality (`jet_map_polyModPowFirstQuot`,
  `jet_map_polyModPowTaylorQuot`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Arithmetic & Coefficient Helpers -/

omit [Coefficients] in
private theorem pd_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

omit [Coefficients] in
private theorem pd_mul_succ_right (a b : PTm n) :
    Γ ⊢[PRAAx] a * succ b ≐ a * b + a := by
  ipra_ring

omit [Coefficients] in
private theorem pd_zero_or_one_le (d : PTm n) :
    Γ ⊢[PRAAx] d ≐ zero ⋎ le one d := by
  ipra_cases (zero_or_succ d) as [hz, hs]
  · exact .orI₁ hz
  · exact .orI₂ (le_congr (.eqRefl one) hs.eqSymm (zero_lt_succ (pred d)))

omit [Coefficients] in
private theorem pd_le_antisymm (a b : PTm n)
    (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] a ≐ b := by
  ipra_cases (lt_or_eq_of_le h1) as [hlt, heq] with [h2]
  · exact le_lt_absurd _ h2 hlt
  · exact heq

omit [Coefficients] in
private theorem pd_succ_inj (a b : PTm n) (h : Γ ⊢[PRAAx] succ a ≐ succ b) :
    Γ ⊢[PRAAx] a ≐ b :=
  add_left_cancel
    ((by ipra_ring : Γ ⊢[PRAAx] one + a ≐ succ a).eqTrans
      (h.eqTrans (by ipra_ring : Γ ⊢[PRAAx] succ b ≐ one + b)))

omit [Coefficients] in
private theorem pd_monus_succ_one (m : PTm n) :
    Γ ⊢[PRAAx] monus (succ m) one ≐ m :=
  Common.monus_of_eq (by ipra_ring)

omit [Coefficients] in
private theorem pd_le_succ_of_monus_one_le (d i : PTm n) (h : Γ ⊢[PRAAx] le (monus d one) i) :
    Γ ⊢[PRAAx] le d (succ i) := by
  ipra_cases (zero_or_succ d) as [hz, hs] with [h]
  · exact le_congr hz.eqSymm (.eqRefl (succ i)) (zero_le (succ i))
  · have hmd := (congrMonus hs (.eqRefl one)).eqTrans (pd_monus_succ_one (pred d))
    exact le_congr hs.eqSymm (.eqRefl (succ i))
      (Common.succ_le_succ (le_congr hmd (.eqRefl i) h))

omit [Coefficients] in
private theorem pd_succ_monus_of_le (t i : PTm n) (hti : Γ ⊢[PRAAx] le t i) :
    Γ ⊢[PRAAx] monus (succ i) t ≐ succ (monus i t) := by
  have hm := pd_add_monus t i hti
  have heq : Γ ⊢[PRAAx] succ i ≐ t + succ (monus i t) :=
    (congrSucc hm.eqSymm).eqTrans (by ipra_ring)
  exact Common.monus_of_eq heq

omit [Coefficients] in
private theorem pd_le_succ_add_of_le_succ_succ (a b i : PTm n)
    (h : Γ ⊢[PRAAx] le (succ (succ a) + succ b) (succ (succ i))) :
    Γ ⊢[PRAAx] le (succ (a + b)) i := by
  have h1 : Γ ⊢[PRAAx] succ (succ (succ (a + b))) ≐ succ (succ a) + succ b := by ipra_ring
  have h2 : Γ ⊢[PRAAx] le (succ (succ (succ (a + b)))) (succ (succ i)) :=
    le_congr h1.eqSymm (.eqRefl _) h
  exact Common.le_of_lt_succ (Common.le_of_lt_succ h2)

omit [Coefficients] in
private theorem pd_lt_succ_of_lt_monus_one (i N : PTm n) (h : Γ ⊢[PRAAx] lt i (monus N one)) :
    Γ ⊢[PRAAx] lt (succ i) N := by
  ipra_cases (zero_or_succ N) as [hz, hs] with [h]
  · have hm0 : ((N ≐ zero) :: Γ) ⊢[PRAAx] monus zero one ≐ zero :=
      pd_le_antisymm (monus zero one) zero (Common.monus_le_self zero one) (zero_le (monus zero one))
    have h0 := lt_congr (.eqRefl i) ((congrMonus hz (.eqRefl one)).eqTrans hm0) h
    exact le_lt_absurd _ (zero_le i) h0
  · have hN1 := (congrMonus hs (.eqRefl one)).eqTrans (pd_monus_succ_one (pred N))
    have hlt := lt_congr (.eqRefl i) hN1 h
    exact lt_congr (.eqRefl (succ i)) hs.eqSymm (Common.succ_le_succ hlt)

omit [Coefficients] in
private theorem pd_lt_monus_one_of_lt_succ (i N : PTm n) (h : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] lt i (monus N one) := by
  ipra_cases (zero_or_succ N) as [hz, hs] with [h]
  · exact le_lt_absurd _ (zero_le (succ i)) (lt_congr (.eqRefl (succ i)) hz h)
  · have hle := Common.le_of_lt_succ (lt_congr (.eqRefl (succ i)) hs h)
    have hN1 := (congrMonus hs (.eqRefl one)).eqTrans (pd_monus_succ_one (pred N))
    exact lt_congr (.eqRefl i) hN1.eqSymm hle

private theorem pd_jet_scale_zero_scalar [ModularCoefficients] (q F N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N zero A ≐ jetZero q F N := by
  refine poly_eq_of_entries q F N _ _ (poly_scale_red q F N zero A hq) (poly_zero_red q F N) ?_
  ipra_enter [hi] with [hq] using [subst_jetScale, subst_jetZero]
  ipra_scope i sh Δ shifting [q, F, N, A]
  exact (jet_scale_at q' F' N' zero A' i hi).eqTrans
    ((coeff_scale_zero q' F' (entry A' i) hq).eqTrans (jet_zero_at q' F' N' i hi).eqSymm)

private theorem pd_jet_scale_zero_poly [ModularCoefficients] (q F N c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N c (jetZero q F N) ≐ jetZero q F N := by
  refine poly_eq_of_entries q F N _ _ (poly_scale_red q F N c _ hq) (poly_zero_red q F N) ?_
  ipra_enter [hi] with [hq] using [subst_jetScale, subst_jetZero]
  ipra_scope i sh Δ shifting [q, F, N, c]
  exact (jet_scale_at q' F' N' c' (jetZero q' F' N') i hi).eqTrans
    ((scalar_right_congr q' F' c' (jet_zero_at q' F' N' i hi)).eqTrans
      ((scalar_zero_vec q' F' c').eqTrans (jet_zero_at q' F' N' i hi).eqSymm))

private theorem pd_jet_add_scale_succ [ModularCoefficients] (q F N k A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] jetAdd q F N (jetScale q F N k A) A ≐ jetScale q F N (succ k) A :=
  (jet_add_congr q F N (.eqRefl _) hA.eqSymm).eqTrans
    ((jet_scale_add q F N k one A hq).eqSymm.eqTrans
      (jet_scale_congr q F N (by ipra_ring : Γ ⊢[PRAAx] k + one ≐ succ k) (.eqRefl A)))

private theorem pd_jet_add_interchange (q F N A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetAdd q F N A B) (jetAdd q F N C D) ≐
      jetAdd q F N (jetAdd q F N A C) (jetAdd q F N B D) :=
  (jet_add_assoc q F N A B (jetAdd q F N C D) hq).eqTrans
    ((jet_add_congr q F N (.eqRefl A)
      ((jet_add_assoc q F N B C D hq).eqSymm.eqTrans
        ((jet_add_congr q F N (jet_add_comm q F N B C) (.eqRefl D)).eqTrans
          (jet_add_assoc q F N C B D hq)))).eqTrans
      (jet_add_assoc q F N A C (jetAdd q F N B D) hq).eqSymm)

private theorem pd_poly_trunc_add_eq [ModularCoefficients] (q F N A B d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetAdd q F N A B) d ≐
      jetAdd q F N (polyTrunc q F N A d) (polyTrunc q F N B d) := by
  refine poly_eq_of_entries q F N _ _
    (poly_trunc_red q F N _ d hq)
    (poly_add_red q F N _ _ hq (poly_trunc_red q F N A d hq) (poly_trunc_red q F N B d hq)) ?_
  ipra_enter [hi] with [hq] using [subst_polyTrunc, subst_jetAdd]
  ipra_scope i sh Δ shifting [q, F, N, A, B, d]
  ipra_cases (lt_or_le i d') as [hlo, hhi] with [hq, hi]
  · refine (poly_trunc_low q' F' N' (jetAdd q' F' N' A' B') d' i hi hlo).eqTrans ?_
    refine (scalar_right_congr q' F' one (jet_add_at q' F' N' A' B' i hi)).eqTrans ?_
    refine (scalar_sum_vec q' F' one (entry A' i) (entry B' i) hq).eqTrans ?_
    exact (sum_congr q' F'
      (poly_trunc_low q' F' N' A' d' i hi hlo).eqSymm
      (poly_trunc_low q' F' N' B' d' i hi hlo).eqSymm).eqTrans
      (jet_add_at q' F' N' _ _ i hi).eqSymm
  · exact (poly_trunc_high q' F' N' _ d' i hq hi hhi).eqTrans
      ((empty_add_empty q' F').eqSymm.eqTrans
        ((sum_congr q' F'
          (poly_trunc_high q' F' N' A' d' i hq hi hhi).eqSymm
          (poly_trunc_high q' F' N' B' d' i hq hi hhi).eqSymm).eqTrans
          (jet_add_at q' F' N' _ _ i hi).eqSymm))

private theorem pd_poly_trunc_mul_trunc_left [ModularCoefficients]
    (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (_hF : Γ ⊢[PRAAx] le one F) (hm : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N A B) m ≐
      polyTrunc q F N (jetMul q F R S N (polyTrunc q F N A m) B) m := by
  refine poly_eq_of_entries q F N _ _
    (poly_trunc_red q F N _ m hq) (poly_trunc_red q F N _ m hq) ?_
  ipra_enter [hi] with [hq, hm] using [subst_polyTrunc, subst_jetMul]
  ipra_scope i sh Δ shifting [q, F, R, S, N, A, B, m]
  ipra_cases (lt_or_le i m') as [hlo, hhi] with [hq, hm, hi]
  · refine (poly_trunc_low q' F' N' _ m' i hi hlo).eqTrans ?_
    refine Prf.eqTrans ?_ (poly_trunc_low q' F' N' _ m' i hi hlo).eqSymm
    refine scalar_right_congr q' F' one ?_
    refine (jet_mul_at q' F' R' S' N' A' B' i hi).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_mul_at q' F' R' S' N' (polyTrunc q' F' N' A' m') B' i hi).eqSymm
    unfold cauchy
    refine fold_congr (crossBody jetEntry jetEntry) (crossBody jetEntry jetEntry) q' F' (succ i) _ _ ?_
    ipra_enter [ht] with [hq, hm, hi, hlo] using [subst_crossData, subst_polyTrunc]
    ipra_scope t sh1 Δ1 shifting [q', F', R', S', N', A', B', m', i]
    have htm : _ ⊢[PRAAx] lt t m'' := lt_of_le_of_lt (Common.le_of_lt_succ ht) hlo
    have htN : _ ⊢[PRAAx] lt t N'' := lt_of_lt_of_le htm hm
    refine (cross_at jetEntry jetEntry q'' F'' R'' S'' A'' B'' i' t).eqTrans ?_
    refine Prf.eqTrans ?_ (cross_at jetEntry jetEntry q'' F'' R'' S''
      (polyTrunc q'' F'' N'' A'' m'') B'' i' t).eqSymm
    have heA : _ ⊢[PRAAx] coeffMul q'' F'' R'' S'' (entry A'' t) (entry B'' (monus i' t)) ≐
        coeffMul q'' F'' R'' S'' (coeffScale q'' F'' one (entry A'' t)) (entry B'' (monus i' t)) :=
      (one_product q'' F'' R'' S'' (entry A'' t) (entry B'' (monus i' t)) hq).eqSymm.eqTrans
        (coeff_scalar_left q'' F'' R'' S'' one (entry A'' t) (entry B'' (monus i' t)) hq).eqSymm
    exact (mul_pair_congr q'' F'' R'' S'' (jet_entry A'' t) (jet_entry B'' (monus i' t))).eqTrans
      (heA.eqTrans (mul_pair_congr q'' F'' R'' S''
        ((poly_trunc_low q'' F'' N'' A'' m'' t htN htm).eqSymm.eqTrans (jet_entry _ t).eqSymm)
        (jet_entry B'' (monus i' t)).eqSymm))
  · exact (poly_trunc_high q' F' N' _ m' i hq hi hhi).eqTrans
      (poly_trunc_high q' F' N' _ m' i hq hi hhi).eqSymm

/-! ## Section 1: Formal Polynomial Derivative (`polyDeriv`) -/

/-- Packed parameter tuple `((q, F), (N, A))` for `polyDeriv`. -/
def polyDerivData (q F N A : PTm n) : PTm n :=
  pairT (pairT q F) (pairT N A)
omit [Coefficients] in
ipra_subst polyDerivData

/-- Closed `PTm 2` body for `polyDeriv`: `var 0` is degree `i`, `var 1` is `polyDerivData`. -/
def polyDerivBody : PTm 2 :=
  let qF := fstT (var 1)
  let nA := sndT (var 1)
  coeffScale (fstT qF) (sndT qF)
    (sg (monus (fstT nA) (succ (var 0))) * succ (var 0))
    (entry (sndT nA) (succ (var 0)))

theorem poly_deriv_body (q F N A i : PTm n) :
    Γ ⊢[PRAAx] inst2 polyDerivBody i (polyDerivData q F N A) ≐
      coeffScale q F (sg (monus N (succ i)) * succ i) (entry A (succ i)) := by
  ipra_eval [polyDerivBody, polyDerivData, subst_coeffScale, subst_entry]

/-- Formal polynomial derivative `A'` in `R[T]/(T^N)`. -/
def polyDeriv (q F N A : PTm n) : PTm n :=
  sequence polyDerivBody N (polyDerivData q F N A)
omit [Coefficients] in
ipra_subst polyDeriv [subst_sequence, subst_polyDerivData]

theorem poly_deriv_congr (q F N : PTm n) {A₁ A₂ : PTm n}
    (hA : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] polyDeriv q F N A₁ ≐ polyDeriv q F N A₂ := by
  ipra_congr (polyDeriv (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q, .eqRefl F, .eqRefl N, hA]

theorem poly_deriv_at_raw (q F N A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (polyDeriv q F N A) i ≐
      coeffScale q F (sg (monus N (succ i)) * succ i) (entry A (succ i)) :=
  (sequence_decode polyDerivBody hi).eqTrans (poly_deriv_body q F N A i)

theorem poly_deriv_at (q F N A i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hs : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] entry (polyDeriv q F N A) i ≐ coeffScale q F (succ i) (entry A (succ i)) := by
  have hsg : Γ ⊢[PRAAx] sg (monus N (succ i)) ≐ one := sg_lt hs
  have hm : Γ ⊢[PRAAx] sg (monus N (succ i)) * succ i ≐ succ i :=
    (congrMul hsg (.eqRefl (succ i))).eqTrans (by ipra_ring)
  exact (poly_deriv_at_raw q F N A i hi).eqTrans
    (coeff_scale_congr_scalar q F (entry A (succ i)) hm)

theorem poly_deriv_at_top [ModularCoefficients] (q F N A i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hs : Γ ⊢[PRAAx] le N (succ i)) :
    Γ ⊢[PRAAx] entry (polyDeriv q F N A) i ≐ coeffZero q F := by
  have hsg : Γ ⊢[PRAAx] sg (monus N (succ i)) ≐ zero := sg_le hs
  have hm : Γ ⊢[PRAAx] sg (monus N (succ i)) * succ i ≐ zero :=
    (congrMul hsg (.eqRefl (succ i))).eqTrans (by ipra_ring)
  exact (poly_deriv_at_raw q F N A i hi).eqTrans
    ((coeff_scale_congr_scalar q F (entry A (succ i)) hm).eqTrans
      (coeff_scale_zero q F (entry A (succ i)) hq))

theorem poly_deriv_red (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (polyDeriv q F N A) ≐ polyDeriv q F N A := by
  refine sequence_congr_bounded jetScaleBody polyDerivBody _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetScaleData, subst_polyDeriv, subst_polyDerivData]
  ipra_scope i sh Δ shifting [q, F, N, A]
  exact (jet_scale_body q' F' one (polyDeriv q' F' N' A') i).eqTrans
    ((scalar_right_congr q' F' one (poly_deriv_at_raw q' F' N' A' i hi)).eqTrans
      ((coeff_scale_one_scale q' F' _ (entry A' (succ i)) hq).eqTrans
        (poly_deriv_body q' F' N' A' i).eqSymm))

theorem poly_deriv_trunc_N [ModularCoefficients] (q F N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyDeriv q F N A) N ≐ polyDeriv q F N A :=
  poly_trunc_N_of_red q F N (polyDeriv q F N A) hq (poly_deriv_red q F N A hq)

theorem poly_deriv_zero [ModularCoefficients] (q F N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyDeriv q F N (jetZero q F N) ≐ jetZero q F N := by
  refine poly_eq_of_entries q F N _ _ (poly_deriv_red q F N _ hq) (poly_zero_red q F N) ?_
  ipra_enter [hi] with [hq] using [subst_polyDeriv, subst_jetZero, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, N]
  ipra_cases (lt_or_le (succ i) N') as [hlo, hhi] with [hq, hi]
  · exact (poly_deriv_at q' F' N' (jetZero q' F' N') i hi hlo).eqTrans
      ((scalar_right_congr q' F' (succ i) (jet_zero_at q' F' N' (succ i) hlo)).eqTrans
        ((scalar_zero_vec q' F' (succ i)).eqTrans (jet_zero_at q' F' N' i hi).eqSymm))
  · exact (poly_deriv_at_top q' F' N' (jetZero q' F' N') i hq hi hhi).eqTrans
      (jet_zero_at q' F' N' i hi).eqSymm

theorem poly_deriv_of_trunc_one [ModularCoefficients] (q F N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A one ≐ A) :
    Γ ⊢[PRAAx] polyDeriv q F N A ≐ jetZero q F N := by
  refine poly_eq_of_entries q F N _ _ (poly_deriv_red q F N A hq) (poly_zero_red q F N) ?_
  ipra_enter [hi] with [hq, hA] using [subst_polyDeriv, subst_jetZero, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, N, A]
  ipra_cases (lt_or_le (succ i) N') as [hlo, hhi] with [hq, hA, hi]
  · have h0 := poly_entry_zero_of_trunc q' F' N' A' one (succ i) hq hA hlo
      (Common.succ_le_succ (zero_le i))
    exact (poly_deriv_at q' F' N' A' i hi hlo).eqTrans
      ((scalar_right_congr q' F' (succ i) h0).eqTrans
        ((scalar_zero_vec q' F' (succ i)).eqTrans (jet_zero_at q' F' N' i hi).eqSymm))
  · exact (poly_deriv_at_top q' F' N' A' i hq hi hhi).eqTrans
      (jet_zero_at q' F' N' i hi).eqSymm

theorem poly_deriv_const [ModularCoefficients] (q F N X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] coeffScale q F one X ≐ X) :
    Γ ⊢[PRAAx] polyDeriv q F N (jetConst q F N X) ≐ jetZero q F N :=
  poly_deriv_of_trunc_one q F N (jetConst q F N X) hq (poly_trunc_const q F N X one hq hX (le_refl one))

theorem poly_deriv_unit [ModularCoefficients] [UnitalCoefficients] (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] polyDeriv q F N (jetUnit q F R S N) ≐ jetZero q F N :=
  poly_deriv_of_trunc_one q F N (jetUnit q F R S N) (le_trans Common.one_le_two hq)
    (poly_trunc_unit q F R S N one hq hF hR (le_refl one))

theorem poly_deriv_add [ModularCoefficients] (q F N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyDeriv q F N (jetAdd q F N A B) ≐
      jetAdd q F N (polyDeriv q F N A) (polyDeriv q F N B) := by
  refine poly_eq_of_entries q F N _ _ (poly_deriv_red q F N _ hq)
    (poly_add_red q F N _ _ hq (poly_deriv_red q F N A hq) (poly_deriv_red q F N B hq)) ?_
  ipra_enter [hi] with [hq] using [subst_polyDeriv, subst_jetAdd]
  ipra_scope i sh Δ shifting [q, F, N, A, B]
  ipra_cases (lt_or_le (succ i) N') as [hlo, hhi] with [hq, hi]
  · refine (poly_deriv_at q' F' N' _ i hi hlo).eqTrans ?_
    refine (scalar_right_congr q' F' (succ i) (jet_add_at q' F' N' A' B' (succ i) hlo)).eqTrans ?_
    refine (scalar_sum_vec q' F' (succ i) (entry A' (succ i)) (entry B' (succ i)) hq).eqTrans ?_
    exact (sum_congr q' F' (poly_deriv_at q' F' N' A' i hi hlo).eqSymm
      (poly_deriv_at q' F' N' B' i hi hlo).eqSymm).eqTrans
      (jet_add_at q' F' N' (polyDeriv q' F' N' A') (polyDeriv q' F' N' B') i hi).eqSymm
  · refine (poly_deriv_at_top q' F' N' _ i hq hi hhi).eqTrans ?_
    exact (empty_add_empty q' F').eqSymm.eqTrans
      ((sum_congr q' F'
        (poly_deriv_at_top q' F' N' A' i hq hi hhi).eqSymm
        (poly_deriv_at_top q' F' N' B' i hq hi hhi).eqSymm).eqTrans
        (jet_add_at q' F' N' (polyDeriv q' F' N' A') (polyDeriv q' F' N' B') i hi).eqSymm)

theorem poly_deriv_scale [ModularCoefficients] (q F N c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyDeriv q F N (jetScale q F N c A) ≐
      jetScale q F N c (polyDeriv q F N A) := by
  refine poly_eq_of_entries q F N _ _ (poly_deriv_red q F N _ hq)
    (poly_scale_red q F N c _ hq) ?_
  ipra_enter [hi] with [hq] using [subst_polyDeriv, subst_jetScale]
  ipra_scope i sh Δ shifting [q, F, N, c, A]
  ipra_cases (lt_or_le (succ i) N') as [hlo, hhi] with [hq, hi]
  · refine (poly_deriv_at q' F' N' _ i hi hlo).eqTrans ?_
    refine (scalar_right_congr q' F' (succ i) (jet_scale_at q' F' N' c' A' (succ i) hlo)).eqTrans ?_
    refine (scale_mul q' F' (succ i) c' (entry A' (succ i)) hq).eqTrans ?_
    refine (coeff_scale_congr_scalar q' F' (entry A' (succ i))
      (by ipra_ring : _ ⊢[PRAAx] succ i * c' ≐ c' * succ i)).eqTrans ?_
    refine (scale_mul q' F' c' (succ i) (entry A' (succ i)) hq).eqSymm.eqTrans ?_
    exact (scalar_right_congr q' F' c' (poly_deriv_at q' F' N' A' i hi hlo).eqSymm).eqTrans
      (jet_scale_at q' F' N' c' (polyDeriv q' F' N' A') i hi).eqSymm
  · refine (poly_deriv_at_top q' F' N' _ i hq hi hhi).eqTrans ?_
    exact (scalar_zero_vec q' F' c').eqSymm.eqTrans
      ((scalar_right_congr q' F' c' (poly_deriv_at_top q' F' N' A' i hq hi hhi).eqSymm).eqTrans
        (jet_scale_at q' F' N' c' (polyDeriv q' F' N' A') i hi).eqSymm)

theorem poly_deriv_neg [ModularCoefficients] (q F N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] polyDeriv q F N (polyNeg q F N A) ≐
      polyNeg q F N (polyDeriv q F N A) := by
  have hsum : Γ ⊢[PRAAx] jetAdd q F N (polyDeriv q F N (polyNeg q F N A))
      (polyDeriv q F N A) ≐ jetZero q F N :=
    (poly_deriv_add q F N (polyNeg q F N A) A hq).eqSymm.eqTrans
      ((poly_deriv_congr q F N
        ((jet_add_comm q F N (polyNeg q F N A) A).eqTrans (poly_add_neg q F N A hq hA))).eqTrans
        (poly_deriv_zero q F N hq))
  exact (poly_eq_sub_of_add_eq q F N (polyDeriv q F N (polyNeg q F N A)) (polyDeriv q F N A)
    (jetZero q F N) hq (poly_deriv_red q F N _ hq) (poly_deriv_red q F N A hq) hsum).eqTrans
    (poly_zero_sub q F N (polyDeriv q F N A) hq)

theorem poly_deriv_sub [ModularCoefficients] (q F N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] polyDeriv q F N (polySub q F N A B) ≐
      polySub q F N (polyDeriv q F N A) (polyDeriv q F N B) :=
  (poly_deriv_add q F N A (polyNeg q F N B) hq).eqTrans
    (jet_add_congr q F N (.eqRefl (polyDeriv q F N A)) (poly_deriv_neg q F N B hq hB))

theorem poly_deriv_act [ModularCoefficients] (q F R S N z A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] polyDeriv q F N (jetAct q F R S N z A) ≐
      jetAct q F R S N z (polyDeriv q F N A) := by
  refine poly_eq_of_entries q F N _ _ (poly_deriv_red q F N _ hq) (poly_act_red q F R S N z _ hq) ?_
  ipra_enter [hi] with [hq, hF] using [subst_polyDeriv, subst_jetAct]
  ipra_scope i sh Δ shifting [q, F, R, S, N, z, A]
  ipra_cases (lt_or_le (succ i) N') as [hlo, hhi] with [hq, hF, hi]
  · refine (poly_deriv_at q' F' N' _ i hi hlo).eqTrans ?_
    refine (scalar_right_congr q' F' (succ i)
      (jet_act_at q' F' R' S' N' z' A' (succ i) hlo)).eqTrans ?_
    refine (coeff_scalar_right q' F' R' S' (succ i) z' (entry A' (succ i)) hq hF).eqSymm.eqTrans ?_
    exact (mul_pair_congr q' F' R' S' (.eqRefl z')
      (poly_deriv_at q' F' N' A' i hi hlo).eqSymm).eqTrans
      (jet_act_at q' F' R' S' N' z' (polyDeriv q' F' N' A') i hi).eqSymm
  · refine (poly_deriv_at_top q' F' N' _ i hq hi hhi).eqTrans ?_
    exact (empty_product q' F' R' S' z').eqSymm.eqTrans
      ((mul_pair_congr q' F' R' S' (.eqRefl z')
        (poly_deriv_at_top q' F' N' A' i hq hi hhi).eqSymm).eqTrans
        (jet_act_at q' F' R' S' N' z' (polyDeriv q' F' N' A') i hi).eqSymm)

theorem poly_deriv_monomial_zero [ModularCoefficients] (q F N c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyDeriv q F N (polyMonomial q F N zero c) ≐ jetZero q F N := by
  refine poly_deriv_of_trunc_one q F N (polyMonomial q F N zero c) hq ?_
  refine poly_trunc_of_red_deg q F N _ one hq (poly_monomial_red q F N zero c hq) ?_
  unfold polyDegLt
  ipra_enter [hi, h1] with [hq] using [subst_polyMonomial, subst_coeffZero]
  ipra_scope i sh Δ shifting [q, F, N, c]
  have hlt := lt_congr (.eqRefl zero) (Common.pos_of_one_le h1).eqSymm (zero_lt_succ (pred i))
  have hne := Order.ne_symm (Common.ne_of_lt hlt)
  exact poly_monomial_miss q' F' N' zero c' i hq hi hne

theorem poly_deriv_monomial_high [ModularCoefficients] (q F N k c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le N k) :
    Γ ⊢[PRAAx] polyDeriv q F N (polyMonomial q F N k c) ≐ jetZero q F N := by
  have hz : Γ ⊢[PRAAx] polyMonomial q F N k c ≐ jetZero q F N := by
    refine poly_eq_of_entries q F N _ _ (poly_monomial_red q F N k c hq) (poly_zero_red q F N) ?_
    ipra_enter [hi] with [hq, hk] using [subst_polyMonomial, subst_jetZero]
    ipra_scope i sh Δ shifting [q, F, N, k, c]
    exact (poly_monomial_miss q' F' N' k' c' i hq hi
      (Common.ne_of_lt (lt_of_lt_of_le hi hk))).eqTrans (jet_zero_at q' F' N' i hi).eqSymm
  exact (poly_deriv_congr q F N hz).eqTrans (poly_deriv_zero q F N hq)

theorem poly_deriv_monomial_succ [ModularCoefficients] (q F N k c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] lt (succ k) N) :
    Γ ⊢[PRAAx] polyDeriv q F N (polyMonomial q F N (succ k) c) ≐
      polyMonomial q F N k (coeffScale q F (succ k) c) := by
  refine poly_eq_of_entries q F N _ _ (poly_deriv_red q F N _ hq)
    (poly_monomial_red q F N k _ hq) ?_
  ipra_enter [hi] with [hq, hk] using [subst_polyDeriv, subst_polyMonomial, subst_coeffScale]
  ipra_scope i sh Δ shifting [q, F, N, k, c]
  ipra_cases (eq_or_ne i k') as [heq, hne] with [hq, hk, hi]
  · have hsi : _ ⊢[PRAAx] lt (succ i) N' := lt_congr (congrSucc heq.eqSymm) (.eqRefl N') hk
    have hkN := lt_of_lt_of_le (Common.lt_succ_of_le (le_refl k')) (le_of_lt hk)
    have hmon : _ ⊢[PRAAx] entry (polyMonomial q' F' N' (succ k') c') (succ i) ≐
        coeffScale q' F' one c' :=
      (entry_congr (.eqRefl _) (congrSucc heq)).eqTrans (poly_monomial_hit q' F' N' (succ k') c' hk)
    refine (poly_deriv_at q' F' N' _ i hi hsi).eqTrans ?_
    refine (scalar_right_congr q' F' (succ i) hmon).eqTrans ?_
    refine (scale_mul q' F' (succ i) one c' hq).eqTrans ?_
    refine (coeff_scale_congr_scalar q' F' c'
      ((by ipra_ring : _ ⊢[PRAAx] succ i * one ≐ succ i).eqTrans (congrSucc heq))).eqTrans ?_
    refine (coeff_scale_one_scale q' F' (succ k') c' hq).eqSymm.eqTrans ?_
    exact ((entry_congr (.eqRefl (polyMonomial q' F' N' k' (coeffScale q' F' (succ k') c'))) heq).eqTrans
      (poly_monomial_hit q' F' N' k' (coeffScale q' F' (succ k') c') hkN)).eqSymm
  · have hm : _ ⊢[PRAAx] entry (polyMonomial q' F' N' k' (coeffScale q' F' (succ k') c')) i ≐
        coeffZero q' F' :=
      poly_monomial_miss q' F' N' k' (coeffScale q' F' (succ k') c') i hq hi hne
    ipra_cases (lt_or_le (succ i) N') as [hlo, hhi] with [hq, hi, hne, hm]
    · have hne_s : _ ⊢[PRAAx] neg (succ i ≐ succ k') :=
        .impI (.impE hne.wk (pd_succ_inj i k' Prf.hyp0))
      exact (poly_deriv_at q' F' N' _ i hi hlo).eqTrans
        ((scalar_right_congr q' F' (succ i)
          (poly_monomial_miss q' F' N' (succ k') c' (succ i) hq hlo hne_s)).eqTrans
          ((scalar_zero_vec q' F' (succ i)).eqTrans hm.eqSymm))
    · exact (poly_deriv_at_top q' F' N' _ i hq hi hhi).eqTrans hm.eqSymm

theorem poly_deriv_trunc [ModularCoefficients] (q F N A d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyDeriv q F N (polyTrunc q F N A d) ≐
      polyTrunc q F N (polyDeriv q F N A) (monus d one) := by
  refine poly_eq_of_entries q F N _ _ (poly_deriv_red q F N _ hq)
    (poly_trunc_red q F N _ (monus d one) hq) ?_
  ipra_enter [hi] with [hq] using [subst_polyDeriv, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, N, A, d]
  have hd_red := poly_deriv_red q' F' N' A' hq
  ipra_cases (lt_or_le (succ i) N') as [hlo, hhi] with [hq, hi, hd_red]
  · ipra_cases (lt_or_le i (monus d' one)) as [hlo_d, hhi_d] with [hq, hi, hlo, hd_red]
    · have hsi_d := pd_lt_succ_of_lt_monus_one i d' hlo_d
      refine (poly_deriv_at q' F' N' _ i hi hlo).eqTrans ?_
      refine (scalar_right_congr q' F' (succ i)
        (poly_trunc_low q' F' N' A' d' (succ i) hlo hsi_d)).eqTrans ?_
      refine (scale_mul q' F' (succ i) one (entry A' (succ i)) hq).eqTrans ?_
      refine (coeff_scale_congr_scalar q' F' (entry A' (succ i))
        (by ipra_ring : _ ⊢[PRAAx] succ i * one ≐ succ i)).eqTrans ?_
      refine (poly_deriv_at q' F' N' A' i hi hlo).eqSymm.eqTrans ?_
      exact (polyRed_at q' F' N' (polyDeriv q' F' N' A') i hd_red hi).eqSymm.eqTrans
        (poly_trunc_low q' F' N' (polyDeriv q' F' N' A') (monus d' one) i hi hlo_d).eqSymm
    · have hsi_d := pd_le_succ_of_monus_one_le d' i hhi_d
      refine (poly_deriv_at q' F' N' _ i hi hlo).eqTrans ?_
      refine (scalar_right_congr q' F' (succ i)
        (poly_trunc_high q' F' N' A' d' (succ i) hq hlo hsi_d)).eqTrans ?_
      exact (scalar_zero_vec q' F' (succ i)).eqTrans
        (poly_trunc_high q' F' N' (polyDeriv q' F' N' A') (monus d' one) i hq hi hhi_d).eqSymm
  · refine (poly_deriv_at_top q' F' N' _ i hq hi hhi).eqTrans ?_
    ipra_cases (lt_or_le i (monus d' one)) as [hlo_d, hhi_d] with [hq, hi, hhi, hd_red]
    · exact (poly_deriv_at_top q' F' N' A' i hq hi hhi).eqSymm.eqTrans
        ((polyRed_at q' F' N' (polyDeriv q' F' N' A') i hd_red hi).eqSymm.eqTrans
          (poly_trunc_low q' F' N' (polyDeriv q' F' N' A') (monus d' one) i hi hlo_d).eqSymm)
    · exact (poly_trunc_high q' F' N' (polyDeriv q' F' N' A') (monus d' one) i hq hi hhi_d).eqSymm

theorem poly_deriv_trunc_pred [ModularCoefficients] (q F N A d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A d ≐ A) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyDeriv q F N A) (monus d one) ≐ polyDeriv q F N A :=
  (poly_deriv_trunc q F N A d hq).eqSymm.eqTrans (poly_deriv_congr q F N hA)

/-! ### Leibniz Rule (`poly_deriv_mul_at`, `poly_deriv_mul_trunc`, `poly_deriv_mul`) -/

private def pdDerivMulData (q F R S A B m : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT A B) m)
omit [Coefficients] in
ipra_subst pdDerivMulData

private def pdDerivMulScaledBody : PTm 2 :=
  let u := fstT (var 1)
  let qF := fstT u
  let rs := sndT u
  let v := sndT (var 1)
  let AB := fstT v
  let m := sndT v
  coeffScale (fstT qF) (sndT qF) m
    (coeffMul (fstT qF) (sndT qF) (fstT rs) (sndT rs)
      (entry (fstT AB) (var 0)) (entry (sndT AB) (monus m (var 0))))

private def pdDerivMulLeftBody : PTm 2 :=
  let u := fstT (var 1)
  let qF := fstT u
  let rs := sndT u
  let v := sndT (var 1)
  let AB := fstT v
  let m := sndT v
  coeffMul (fstT qF) (sndT qF) (fstT rs) (sndT rs)
    (coeffScale (fstT qF) (sndT qF) (var 0) (entry (fstT AB) (var 0)))
    (entry (sndT AB) (monus m (var 0)))

private def pdDerivMulRightBody : PTm 2 :=
  let u := fstT (var 1)
  let qF := fstT u
  let rs := sndT u
  let v := sndT (var 1)
  let AB := fstT v
  let m := sndT v
  coeffMul (fstT qF) (sndT qF) (fstT rs) (sndT rs)
    (entry (fstT AB) (var 0))
    (coeffScale (fstT qF) (sndT qF) (monus m (var 0)) (entry (sndT AB) (monus m (var 0))))

private theorem pd_deriv_mul_scaled_at (q F R S A B m t : PTm n) :
    Γ ⊢[PRAAx] inst2 pdDerivMulScaledBody t (pdDerivMulData q F R S A B m) ≐
      coeffScale q F m (coeffMul q F R S (entry A t) (entry B (monus m t))) := by
  ipra_eval [pdDerivMulScaledBody, pdDerivMulData, subst_coeffScale, subst_coeffMul, subst_entry]

private theorem pd_deriv_mul_left_at (q F R S A B m t : PTm n) :
    Γ ⊢[PRAAx] inst2 pdDerivMulLeftBody t (pdDerivMulData q F R S A B m) ≐
      coeffMul q F R S (coeffScale q F t (entry A t)) (entry B (monus m t)) := by
  ipra_eval [pdDerivMulLeftBody, pdDerivMulData, subst_coeffScale, subst_coeffMul, subst_entry]

private theorem pd_deriv_mul_right_at (q F R S A B m t : PTm n) :
    Γ ⊢[PRAAx] inst2 pdDerivMulRightBody t (pdDerivMulData q F R S A B m) ≐
      coeffMul q F R S (entry A t) (coeffScale q F (monus m t) (entry B (monus m t))) := by
  ipra_eval [pdDerivMulRightBody, pdDerivMulData, subst_coeffScale, subst_coeffMul, subst_entry]

private theorem pd_fold_shift_zero_bounded (b b' : PTm 2) (q F d d' k : PTm n)
    (hb0 : Γ ⊢[PRAAx] inst2 b zero d ≐ coeffZero q F)
    (hstep : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 b (succ (var 0)) (Syn.shift d) ≐ inst2 b' (var 0) (Syn.shift d'))) :
    Γ ⊢[PRAAx] coeffSum b q F (succ k) d ≐ coeffSum b' q F k d' := by
  ipra_induct_upto k using [subst_coeffSum]
  · exact (coeff_sum_succ b q F zero d).eqTrans
      ((sum_congr q F (coeff_sum_zero b q F d) hb0).eqTrans
        ((empty_add_empty q F).eqTrans (coeff_sum_zero b' q F d').eqSymm))
  · ipra_step [ih, hm] using [subst_coeffSum]
    exact (coeff_sum_succ b _ _ _ _).eqTrans
      ((sum_congr _ _ ih (hstep.allOpen.wk2.impE hm)).eqTrans
        (coeff_sum_succ b' _ _ _ _).eqSymm)

theorem poly_deriv_mul_at [ModularCoefficients] (q F R S N A B i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hsi : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] entry (polyDeriv q F N (jetMul q F R S N A B)) i ≐
      entry (jetAdd q F N
        (jetMul q F R S N (polyDeriv q F N A) B)
        (jetMul q F R S N A (polyDeriv q F N B))) i := by
  have hi : Γ ⊢[PRAAx] lt i N := lt_of_lt_of_le (Common.lt_succ_of_le (le_refl i)) (le_of_lt hsi)
  have hL0 := (poly_deriv_at q F N (jetMul q F R S N A B) i hi hsi).eqTrans
    (scalar_right_congr q F (succ i) (jet_mul_at q F R S N A B (succ i) hsi))
  have hsc : Γ ⊢[PRAAx] coeffScale q F (succ i) (cauchy jetEntry jetEntry q F R S A B (succ i)) ≐
      coeffSum pdDerivMulScaledBody q F (succ (succ i)) (pdDerivMulData q F R S A B (succ i)) := by
    unfold cauchy
    refine fold_scale (crossBody jetEntry jetEntry) pdDerivMulScaledBody q F (succ i) (succ (succ i))
      (crossData q F R S A B (succ i)) (pdDerivMulData q F R S A B (succ i)) hq ?_
    ipra_enter [ht] with [hq] using [subst_crossData, subst_pdDerivMulData]
    ipra_scope t sh Δ shifting [q, F, R, S, A, B, i]
    have hcr : Δ ⊢[PRAAx] inst2 (crossBody jetEntry jetEntry) t (crossData q' F' R' S' A' B' (succ i')) ≐
        coeffMul q' F' R' S' (entry A' t) (entry B' (monus (succ i') t)) :=
      (cross_at jetEntry jetEntry q' F' R' S' A' B' (succ i') t).eqTrans
        (mul_pair_congr q' F' R' S' (jet_entry A' t) (jet_entry B' (monus (succ i') t)))
    exact (scalar_right_congr q' F' (succ i') hcr).eqTrans
      (pd_deriv_mul_scaled_at q' F' R' S' A' B' (succ i') t).eqSymm
  have hsplit : Γ ⊢[PRAAx]
      coeffSum pdDerivMulScaledBody q F (succ (succ i)) (pdDerivMulData q F R S A B (succ i)) ≐
      coeffAdd q F
        (coeffSum pdDerivMulLeftBody q F (succ (succ i)) (pdDerivMulData q F R S A B (succ i)))
        (coeffSum pdDerivMulRightBody q F (succ (succ i)) (pdDerivMulData q F R S A B (succ i))) := by
    refine fold_add pdDerivMulLeftBody pdDerivMulRightBody pdDerivMulScaledBody
      q F (succ (succ i)) (pdDerivMulData q F R S A B (succ i))
      (pdDerivMulData q F R S A B (succ i)) (pdDerivMulData q F R S A B (succ i)) hq ?_
    ipra_enter [ht] with [hq, hF] using [subst_pdDerivMulData]
    ipra_scope t sh Δ shifting [q, F, R, S, A, B, i]
    have hle := Common.le_of_lt_succ ht
    have hsum_t := pd_add_monus t (succ i') hle
    refine (pd_deriv_mul_scaled_at q' F' R' S' A' B' (succ i') t).eqTrans ?_
    refine (coeff_scale_congr_scalar q' F' _ hsum_t.eqSymm).eqTrans ?_
    refine (scalar_add_vec q' F' t (monus (succ i') t) _ hq).eqTrans ?_
    exact sum_congr q' F'
      ((coeff_scalar_left q' F' R' S' t (entry A' t) (entry B' (monus (succ i') t)) hq).eqSymm.eqTrans
        (pd_deriv_mul_left_at q' F' R' S' A' B' (succ i') t).eqSymm)
      ((coeff_scalar_right q' F' R' S' (monus (succ i') t) (entry A' t)
        (entry B' (monus (succ i') t)) hq hF).eqSymm.eqTrans
        (pd_deriv_mul_right_at q' F' R' S' A' B' (succ i') t).eqSymm)
  have hleft : Γ ⊢[PRAAx]
      coeffSum pdDerivMulLeftBody q F (succ (succ i)) (pdDerivMulData q F R S A B (succ i)) ≐
      entry (jetMul q F R S N (polyDeriv q F N A) B) i := by
    have h0 : Γ ⊢[PRAAx]
        inst2 pdDerivMulLeftBody zero (pdDerivMulData q F R S A B (succ i)) ≐ coeffZero q F :=
      (pd_deriv_mul_left_at q F R S A B (succ i) zero).eqTrans
        ((mul_pair_congr q F R S (coeff_scale_zero q F (entry A zero) hq) (.eqRefl _)).eqTrans
          (empty_left_product q F R S _))
    have hstep : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ i)) ⟶
        inst2 pdDerivMulLeftBody (succ (var 0)) (Syn.shift (pdDerivMulData q F R S A B (succ i))) ≐
        inst2 (crossBody jetEntry jetEntry) (var 0)
          (Syn.shift (crossData q F R S (polyDeriv q F N A) B i))) := by
      ipra_enter [ht] with [hsi] using [subst_pdDerivMulData, subst_crossData, subst_polyDeriv]
      ipra_scope u sh Δ shifting [q, F, R, S, N, A, B, i]
      have hsu : Δ ⊢[PRAAx] lt (succ u) N' :=
        lt_of_le_of_lt (Common.succ_le_succ (Common.le_of_lt_succ ht)) hsi
      have hu : Δ ⊢[PRAAx] lt u N' :=
        lt_of_lt_of_le (Common.lt_succ_of_le (le_refl u)) (le_of_lt hsu)
      refine (pd_deriv_mul_left_at q' F' R' S' A' B' (succ i') (succ u)).eqTrans ?_
      refine (mul_pair_congr q' F' R' S'
        (poly_deriv_at q' F' N' A' u hu hsu).eqSymm
        (entry_congr (.eqRefl B') (succ_monus_succ i' u))).eqTrans ?_
      exact (mul_pair_congr q' F' R' S' (jet_entry _ _).eqSymm (jet_entry _ _).eqSymm).eqTrans
        (cross_at jetEntry jetEntry q' F' R' S' (polyDeriv q' F' N' A') B' i' u).eqSymm
    have hfold := pd_fold_shift_zero_bounded pdDerivMulLeftBody (crossBody jetEntry jetEntry)
      q F (pdDerivMulData q F R S A B (succ i)) (crossData q F R S (polyDeriv q F N A) B i)
      (succ i) h0 hstep
    exact hfold.eqTrans (jet_mul_at q F R S N (polyDeriv q F N A) B i hi).eqSymm
  have hright : Γ ⊢[PRAAx]
      coeffSum pdDerivMulRightBody q F (succ (succ i)) (pdDerivMulData q F R S A B (succ i)) ≐
      entry (jetMul q F R S N A (polyDeriv q F N B)) i := by
    have hlast : Γ ⊢[PRAAx]
        inst2 pdDerivMulRightBody (succ i) (pdDerivMulData q F R S A B (succ i)) ≐ coeffZero q F :=
      (pd_deriv_mul_right_at q F R S A B (succ i) (succ i)).eqTrans
        ((mul_pair_congr q F R S (.eqRefl _)
          ((coeff_scale_congr_scalar q F _ (monus_self (succ i))).eqTrans
            (coeff_scale_zero q F _ hq))).eqTrans
          (empty_product q F R S _))
    have hstep := (coeff_sum_succ pdDerivMulRightBody q F (succ i)
      (pdDerivMulData q F R S A B (succ i))).eqTrans
      ((sum_congr q F (.eqRefl _) hlast).eqTrans
        ((add_comm_vec q F _ (coeffZero q F)).eqTrans
          (empty_add_fold pdDerivMulRightBody q F (succ i) (pdDerivMulData q F R S A B (succ i)) hq)))
    refine hstep.eqTrans ?_
    refine Prf.eqTrans ?_ (jet_mul_at q F R S N A (polyDeriv q F N B) i hi).eqSymm
    unfold cauchy
    refine fold_congr pdDerivMulRightBody (crossBody jetEntry jetEntry) q F (succ i) _ _ ?_
    ipra_enter [ht] with [hsi] using [subst_pdDerivMulData, subst_crossData, subst_polyDeriv]
    ipra_scope t sh Δ shifting [q, F, R, S, N, A, B, i]
    have hti : Δ ⊢[PRAAx] le t i' := Common.le_of_lt_succ ht
    have hsub := pd_succ_monus_of_le t i' hti
    have hsm_s : Δ ⊢[PRAAx] lt (succ (monus i' t)) N' :=
      lt_of_le_of_lt (Common.succ_le_succ (Common.monus_le_self i' t)) hsi
    have hm_lt : Δ ⊢[PRAAx] lt (monus i' t) N' :=
      lt_of_lt_of_le (Common.lt_succ_of_le (le_refl _)) (le_of_lt hsm_s)
    refine (pd_deriv_mul_right_at q' F' R' S' A' B' (succ i') t).eqTrans ?_
    refine (mul_pair_congr q' F' R' S' (.eqRefl _)
      ((coeff_scale_congr_scalar q' F' _ hsub).eqTrans
        ((scalar_right_congr q' F' _ (entry_congr (.eqRefl B') hsub)).eqTrans
          (poly_deriv_at q' F' N' B' (monus i' t) hm_lt hsm_s).eqSymm))).eqTrans ?_
    exact (mul_pair_congr q' F' R' S' (jet_entry _ _).eqSymm (jet_entry _ _).eqSymm).eqTrans
      (cross_at jetEntry jetEntry q' F' R' S' A' (polyDeriv q' F' N' B') i' t).eqSymm
  exact hL0.eqTrans (hsc.eqTrans (hsplit.eqTrans
    ((sum_congr q F hleft hright).eqTrans
      (jet_add_at q F N _ _ i hi).eqSymm)))

theorem poly_deriv_mul_trunc [ModularCoefficients] (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyDeriv q F N (jetMul q F R S N A B)) (monus N one) ≐
      polyTrunc q F N
        (jetAdd q F N
          (jetMul q F R S N (polyDeriv q F N A) B)
          (jetMul q F R S N A (polyDeriv q F N B)))
        (monus N one) := by
  refine poly_eq_of_entries q F N _ _
    (poly_trunc_red q F N _ (monus N one) hq)
    (poly_trunc_red q F N _ (monus N one) hq) ?_
  ipra_enter [hi] with [hq, hF] using [subst_polyTrunc, subst_polyDeriv, subst_jetAdd, subst_jetMul]
  ipra_scope i sh Δ shifting [q, F, R, S, N, A, B]
  ipra_cases (lt_or_le i (monus N' one)) as [hlo, hhi] with [hq, hF, hi]
  · have hsi : _ ⊢[PRAAx] lt (succ i) N' := pd_lt_succ_of_lt_monus_one i N' hlo
    exact (poly_trunc_low q' F' N' _ (monus N' one) i hi hlo).eqTrans
      ((scalar_right_congr q' F' one (poly_deriv_mul_at q' F' R' S' N' A' B' i hq hF hsi)).eqTrans
        (poly_trunc_low q' F' N' _ (monus N' one) i hi hlo).eqSymm)
  · exact (poly_trunc_high q' F' N' _ (monus N' one) i hq hi hhi).eqTrans
      (poly_trunc_high q' F' N' _ (monus N' one) i hq hi hhi).eqSymm

private theorem pd_mul_deriv_entry_zero_overflow [ModularCoefficients]
    (q F R S N A B dA dB i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A dA ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B dB ≐ B)
    (hsum : Γ ⊢[PRAAx] le (dA + dB) (succ N))
    (hi : Γ ⊢[PRAAx] lt i N)
    (htop : Γ ⊢[PRAAx] le N (succ i)) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N (polyDeriv q F N A) B) i ≐ coeffZero q F := by
  have hNeq : Γ ⊢[PRAAx] N ≐ succ i := pd_le_antisymm N (succ i) htop hi
  ipra_cases (zero_or_succ dA) as [hdA0, hdA1] with [hq, hF, hA, hB, hsum, hi, hNeq]
  · have hdA_one : _ ⊢[PRAAx] polyTrunc q F N A one ≐ A :=
      poly_trunc_mono q F N A dA one hq hA (le_congr hdA0.eqSymm (.eqRefl one) (zero_le one))
    have hd0 := poly_deriv_of_trunc_one q F N A hq hdA_one
    exact (entry_congr (jet_mul_congr q F R S N hd0 (.eqRefl B)) (.eqRefl i)).eqTrans
      ((entry_congr ((jet_mul_comm q F R S N (jetZero q F N) B hq hF).eqTrans
        (jet_mul_zero q F R S N B)) (.eqRefl i)).eqTrans (jet_zero_at q F N i hi))
  · ipra_cases (zero_or_succ (pred dA)) as [hdA10, hdA2] with [hq, hF, hA, hB, hsum, hi, hNeq, hdA1]
    · have hdA_eq1 : _ ⊢[PRAAx] dA ≐ one := hdA1.eqTrans (congrSucc hdA10)
      have hdA_one : _ ⊢[PRAAx] polyTrunc q F N A one ≐ A :=
        (poly_trunc_congr q F N (.eqRefl A) hdA_eq1).eqSymm.eqTrans hA
      have hd0 := poly_deriv_of_trunc_one q F N A hq hdA_one
      exact (entry_congr (jet_mul_congr q F R S N hd0 (.eqRefl B)) (.eqRefl i)).eqTrans
        ((entry_congr ((jet_mul_comm q F R S N (jetZero q F N) B hq hF).eqTrans
          (jet_mul_zero q F R S N B)) (.eqRefl i)).eqTrans (jet_zero_at q F N i hi))
    · ipra_cases (zero_or_succ dB) as [hdB0, hdB1] with [hq, hF, hA, hB, hsum, hi, hNeq, hdA1, hdA2]
      · have hB0 := poly_zero_of_trunc_zero q F N B hq
          ((poly_trunc_congr q F N (.eqRefl B) hdB0).eqSymm.eqTrans hB)
        exact (entry_congr (jet_mul_congr q F R S N (.eqRefl _) hB0) (.eqRefl i)).eqTrans
          ((entry_congr (jet_mul_zero q F R S N _) (.eqRefl i)).eqTrans (jet_zero_at q F N i hi))
      · let a'' := pred (pred dA)
        let b' := pred dB
        have hdA_eq : _ ⊢[PRAAx] dA ≐ succ (succ a'') := hdA1.eqTrans (congrSucc hdA2)
        have hAp : _ ⊢[PRAAx] polyTrunc q F N (polyDeriv q F N A) (succ a'') ≐ polyDeriv q F N A :=
          (poly_trunc_congr q F N (.eqRefl _)
            ((congrMonus hdA_eq (.eqRefl one)).eqTrans (pd_monus_succ_one (succ a''))).eqSymm).eqTrans
            (poly_deriv_trunc_pred q F N A dA hq hA)
        have hBp : _ ⊢[PRAAx] polyTrunc q F N B (succ b') ≐ B :=
          (poly_trunc_congr q F N (.eqRefl B) hdB1.eqSymm).eqTrans hB
        have hmul_tr := poly_trunc_mul_succ_both q F R S N (polyDeriv q F N A) B a'' b' hq hAp hBp
        have hsum' : _ ⊢[PRAAx] le (succ (succ a'') + succ b') (succ (succ i)) :=
          le_congr (congrAdd hdA_eq hdB1) (congrSucc hNeq) hsum
        have hlei := pd_le_succ_add_of_le_succ_succ a'' b' i hsum'
        exact poly_entry_zero_of_trunc q F N _ (succ (a'' + b')) i hq hmul_tr hi hlei

theorem poly_deriv_mul [ModularCoefficients] (q F R S N A B dA dB : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A dA ≐ A)
    (hB : Γ ⊢[PRAAx] polyTrunc q F N B dB ≐ B)
    (hsum : Γ ⊢[PRAAx] le (dA + dB) (succ N)) :
    Γ ⊢[PRAAx] polyDeriv q F N (jetMul q F R S N A B) ≐
      jetAdd q F N
        (jetMul q F R S N (polyDeriv q F N A) B)
        (jetMul q F R S N A (polyDeriv q F N B)) := by
  refine poly_eq_of_entries q F N _ _ (poly_deriv_red q F N _ hq)
    (poly_add_red q F N _ _ hq (poly_mul_red q F R S N _ B hq) (poly_mul_red q F R S N A _ hq)) ?_
  ipra_enter [hi] with [hq, hF, hA, hB, hsum] using
    [subst_polyDeriv, subst_jetMul, subst_jetAdd, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, R, S, N, A, B, dA, dB]
  ipra_cases (lt_or_le (succ i) N') as [hlo, hhi] with [hq, hF, hA, hB, hsum, hi]
  · exact poly_deriv_mul_at q' F' R' S' N' A' B' i hq hF hlo
  · have hL := poly_deriv_at_top q' F' N' (jetMul q' F' R' S' N' A' B') i hq hi hhi
    have hR1 := pd_mul_deriv_entry_zero_overflow q' F' R' S' N' A' B' dA' dB' i
      hq hF hA hB hsum hi hhi
    have hsum_comm := le_congr (by ipra_ring : _ ⊢[PRAAx] dA' + dB' ≐ dB' + dA') (.eqRefl (succ N')) hsum
    have hR2' := pd_mul_deriv_entry_zero_overflow q' F' R' S' N' B' A' dB' dA' i
      hq hF hB hA hsum_comm hi hhi
    have hR2 := (entry_congr (jet_mul_comm q' F' R' S' N' A' (polyDeriv q' F' N' B') hq hF)
      (.eqRefl i)).eqTrans hR2'
    exact hL.eqTrans ((empty_add_empty q' F').eqSymm.eqTrans
      ((sum_congr q' F' hR1.eqSymm hR2.eqSymm).eqTrans
        (jet_add_at q' F' N' _ _ i hi).eqSymm))

/-! ### Power Rule & `jetMap` Naturality for `polyDeriv` -/

theorem poly_deriv_power_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyDeriv q F N (jetPower q F R S N A k)) (monus N one) ≐
      polyTrunc q F N
        (jetScale q F N k
          (jetMul q F R S N (jetPower q F R S N A (monus k one)) (polyDeriv q F N A)))
        (monus N one) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct k using [subst_polyTrunc, subst_polyDeriv, subst_jetPower, subst_jetScale, subst_jetMul]
  · refine (poly_trunc_congr q F N
      ((poly_deriv_congr q F N (jet_power_zero q F R S N A)).eqTrans
        (poly_deriv_unit q F R S N hq hF hR)) (.eqRefl _)).eqTrans ?_
    exact (poly_trunc_zero q F N (monus N one) pos).eqTrans
      ((poly_trunc_congr q F N (pd_jet_scale_zero_scalar q F N _ pos) (.eqRefl (monus N one))).eqTrans
        (poly_trunc_zero q F N (monus N one) pos)).eqSymm
  · ipra_step [ih] with [pos, hq, hF, hR] using
      [subst_polyTrunc, subst_polyDeriv, subst_jetPower, subst_jetScale, subst_jetMul]
    ipra_scope m sh Δ shifting [q, F, R, S, N, A]
    have hpow_s := poly_deriv_mul_trunc q' F' R' S' N' (jetPower q' F' R' S' N' A' m) A' pos hF
    have hL1 : Δ ⊢[PRAAx] polyTrunc q' F' N'
        (polyDeriv q' F' N' (jetPower q' F' R' S' N' A' (succ m))) (monus N' one) ≐
        polyTrunc q' F' N'
          (jetAdd q' F' N'
            (jetMul q' F' R' S' N' (polyDeriv q' F' N' (jetPower q' F' R' S' N' A' m)) A')
            (jetMul q' F' R' S' N' (jetPower q' F' R' S' N' A' m) (polyDeriv q' F' N' A')))
          (monus N' one) :=
      (poly_trunc_congr q' F' N'
        (poly_deriv_congr q' F' N' (jet_power_succ q' F' R' S' N' A' m)) (.eqRefl _)).eqTrans hpow_s
    have hmnN : Δ ⊢[PRAAx] le (monus N' one) N' := Common.monus_le_self N' one
    have hmul_ih : Δ ⊢[PRAAx] polyTrunc q' F' N'
        (jetMul q' F' R' S' N' (polyDeriv q' F' N' (jetPower q' F' R' S' N' A' m)) A')
        (monus N' one) ≐
        polyTrunc q' F' N'
          (jetScale q' F' N' m (jetMul q' F' R' S' N' (jetPower q' F' R' S' N' A' m) (polyDeriv q' F' N' A')))
          (monus N' one) := by
      refine (pd_poly_trunc_mul_trunc_left q' F' R' S' N' _ A' (monus N' one) pos hF hmnN).eqTrans ?_
      refine (poly_trunc_congr q' F' N'
        (jet_mul_congr q' F' R' S' N' ih (.eqRefl A')) (.eqRefl _)).eqTrans ?_
      refine (pd_poly_trunc_mul_trunc_left q' F' R' S' N' _ A' (monus N' one) pos hF hmnN).eqSymm.eqTrans ?_
      ipra_cases (zero_or_succ m) as [hm0, hms] with [pos, hq, hF, hR]
      · let P0 := jetMul q' F' R' S' N' (jetPower q' F' R' S' N' A' (monus m one)) (polyDeriv q' F' N' A')
        let P1 := jetMul q' F' R' S' N' (jetPower q' F' R' S' N' A' m) (polyDeriv q' F' N' A')
        have h0L := (jet_mul_congr q' F' R' S' N'
            ((jet_scale_congr q' F' N' hm0 (.eqRefl P0)).eqTrans
              (pd_jet_scale_zero_scalar q' F' N' P0 pos)) (.eqRefl A')).eqTrans
            ((jet_mul_comm q' F' R' S' N' (jetZero q' F' N') A' pos hF).eqTrans
              (jet_mul_zero q' F' R' S' N' A'))
        have h0R := (jet_scale_congr q' F' N' hm0 (.eqRefl P1)).eqTrans
            (pd_jet_scale_zero_scalar q' F' N' P1 pos)
        exact (poly_trunc_congr q' F' N' h0L (.eqRefl (monus N' one))).eqTrans
          (poly_trunc_congr q' F' N' h0R (.eqRefl (monus N' one))).eqSymm
      · let m' := pred m
        have hm_eq := (congrMonus hms (.eqRefl one)).eqTrans (pd_monus_succ_one m')
        have hpow_m := (jet_mul_congr q' F' R' S' N'
            (poly_power_congr q' F' R' S' N' (.eqRefl A') hm_eq) (.eqRefl A')).eqTrans
            ((jet_power_succ q' F' R' S' N' A' m').eqSymm.eqTrans
              (poly_power_congr q' F' R' S' N' (.eqRefl A') hms.eqSymm))
        have hreassoc := (jet_scale_mul q' F' R' S' N' m _ A' pos).eqTrans
            (jet_scale_congr q' F' N' (.eqRefl m)
              ((jet_mul_assoc q' F' R' S' N' _ (polyDeriv q' F' N' A') A' hq hF hR).eqTrans
                ((jet_mul_congr q' F' R' S' N' (.eqRefl _)
                  (jet_mul_comm q' F' R' S' N' (polyDeriv q' F' N' A') A' pos hF)).eqTrans
                  ((jet_mul_assoc q' F' R' S' N' _ A' (polyDeriv q' F' N' A') hq hF hR).eqSymm.eqTrans
                    (jet_mul_congr q' F' R' S' N' hpow_m (.eqRefl _))))))
        exact poly_trunc_congr q' F' N' hreassoc (.eqRefl _)
    let T := jetMul q' F' R' S' N' (jetPower q' F' R' S' N' A' m) (polyDeriv q' F' N' A')
    have hcomb : _ ⊢[PRAAx] jetAdd q' F' N' (jetScale q' F' N' m T) T ≐
        jetScale q' F' N' (succ m)
          (jetMul q' F' R' S' N' (jetPower q' F' R' S' N' A' (monus (succ m) one))
            (polyDeriv q' F' N' A')) :=
      (pd_jet_add_scale_succ q' F' N' m T pos (poly_mul_red q' F' R' S' N' _ _ pos)).eqTrans
        (jet_scale_congr q' F' N' (.eqRefl (succ m))
          (jet_mul_congr q' F' R' S' N'
            (poly_power_congr q' F' R' S' N' (.eqRefl A') (pd_monus_succ_one m).eqSymm) (.eqRefl _)))
    exact hL1.eqTrans
      ((pd_poly_trunc_add_eq q' F' N' _ T (monus N' one) pos).eqTrans
        ((jet_add_congr q' F' N' hmul_ih (.eqRefl _)).eqTrans
          ((pd_poly_trunc_add_eq q' F' N' (jetScale q' F' N' m T) T (monus N' one) pos).eqSymm.eqTrans
            (poly_trunc_congr q' F' N' hcomb (.eqRefl _)))))

theorem poly_deriv_power_succ [ModularCoefficients] [UnitalCoefficients]
    (q F R S N A d k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ d) ≐ A)
    (hkN : Γ ⊢[PRAAx] le (succ (d * succ k)) N) :
    Γ ⊢[PRAAx] polyDeriv q F N (jetPower q F R S N A (succ k)) ≐
      jetScale q F N (succ k)
        (jetMul q F R S N (jetPower q F R S N A k) (polyDeriv q F N A)) := by
  have pos := le_trans Common.one_le_two hq
  have htrunc := poly_deriv_power_trunc q F R S N A (succ k) hq hF hR
  have htr' : Γ ⊢[PRAAx] polyTrunc q F N (polyDeriv q F N (jetPower q F R S N A (succ k)))
      (monus N one) ≐
      polyTrunc q F N (jetScale q F N (succ k)
        (jetMul q F R S N (jetPower q F R S N A k) (polyDeriv q F N A))) (monus N one) :=
    htrunc.eqTrans (poly_trunc_congr q F N
      (jet_scale_congr q F N (.eqRefl (succ k))
        (jet_mul_congr q F R S N
          (poly_power_congr q F R S N (.eqRefl A) (pd_monus_succ_one k)) (.eqRefl _)))
      (.eqRefl _))
  refine poly_eq_of_entries q F N _ _ (poly_deriv_red q F N _ pos)
    (poly_scale_red q F N (succ k) _ pos) ?_
  ipra_enter [hi] with [pos, hq, hF, hR, hA, hkN, htr'] using
    [subst_polyDeriv, subst_jetScale, subst_jetMul, subst_jetPower, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, R, S, N, A, d, k]
  ipra_cases (lt_or_le (succ i) N') as [hlo, hhi] with [pos, hq, hF, hR, hA, hkN, htr', hi]
  · have hm1 := pd_lt_monus_one_of_lt_succ i N' hlo
    have he := entry_congr htr' (.eqRefl i)
    exact (polyRed_at q' F' N' _ i (poly_deriv_red q' F' N' _ pos) hi).eqSymm.eqTrans
      ((poly_trunc_low q' F' N' _ (monus N' one) i hi hm1).eqSymm.eqTrans
        (he.eqTrans ((poly_trunc_low q' F' N' _ (monus N' one) i hi hm1).eqTrans
          (polyRed_at q' F' N' _ i (poly_scale_red q' F' N' (succ k') _ pos) hi))))
  · have hNeq : _ ⊢[PRAAx] N' ≐ succ i := pd_le_antisymm N' (succ i) hhi hi
    have hL := poly_deriv_at_top q' F' N' (jetPower q' F' R' S' N' A' (succ k')) i pos hi hhi
    ipra_cases (zero_or_succ d') as [hd0, hds] with [hL, pos, hq, hF, hR, hA, hkN, hi, hNeq]
    · have hA1 : _ ⊢[PRAAx] polyTrunc q' F' N' A' one ≐ A' :=
        (poly_trunc_congr q' F' N' (.eqRefl A') (congrSucc hd0)).eqSymm.eqTrans hA
      have hdA0 := poly_deriv_of_trunc_one q' F' N' A' pos hA1
      have hR0 : _ ⊢[PRAAx] jetScale q' F' N' (succ k')
          (jetMul q' F' R' S' N' (jetPower q' F' R' S' N' A' k') (polyDeriv q' F' N' A')) ≐
          jetZero q' F' N' :=
        (jet_scale_congr q' F' N' (.eqRefl _)
          ((jet_mul_congr q' F' R' S' N' (.eqRefl _) hdA0).eqTrans
            (jet_mul_zero q' F' R' S' N' _))).eqTrans (pd_jet_scale_zero_poly q' F' N' (succ k') pos)
      exact hL.eqTrans ((entry_congr hR0 (.eqRefl i)).eqTrans (jet_zero_at q' F' N' i hi)).eqSymm
    · have hAp : _ ⊢[PRAAx] polyTrunc q' F' N' (polyDeriv q' F' N' A') d' ≐ polyDeriv q' F' N' A' :=
        (poly_trunc_congr q' F' N' (.eqRefl _) (pd_monus_succ_one d').eqSymm).eqTrans
          (poly_deriv_trunc_pred q' F' N' A' (succ d') pos hA)
      have hPk : _ ⊢[PRAAx] polyTrunc q' F' N' (jetPower q' F' R' S' N' A' k') (succ (d' * k')) ≐
          jetPower q' F' R' S' N' A' k' :=
        poly_trunc_power_succ q' F' R' S' N' A' d' k' hq hF hR hA
      let d1 := pred d'
      have hAp' : _ ⊢[PRAAx] polyTrunc q' F' N' (polyDeriv q' F' N' A') (succ d1) ≐
          polyDeriv q' F' N' A' :=
        (poly_trunc_congr q' F' N' (.eqRefl _) hds.eqSymm).eqTrans hAp
      have hmul_tr := poly_trunc_mul_succ_both q' F' R' S' N'
        (jetPower q' F' R' S' N' A' k') (polyDeriv q' F' N' A') (d' * k') d1 pos hPk hAp'
      have hdeg_eq : _ ⊢[PRAAx] succ (d' * k' + d1) ≐ d' * succ k' :=
        (by ipra_ring : _ ⊢[PRAAx] succ (d' * k' + d1) ≐ d' * k' + succ d1).eqTrans
          ((congrAdd (.eqRefl (d' * k')) hds.eqSymm).eqTrans (pd_mul_succ_right d' k').eqSymm)
      have hdeg_le : _ ⊢[PRAAx] le (succ (d' * k' + d1)) i :=
        Common.le_of_lt_succ (le_congr (congrSucc hdeg_eq.eqSymm) hNeq hkN)
      have hR0 := poly_entry_zero_of_trunc q' F' N' _ (succ (d' * k' + d1)) i pos hmul_tr hi hdeg_le
      exact hL.eqTrans ((scalar_zero_vec q' F' (succ k')).eqSymm.eqTrans
        ((scalar_right_congr q' F' (succ k') hR0.eqSymm).eqTrans
          (jet_scale_at q' F' N' (succ k') _ i hi).eqSymm))

theorem poly_deriv_power [ModularCoefficients] [UnitalCoefficients]
    (q F R S N A d k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ d) ≐ A)
    (hkN : Γ ⊢[PRAAx] le (succ (d * k)) N) :
    Γ ⊢[PRAAx] polyDeriv q F N (jetPower q F R S N A k) ≐
      jetScale q F N k
        (jetMul q F R S N (jetPower q F R S N A (monus k one)) (polyDeriv q F N A)) := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ k) as [hk0, hks] with [pos, hq, hF, hR, hA, hkN]
  · have hL := (poly_deriv_congr q F N
      ((poly_power_congr q F R S N (.eqRefl A) hk0).eqTrans (jet_power_zero q F R S N A))).eqTrans
      (poly_deriv_unit q F R S N hq hF hR)
    let T := jetMul q F R S N (jetPower q F R S N A (monus k one)) (polyDeriv q F N A)
    have hR' := (jet_scale_congr q F N hk0 (.eqRefl T)).eqTrans
      (pd_jet_scale_zero_scalar q F N T pos)
    exact hL.eqTrans hR'.eqSymm
  · have hkN' := le_congr (congrSucc (congrMul (.eqRefl d) hks)) (.eqRefl N) hkN
    have hsucc := poly_deriv_power_succ q F R S N A d (pred k) hq hF hR hA hkN'
    have hkm : _ ⊢[PRAAx] monus k one ≐ pred k :=
      (congrMonus hks (.eqRefl one)).eqTrans (pd_monus_succ_one (pred k))
    exact (poly_deriv_congr q F N (poly_power_congr q F R S N (.eqRefl A) hks)).eqTrans
      (hsucc.eqTrans
        (jet_scale_congr q F N hks.eqSymm
          (jet_mul_congr q F R S N
            (poly_power_congr q F R S N (.eqRefl A) hkm.eqSymm) (.eqRefl _))))

theorem jet_map_polyDeriv [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N A : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hom : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x) :
    Γ ⊢[PRAAx] jetMap φ N x (polyDeriv q₁ F₁ N A) ≐
      polyDeriv q₂ F₂ N (jetMap φ N x A) := by
  have pos₁ := le_trans Common.one_le_two hq₁
  have pos₂ := le_trans Common.one_le_two hq₂
  refine sequence_congr_bounded (jetMapBody φ) polyDerivBody _ _ _ ?_
  ipra_enter [hi] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, pos₁, pos₂, hom] using
    [subst_coeffHom, subst_jetMap, subst_polyDeriv, subst_polyDerivData, pw]
  ipra_scope i sh Δ shifting [q1 := q₁, F1 := F₁, R1 := R₁, S1 := S₁,
    q2 := q₂, F2 := F₂, R2 := R₂, S2 := S₂, x1 := x, N1 := N, A1 := A]
  refine (jet_map_body φ x1 (polyDeriv q1 F1 N1 A1) i).eqTrans ?_
  refine (congrInst2 φ (poly_deriv_at_raw q1 F1 N1 A1 i hi) (.eqRefl x1)).eqTrans ?_
  refine (coeff_map_scale_of_hom φ q1 F1 R1 S1 q2 F2 R2 S2 x1
    (sg (monus N1 (succ i)) * succ i) (entry A1 (succ i))
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hom).eqTrans ?_
  ipra_cases (lt_or_le (succ i) N1) as [hlo, hhi] with
      [pos₁, pos₂, hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hom, hi]
  · have hsg := sg_lt hlo
    have hm : _ ⊢[PRAAx] sg (monus N1 (succ i)) * succ i ≐ succ i :=
      (congrMul hsg (.eqRefl _)).eqTrans (by ipra_ring)
    refine (coeff_scale_congr_scalar q2 F2 _ hm).eqTrans ?_
    refine (scalar_right_congr q2 F2 (succ i)
      (jet_map_at φ N1 x1 A1 (succ i) hlo).eqSymm).eqTrans ?_
    exact (coeff_scale_congr_scalar q2 F2 _ hm.eqSymm).eqTrans
      (poly_deriv_body q2 F2 N1 (jetMap φ N1 x1 A1) i).eqSymm
  · have hsg := sg_le hhi
    have hm : _ ⊢[PRAAx] sg (monus N1 (succ i)) * succ i ≐ zero :=
      (congrMul hsg (.eqRefl _)).eqTrans (by ipra_ring)
    exact (coeff_scale_congr_scalar q2 F2 _ hm).eqTrans
      ((coeff_scale_zero q2 F2 _ pos₂).eqTrans
        ((coeff_scale_zero q2 F2 (entry (jetMap φ N1 x1 A1) (succ i)) pos₂).eqSymm.eqTrans
          ((coeff_scale_congr_scalar q2 F2 _ hm.eqSymm).eqTrans
            (poly_deriv_body q2 F2 N1 (jetMap φ N1 x1 A1) i).eqSymm)))

/-! ## Section 2: `polyModPow` First-Order and Taylor Quotients -/

private theorem pd_poly_mod_add_left [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetAdd q F N (polyMod q F R S N G d A) B) ≐
      polyMod q F R S N G d (jetAdd q F N A B) :=
  (poly_mod_add q F R S N G d _ B hq hF hR hG).eqTrans
    ((jet_add_congr q F N (poly_mod_idemp q F R S N G d A hq hF hR hG) (.eqRefl _)).eqTrans
      (poly_mod_add q F R S N G d A B hq hF hR hG).eqSymm)

def polyModPowQuotData (q F R S N G d A H : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d (pairT A H)))
omit [Coefficients] in
ipra_subst polyModPowQuotData

private def pmPowFirstStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  jetZero (fstT qF) (sndT qF) (fstT nG)

private def pmPowFirstStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let nG := fstT (sndT (var 2))
  let dAH := sndT (sndT (var 2))
  let AH := sndT dAH
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT dAH
  let A := fstT AH
  let H := sndT AH
  polyMod q F R S N G d
    (jetAdd q F N
      (polyModPow q F R S N G d (jetAdd q F N A H) (var 0))
      (polyModMul q F R S N G d (var 1) A))

/-- Constructive first-order quotient `Q_k` satisfying
`(A + H)^k ≡ A^k + H · Q_k (mod G, T^N)`. -/
def polyModPowFirstQuot (q F R S N G d A H k : PTm n) : PTm n :=
  ap2 (rec2 pmPowFirstStart pmPowFirstStep) k (polyModPowQuotData q F R S N G d A H)
omit [Coefficients] in
ipra_subst polyModPowFirstQuot [subst_ap2, subst_polyModPowQuotData]

theorem poly_modPow_firstQuot_congr (q F R S N G d : PTm n) {A A' H H' k k' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hH : Γ ⊢[PRAAx] H ≐ H') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] polyModPowFirstQuot q F R S N G d A H k ≐
      polyModPowFirstQuot q F R S N G d A' H' k' := by
  ipra_congr (polyModPowFirstQuot (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) : PTm 10)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d, hA, hH, hk]

theorem poly_modPow_firstQuot_zero (q F R S N G d A H : PTm n) :
    Γ ⊢[PRAAx] polyModPowFirstQuot q F R S N G d A H zero ≐ jetZero q F N := by
  refine (rec2_zero pmPowFirstStart pmPowFirstStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 pmPowFirstStart (polyModPowQuotData q F R S N G d A H) ≐ _
  ipra_eval [inst1, pmPowFirstStart, polyModPowQuotData, subst_jetZero]

theorem poly_modPow_firstQuot_succ (q F R S N G d A H k : PTm n) :
    Γ ⊢[PRAAx] polyModPowFirstQuot q F R S N G d A H (succ k) ≐
      polyMod q F R S N G d
        (jetAdd q F N
          (polyModPow q F R S N G d (jetAdd q F N A H) k)
          (polyModMul q F R S N G d (polyModPowFirstQuot q F R S N G d A H k) A)) := by
  refine (rec2_succ pmPowFirstStart pmPowFirstStep k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 pmPowFirstStep k (polyModPowFirstQuot q F R S N G d A H k)
    (polyModPowQuotData q F R S N G d A H) ≐ _
  ipra_eval [pmPowFirstStep, polyModPowQuotData, subst_polyMod, subst_jetAdd,
    subst_polyModPow, subst_polyModMul]

theorem poly_modPow_firstQuot_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A H k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModPowFirstQuot q F R S N G d A H k) d ≐
      polyModPowFirstQuot q F R S N G d A H k := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ k) as [hk0, hks] with [pos, hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N
      ((poly_modPow_firstQuot_congr q F R S N G d (.eqRefl A) (.eqRefl H) hk0).eqTrans
        (poly_modPow_firstQuot_zero q F R S N G d A H)) (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_zero q F N d pos).eqTrans
      ((poly_modPow_firstQuot_congr q F R S N G d (.eqRefl A) (.eqRefl H) hk0).eqTrans
        (poly_modPow_firstQuot_zero q F R S N G d A H)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_modPow_firstQuot_congr q F R S N G d (.eqRefl A) (.eqRefl H) hks).eqTrans
        (poly_modPow_firstQuot_succ q F R S N G d A H (pred k))) (.eqRefl d)).eqTrans ?_
    exact (poly_mod_trunc q F R S N G d _ hq hF hR hG).eqTrans
      ((poly_modPow_firstQuot_congr q F R S N G d (.eqRefl A) (.eqRefl H) hks).eqTrans
        (poly_modPow_firstQuot_succ q F R S N G d A H (pred k))).eqSymm

theorem poly_modPow_firstQuot_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A H k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetScale q F N one (polyModPowFirstQuot q F R S N G d A H k) ≐
      polyModPowFirstQuot q F R S N G d A H k :=
  poly_red_of_trunc q F N _ d (le_trans Common.one_le_two hq)
    (poly_modPow_firstQuot_trunc q F R S N G d A H k hq hF hR hG)

theorem poly_modPow_add_first [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A H k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetAdd q F N A H) k ≐
      polyMod q F R S N G d
        (jetAdd q F N
          (polyModPow q F R S N G d A k)
          (polyModMul q F R S N G d H (polyModPowFirstQuot q F R S N G d A H k))) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct k using [subst_polyModPow, subst_polyMod, subst_jetAdd, subst_polyModMul,
    subst_polyModPowFirstQuot]
  · refine (poly_modPow_zero q F R S N G d (jetAdd q F N A H)).eqTrans ?_
    refine (poly_mod_idemp q F R S N G d (jetUnit q F R S N) hq hF hR hG).eqSymm.eqTrans ?_
    exact poly_mod_congr q F R S N G d
      ((poly_add_zero q F N _ pos (poly_mod_red q F R S N G d _ hq hF hR hG)).eqSymm.eqTrans
        (jet_add_congr q F N
          (poly_modPow_zero q F R S N G d A).eqSymm
          ((poly_modMul_congr q F R S N G d (.eqRefl H)
            (poly_modPow_firstQuot_zero q F R S N G d A H)).eqTrans
            (poly_modMul_zero_right q F R S N G d H hq hF hR hG)).eqSymm))
  · ipra_step [ih] with [pos, hq, hF, hR, hG, h2d] using
      [subst_polyModPow, subst_polyMod, subst_jetAdd, subst_polyModMul, subst_polyModPowFirstQuot]
    ipra_scope k' sh Δ shifting [q, F, R, S, N, G, d, A, H]
    let B := jetAdd q' F' N' A' H'
    let Q := polyModPowFirstQuot q' F' R' S' N' G' d' A' H' k'
    refine (poly_modPow_succ q' F' R' S' N' G' d' B k').eqTrans ?_
    refine (poly_modMul_add_right q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' B k') A' H'
      hq hF hR hG).eqTrans ?_
    have hT1 : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' B k') A' ≐
        jetAdd q' F' N'
          (polyModPow q' F' R' S' N' G' d' A' (succ k'))
          (polyModMul q' F' R' S' N' G' d' H' (polyModMul q' F' R' S' N' G' d' Q A')) := by
      refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl A')).eqTrans ?_
      refine (poly_modMul_mod_left q' F' R' S' N' G' d' _ A' hq hF hR hG).eqTrans ?_
      refine (poly_modMul_add_left q' F' R' S' N' G' d' _ _ A' hq hF hR hG).eqTrans ?_
      exact jet_add_congr q' F' N'
        (poly_modPow_succ q' F' R' S' N' G' d' A' k').eqSymm
        (poly_modMul_assoc q' F' R' S' N' G' d' H' Q A' hq hF hR hG h2d)
    have hT2 : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' B k') H' ≐
        polyModMul q' F' R' S' N' G' d' H' (polyModPow q' F' R' S' N' G' d' B k') :=
      poly_modMul_comm q' F' R' S' N' G' d' _ H' hq hF
    have hsum : Δ ⊢[PRAAx]
        jetAdd q' F' N'
          (jetAdd q' F' N'
            (polyModPow q' F' R' S' N' G' d' A' (succ k'))
            (polyModMul q' F' R' S' N' G' d' H' (polyModMul q' F' R' S' N' G' d' Q A')))
          (polyModMul q' F' R' S' N' G' d' H' (polyModPow q' F' R' S' N' G' d' B k')) ≐
        jetAdd q' F' N'
          (polyModPow q' F' R' S' N' G' d' A' (succ k'))
          (jetAdd q' F' N'
            (polyModMul q' F' R' S' N' G' d' H' (polyModPow q' F' R' S' N' G' d' B k'))
            (polyModMul q' F' R' S' N' G' d' H' (polyModMul q' F' R' S' N' G' d' Q A'))) :=
      (jet_add_assoc q' F' N' _ _ _ pos).eqTrans
        (jet_add_congr q' F' N' (.eqRefl _) (jet_add_comm q' F' N' _ _))
    have hR_step : Δ ⊢[PRAAx]
        jetAdd q' F' N'
          (polyModPow q' F' R' S' N' G' d' A' (succ k'))
          (jetAdd q' F' N'
            (polyModMul q' F' R' S' N' G' d' H' (polyModPow q' F' R' S' N' G' d' B k'))
            (polyModMul q' F' R' S' N' G' d' H' (polyModMul q' F' R' S' N' G' d' Q A'))) ≐
        jetAdd q' F' N'
          (polyModPow q' F' R' S' N' G' d' A' (succ k'))
          (polyModMul q' F' R' S' N' G' d' H'
            (jetAdd q' F' N' (polyModPow q' F' R' S' N' G' d' B k')
              (polyModMul q' F' R' S' N' G' d' Q A'))) :=
      jet_add_congr q' F' N' (.eqRefl _)
        (poly_modMul_add_right q' F' R' S' N' G' d' H' _ _ hq hF hR hG).eqSymm
    have hEq := (jet_add_congr q' F' N' hT1 hT2).eqTrans (hsum.eqTrans hR_step)
    have hmod_lhs : Δ ⊢[PRAAx]
        jetAdd q' F' N'
          (polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' B k') A')
          (polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' B k') H') ≐
        polyMod q' F' R' S' N' G' d'
          (jetAdd q' F' N'
            (polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' B k') A')
            (polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' B k') H')) :=
      (jet_add_congr q' F' N'
        (poly_modMul_mod_self q' F' R' S' N' G' d' _ A' hq hF hR hG).eqSymm
        (poly_modMul_mod_self q' F' R' S' N' G' d' _ H' hq hF hR hG).eqSymm).eqTrans
        (poly_mod_add q' F' R' S' N' G' d' _ _ hq hF hR hG).eqSymm
    exact hmod_lhs.eqTrans
      ((poly_mod_congr q' F' R' S' N' G' d' hEq).eqTrans
        (poly_mod_congr q' F' R' S' N' G' d'
          (jet_add_congr q' F' N' (.eqRefl _)
            ((poly_modMul_mod_right q' F' R' S' N' G' d' H' _ hq hF hR hG).eqSymm.eqTrans
              (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl H')
                (poly_modPow_firstQuot_succ q' F' R' S' N' G' d' A' H' k').eqSymm)))))

private def pmPowTaylorStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  jetZero (fstT qF) (sndT qF) (fstT nG)

private def pmPowTaylorStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let nG := fstT (sndT (var 2))
  let dAH := sndT (sndT (var 2))
  let AH := sndT dAH
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT dAH
  let A := fstT AH
  let H := sndT AH
  polyMod q F R S N G d
    (jetAdd q F N
      (polyModPowFirstQuot q F R S N G d A H (var 0))
      (polyModMul q F R S N G d (var 1) A))

/-- Constructive Taylor second-order remainder quotient `T_k` satisfying
`(A + H)^k ≡ A^k + k · A^{k-1} · H + H^2 · T_k (mod G, T^N)`. -/
def polyModPowTaylorQuot (q F R S N G d A H k : PTm n) : PTm n :=
  ap2 (rec2 pmPowTaylorStart pmPowTaylorStep) k (polyModPowQuotData q F R S N G d A H)
omit [Coefficients] in
ipra_subst polyModPowTaylorQuot [subst_ap2, subst_polyModPowQuotData]

theorem poly_modPow_taylorQuot_congr (q F R S N G d : PTm n) {A A' H H' k k' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hH : Γ ⊢[PRAAx] H ≐ H') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] polyModPowTaylorQuot q F R S N G d A H k ≐
      polyModPowTaylorQuot q F R S N G d A' H' k' := by
  ipra_congr (polyModPowTaylorQuot (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) : PTm 10)
    with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G, .eqRefl d, hA, hH, hk]

theorem poly_modPow_taylorQuot_zero (q F R S N G d A H : PTm n) :
    Γ ⊢[PRAAx] polyModPowTaylorQuot q F R S N G d A H zero ≐ jetZero q F N := by
  refine (rec2_zero pmPowTaylorStart pmPowTaylorStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 pmPowTaylorStart (polyModPowQuotData q F R S N G d A H) ≐ _
  ipra_eval [inst1, pmPowTaylorStart, polyModPowQuotData, subst_jetZero]

theorem poly_modPow_taylorQuot_succ (q F R S N G d A H k : PTm n) :
    Γ ⊢[PRAAx] polyModPowTaylorQuot q F R S N G d A H (succ k) ≐
      polyMod q F R S N G d
        (jetAdd q F N
          (polyModPowFirstQuot q F R S N G d A H k)
          (polyModMul q F R S N G d (polyModPowTaylorQuot q F R S N G d A H k) A)) := by
  refine (rec2_succ pmPowTaylorStart pmPowTaylorStep k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 pmPowTaylorStep k (polyModPowTaylorQuot q F R S N G d A H k)
    (polyModPowQuotData q F R S N G d A H) ≐ _
  ipra_eval [pmPowTaylorStep, polyModPowQuotData, subst_polyMod, subst_jetAdd,
    subst_polyModPowFirstQuot, subst_polyModMul]

theorem poly_modPow_taylorQuot_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A H k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModPowTaylorQuot q F R S N G d A H k) d ≐
      polyModPowTaylorQuot q F R S N G d A H k := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ k) as [hk0, hks] with [pos, hq, hF, hR, hG]
  · refine (poly_trunc_congr q F N
      ((poly_modPow_taylorQuot_congr q F R S N G d (.eqRefl A) (.eqRefl H) hk0).eqTrans
        (poly_modPow_taylorQuot_zero q F R S N G d A H)) (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_zero q F N d pos).eqTrans
      ((poly_modPow_taylorQuot_congr q F R S N G d (.eqRefl A) (.eqRefl H) hk0).eqTrans
        (poly_modPow_taylorQuot_zero q F R S N G d A H)).eqSymm
  · refine (poly_trunc_congr q F N
      ((poly_modPow_taylorQuot_congr q F R S N G d (.eqRefl A) (.eqRefl H) hks).eqTrans
        (poly_modPow_taylorQuot_succ q F R S N G d A H (pred k))) (.eqRefl d)).eqTrans ?_
    exact (poly_mod_trunc q F R S N G d _ hq hF hR hG).eqTrans
      ((poly_modPow_taylorQuot_congr q F R S N G d (.eqRefl A) (.eqRefl H) hks).eqTrans
        (poly_modPow_taylorQuot_succ q F R S N G d A H (pred k))).eqSymm

theorem poly_modPow_taylorQuot_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A H k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] jetScale q F N one (polyModPowTaylorQuot q F R S N G d A H k) ≐
      polyModPowTaylorQuot q F R S N G d A H k :=
  poly_red_of_trunc q F N _ d (le_trans Common.one_le_two hq)
    (poly_modPow_taylorQuot_trunc q F R S N G d A H k hq hF hR hG)

private theorem pd_modPow_two_eq_mul_self [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d H two ≐ polyModMul q F R S N G d H H := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (pd_zero_or_one_le d) as [hd0, hd1] with [pos, hq, hF, hR, hG]
  · have hL : _ ⊢[PRAAx] polyModPow q F R S N G d H two ≐ jetZero q F N :=
      poly_zero_of_trunc_zero q F N _ pos
        ((poly_trunc_congr q F N (.eqRefl _) hd0.eqSymm).eqTrans
          (poly_modPow_trunc q F R S N G d H two hq hF hR hG))
    have hR' : _ ⊢[PRAAx] polyModMul q F R S N G d H H ≐ jetZero q F N :=
      poly_zero_of_trunc_zero q F N _ pos
        ((poly_trunc_congr q F N (.eqRefl _) hd0.eqSymm).eqTrans
          (poly_modMul_trunc q F R S N G d H H hq hF hR hG))
    exact hL.eqTrans hR'.eqSymm
  · exact (poly_modPow_succ q F R S N G d H one).eqTrans
      ((poly_modMul_congr q F R S N G d
        (poly_modPow_one q F R S N G d H hq hF hR hG hd1) (.eqRefl H)).eqTrans
        (poly_modMul_mod_left q F R S N G d H H hq hF hR hG))

theorem poly_modPow_firstQuot_taylor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A H k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPowFirstQuot q F R S N G d A H k ≐
      polyMod q F R S N G d
        (jetAdd q F N
          (jetScale q F N k (polyModPow q F R S N G d A (monus k one)))
          (polyModMul q F R S N G d H (polyModPowTaylorQuot q F R S N G d A H k))) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct k using [subst_polyModPowFirstQuot, subst_polyMod, subst_jetAdd,
    subst_jetScale, subst_polyModPow, subst_polyModMul, subst_polyModPowTaylorQuot]
  · refine (poly_modPow_firstQuot_zero q F R S N G d A H).eqTrans ?_
    refine (poly_mod_zero q F R S N G d hq hF hR hG).eqSymm.eqTrans ?_
    exact poly_mod_congr q F R S N G d
      ((poly_zero_add q F N (jetZero q F N) pos (poly_zero_red q F N)).eqSymm.eqTrans
        (jet_add_congr q F N
          (pd_jet_scale_zero_scalar q F N _ pos).eqSymm
          ((poly_modMul_congr q F R S N G d (.eqRefl H)
            (poly_modPow_taylorQuot_zero q F R S N G d A H)).eqTrans
            (poly_modMul_zero_right q F R S N G d H hq hF hR hG)).eqSymm))
  · ipra_step [ih] with [pos, hq, hF, hR, hG, h2d] using [subst_polyModPowFirstQuot,
      subst_polyMod, subst_jetAdd, subst_jetScale, subst_polyModPow, subst_polyModMul,
      subst_polyModPowTaylorQuot]
    ipra_scope k' sh Δ shifting [q, F, R, S, N, G, d, A, H]
    let Q := polyModPowFirstQuot q' F' R' S' N' G' d' A' H' k'
    let T := polyModPowTaylorQuot q' F' R' S' N' G' d' A' H' k'
    let Akp := polyModPow q' F' R' S' N' G' d' A' k'
    have hadd_f := poly_modPow_add_first q' F' R' S' N' G' d' A' H' k' hq hF hR hG h2d
    have hscale_mul : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d'
        (jetScale q' F' N' k' (polyModPow q' F' R' S' N' G' d' A' (monus k' one))) A' ≐
        jetScale q' F' N' k' Akp := by
      refine (poly_modMul_scale_left q' F' R' S' N' G' d' k' _ A' hq hF hR hG).eqTrans ?_
      ipra_cases (zero_or_succ k') as [hk0, hks] with [pos, hq, hF, hR, hG]
      · exact (jet_scale_congr q' F' N' hk0 (.eqRefl _)).eqTrans
          ((pd_jet_scale_zero_scalar q' F' N' _ pos).eqTrans
            ((pd_jet_scale_zero_scalar q' F' N' Akp pos).eqSymm.eqTrans
              (jet_scale_congr q' F' N' hk0.eqSymm (.eqRefl Akp))))
      · have hm := (congrMonus hks (.eqRefl one)).eqTrans (pd_monus_succ_one (pred k'))
        have hpk := (poly_modMul_congr q' F' R' S' N' G' d'
            (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') hm) (.eqRefl A')).eqTrans
            ((poly_modPow_succ q' F' R' S' N' G' d' A' (pred k')).eqSymm.eqTrans
              (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') hks.eqSymm))
        exact jet_scale_congr q' F' N' (.eqRefl k') hpk
    have hQA : Δ ⊢[PRAAx] polyModMul q' F' R' S' N' G' d' Q A' ≐
        jetAdd q' F' N'
          (jetScale q' F' N' k' Akp)
          (polyModMul q' F' R' S' N' G' d' H' (polyModMul q' F' R' S' N' G' d' T A')) := by
      refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl A')).eqTrans ?_
      refine (poly_modMul_mod_left q' F' R' S' N' G' d' _ A' hq hF hR hG).eqTrans ?_
      refine (poly_modMul_add_left q' F' R' S' N' G' d' _ _ A' hq hF hR hG).eqTrans ?_
      exact jet_add_congr q' F' N' hscale_mul
        (poly_modMul_assoc q' F' R' S' N' G' d' H' T A' hq hF hR hG h2d)
    have hAkp_red : Δ ⊢[PRAAx] jetScale q' F' N' one Akp ≐ Akp :=
      poly_red_of_trunc q' F' N' Akp d' pos (poly_modPow_trunc q' F' R' S' N' G' d' A' k' hq hF hR hG)
    have hcomb1 : Δ ⊢[PRAAx]
        jetAdd q' F' N' Akp (jetScale q' F' N' k' Akp) ≐
        jetScale q' F' N' (succ k')
          (polyModPow q' F' R' S' N' G' d' A' (monus (succ k') one)) :=
      ((jet_add_comm q' F' N' Akp (jetScale q' F' N' k' Akp)).eqTrans
        (pd_jet_add_scale_succ q' F' N' k' Akp pos hAkp_red)).eqTrans
        (jet_scale_congr q' F' N' (.eqRefl (succ k'))
          (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') (pd_monus_succ_one k').eqSymm))
    have hcomb2 : Δ ⊢[PRAAx]
        jetAdd q' F' N' (polyModMul q' F' R' S' N' G' d' H' Q)
          (polyModMul q' F' R' S' N' G' d' H' (polyModMul q' F' R' S' N' G' d' T A')) ≐
        polyModMul q' F' R' S' N' G' d' H' (polyModPowTaylorQuot q' F' R' S' N' G' d' A' H' (succ k')) :=
      (poly_modMul_add_right q' F' R' S' N' G' d' H' Q _ hq hF hR hG).eqSymm.eqTrans
        ((poly_modMul_mod_right q' F' R' S' N' G' d' H' _ hq hF hR hG).eqSymm.eqTrans
          (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl H')
            (poly_modPow_taylorQuot_succ q' F' R' S' N' G' d' A' H' k').eqSymm))
    refine (poly_modPow_firstQuot_succ q' F' R' S' N' G' d' A' H' k').eqTrans ?_
    refine (poly_mod_congr q' F' R' S' N' G' d' (jet_add_congr q' F' N' hadd_f hQA)).eqTrans ?_
    refine (pd_poly_mod_add_left q' F' R' S' N' G' d' _ _ hq hF hR hG).eqTrans ?_
    exact poly_mod_congr q' F' R' S' N' G' d'
      ((pd_jet_add_interchange q' F' N' Akp (polyModMul q' F' R' S' N' G' d' H' Q)
        (jetScale q' F' N' k' Akp)
        (polyModMul q' F' R' S' N' G' d' H' (polyModMul q' F' R' S' N' G' d' T A')) pos).eqTrans
        (jet_add_congr q' F' N' hcomb1 hcomb2))

theorem poly_modPow_taylor [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A H k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetAdd q F N A H) k ≐
      polyMod q F R S N G d
        (jetAdd q F N
          (polyModPow q F R S N G d A k)
          (jetAdd q F N
            (polyModMul q F R S N G d
              (jetScale q F N k (polyModPow q F R S N G d A (monus k one))) H)
            (polyModMul q F R S N G d
              (polyModPow q F R S N G d H two)
              (polyModPowTaylorQuot q F R S N G d A H k)))) := by
  have h1 := poly_modPow_add_first q F R S N G d A H k hq hF hR hG h2d
  have h2 := poly_modPow_firstQuot_taylor q F R S N G d A H k hq hF hR hG h2d
  have hH := (poly_modMul_congr q F R S N G d (.eqRefl H) h2).eqTrans
    ((poly_modMul_mod_right q F R S N G d H _ hq hF hR hG).eqTrans
      ((poly_modMul_add_right q F R S N G d H _ _ hq hF hR hG).eqTrans
        (jet_add_congr q F N
          (poly_modMul_comm q F R S N G d H _ hq hF)
          ((poly_modMul_assoc q F R S N G d H H _ hq hF hR hG h2d).eqSymm.eqTrans
            (poly_modMul_congr q F R S N G d
              (pd_modPow_two_eq_mul_self q F R S N G d H hq hF hR hG).eqSymm (.eqRefl _))))))
  exact h1.eqTrans (poly_mod_congr q F R S N G d (jet_add_congr q F N (.eqRefl _) hH))

theorem jet_map_polyModPowFirstQuot [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d A H k : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyModPowFirstQuot q₁ F₁ R₁ S₁ N G d A H k) ≐
      polyModPowFirstQuot q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
        (jetMap φ N x A) (jetMap φ N x H) k := by
  ipra_induct k using [subst_jetMap, subst_polyModPowFirstQuot]
  · exact (jet_map_congr φ N x (poly_modPow_firstQuot_zero q₁ F₁ R₁ S₁ N G d A H)).eqTrans
      ((jet_map_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ).eqTrans
        (poly_modPow_firstQuot_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
          (jetMap φ N x A) (jetMap φ N x H)).eqSymm)
  · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using
      [subst_jetMap, subst_polyModPowFirstQuot]
    ipra_scope k' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, A, H]
    refine (jet_map_congr φ N' x' (poly_modPow_firstQuot_succ q₁' F₁' R₁' S₁' N' G' d' A' H' k')).eqTrans ?_
    refine (jet_map_polyMod φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
    refine (poly_mod_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
      ((jet_map_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' _ _ hφ).eqTrans
        (jet_add_congr q₂' F₂' N'
          ((jet_map_polyModPow φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _ k'
            hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans
            (poly_modPow_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
              (jet_map_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' A' H' hφ) (.eqRefl k')))
          ((jet_map_polyModMul φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _ A'
            hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans
            (poly_modMul_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' ih (.eqRefl _)))))).eqTrans ?_
    exact (poly_modPow_firstQuot_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
      (jetMap φ N' x' A') (jetMap φ N' x' H') k').eqSymm

theorem jet_map_polyModPowTaylorQuot [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d A H k : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d) :
    Γ ⊢[PRAAx] jetMap φ N x (polyModPowTaylorQuot q₁ F₁ R₁ S₁ N G d A H k) ≐
      polyModPowTaylorQuot q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
        (jetMap φ N x A) (jetMap φ N x H) k := by
  ipra_induct k using [subst_jetMap, subst_polyModPowTaylorQuot]
  · exact (jet_map_congr φ N x (poly_modPow_taylorQuot_zero q₁ F₁ R₁ S₁ N G d A H)).eqTrans
      ((jet_map_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ).eqTrans
        (poly_modPow_taylorQuot_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d
          (jetMap φ N x A) (jetMap φ N x H)).eqSymm)
  · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG] using
      [subst_jetMap, subst_polyModPowTaylorQuot]
    ipra_scope k' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, A, H]
    refine (jet_map_congr φ N' x' (poly_modPow_taylorQuot_succ q₁' F₁' R₁' S₁' N' G' d' A' H' k')).eqTrans ?_
    refine (jet_map_polyMod φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
    refine (poly_mod_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
      ((jet_map_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' _ _ hφ).eqTrans
        (jet_add_congr q₂' F₂' N'
          (jet_map_polyModPowFirstQuot φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' A' H' k'
            hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG)
          ((jet_map_polyModMul φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _ A'
            hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans
            (poly_modMul_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' ih (.eqRefl _)))))).eqTrans ?_
    exact (poly_modPow_taylorQuot_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
      (jetMap φ N' x' A') (jetMap φ N' x' H') k').eqSymm

end LeanProofs.IPRA.Algebra.FiniteSeries
