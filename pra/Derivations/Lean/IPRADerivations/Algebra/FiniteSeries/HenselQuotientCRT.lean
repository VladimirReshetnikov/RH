import IPRADerivations.Algebra.FiniteSeries.PolyQuotientRing

/-! # Polynomial Chinese Remainder Theorem & Direct Hensel Splitting

Constructive CRT orthogonal idempotents (`polyCrtIdemL`, `polyCrtIdemR`), CRT isomorphism
`polyCrt : R[X]/(G) × R[X]/(H) ≃ R[X]/(G · H)` for monic coprime polynomials `G`, `H`,
`jetMap` functoriality, and direct Hensel CRT splitting theorems (`hensel_crt_split`,
`padic_hensel_crt_split`, `parameter_hensel_crt_split`), general over `[Coefficients]`,
`[ModularCoefficients]`, `[UnitalCoefficients]` with zero `GRH` dependencies.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Arithmetic Helpers -/

omit [Coefficients] in
private theorem crt_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

omit [Coefficients] in
private theorem crt_two_mul (a : PTm n) :
    Γ ⊢[PRAAx] two * a ≐ a + a := by
  ipra_ring

omit [Coefficients] in
private theorem crt_le_monus_add (a b c : PTm n) (h : Γ ⊢[PRAAx] le (a + b) c) :
    Γ ⊢[PRAAx] le b (monus c a) := by
  have ha : Γ ⊢[PRAAx] le a c := le_trans (le_add_right a b) h
  have hc := crt_add_monus a c ha
  exact le_of_add_le_add_right
    (le_congr (add_comm a b) (hc.eqSymm.eqTrans (add_comm a (monus c a))) h)

omit [Coefficients] in
private theorem crt_le_monus_of_double (a N : PTm n) (h : Γ ⊢[PRAAx] le (two * a) N) :
    Γ ⊢[PRAAx] le a (monus N a) :=
  crt_le_monus_add a a N (le_congr (crt_two_mul a) (.eqRefl N) h)

omit [Coefficients] in
private theorem crt_lt_double_of_one (a N : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (h2 : Γ ⊢[PRAAx] le (two * a) N) :
    Γ ⊢[PRAAx] lt a N := by
  have h1 : Γ ⊢[PRAAx] le (a + one) (a + a) := Common.add_le_add (le_refl a) ha
  have hlt : Γ ⊢[PRAAx] lt a (two * a) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] a + one ≐ succ a) (crt_two_mul a).eqSymm h1
  exact lt_of_lt_of_le hlt h2

omit [Coefficients] in
private theorem crt_lt_sum_of_double (d1 d2 N : PTm n)
    (hd1N : Γ ⊢[PRAAx] lt d1 N) (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N) :
    Γ ⊢[PRAAx] lt (d1 + d2) N := by
  ipra_cases (zero_or_succ (d1 + d2)) as [hz, hs] with [hd1N, h2d]
  · have hd1z : _ ⊢[PRAAx] d1 ≐ zero :=
      le_antisymm (le_congr (.eqRefl d1) hz (le_add_right d1 d2)) (zero_le d1)
    exact lt_congr (hd1z.eqTrans hz.eqSymm) (.eqRefl N) hd1N
  · have h1sum : _ ⊢[PRAAx] le one (d1 + d2) :=
      le_congr (.eqRefl one) hs.eqSymm (zero_lt_succ (pred (d1 + d2)))
    exact crt_lt_double_of_one (d1 + d2) N h1sum h2d

/-! ## `PolyCRTAndIdempotents` -/

/-- Left CRT orthogonal idempotent modulo `G * H` (`1 mod G`, `0 mod H`), defined as `V * H`. -/
def polyCrtIdemL (q F R S N V H : PTm n) : PTm n :=
  jetMul q F R S N V H
omit [Coefficients] in
ipra_subst polyCrtIdemL [subst_jetMul]

/-- Right CRT orthogonal idempotent modulo `G * H` (`0 mod G`, `1 mod H`), defined as `U * G`. -/
def polyCrtIdemR (q F R S N U G : PTm n) : PTm n :=
  jetMul q F R S N U G
omit [Coefficients] in
ipra_subst polyCrtIdemR [subst_jetMul]

theorem poly_crtIdemL_congr (q F R S N : PTm n) {V V' H H' : PTm n}
    (hV : Γ ⊢[PRAAx] V ≐ V') (hH : Γ ⊢[PRAAx] H ≐ H') :
    Γ ⊢[PRAAx] polyCrtIdemL q F R S N V H ≐ polyCrtIdemL q F R S N V' H' :=
  jet_mul_congr q F R S N hV hH

theorem poly_crtIdemR_congr (q F R S N : PTm n) {U U' G G' : PTm n}
    (hU : Γ ⊢[PRAAx] U ≐ U') (hG : Γ ⊢[PRAAx] G ≐ G') :
    Γ ⊢[PRAAx] polyCrtIdemR q F R S N U G ≐ polyCrtIdemR q F R S N U' G' :=
  jet_mul_congr q F R S N hU hG

theorem poly_crtIdemL_trunc [ModularCoefficients]
    (q F R S N d1 d2 V H : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hH : Γ ⊢[PRAAx] polyTrunc q F N H (succ d2) ≐ H) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyCrtIdemL q F R S N V H) (d1 + d2) ≐
      polyCrtIdemL q F R S N V H :=
  poly_trunc_mul_succ_right q F R S N V H d1 d2 hq hV hH

theorem poly_crtIdemR_trunc [ModularCoefficients]
    (q F R S N d1 d2 U G : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hG : Γ ⊢[PRAAx] polyTrunc q F N G (succ d1) ≐ G) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyCrtIdemR q F R S N U G) (d1 + d2) ≐
      polyCrtIdemR q F R S N U G :=
  (poly_trunc_congr q F N (.eqRefl (polyCrtIdemR q F R S N U G)) (add_comm d1 d2)).eqTrans
    (poly_trunc_mul_succ_right q F R S N U G d2 d1 hq hU hG)

theorem poly_crtIdem_sum (q F R S N G H U V : PTm n)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] jetAdd q F N (polyCrtIdemL q F R S N V H) (polyCrtIdemR q F R S N U G) ≐
      jetUnit q F R S N :=
  (jet_add_comm q F N (jetMul q F R S N V H) (jetMul q F R S N U G)).eqTrans hBez

theorem poly_crtIdemL_mod_G [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hd1 : Γ ⊢[PRAAx] le one d1)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyMod q F R S N G d1 (polyCrtIdemL q F R S N V H) ≐ jetUnit q F R S N := by
  have pos := le_trans Common.one_le_two hq
  have hd2m : Γ ⊢[PRAAx] le d2 (monus N d1) :=
    crt_le_monus_add d1 d2 N
      (le_trans (le_add_right (d1 + d2) (d1 + d2)) (le_congr (crt_two_mul (d1 + d2)) (.eqRefl N) h2d))
  have hU_m := poly_trunc_mono q F N U d2 (monus N d1) pos hU hd2m
  have hL_eq := poly_eq_sub_of_add_eq q F N (jetMul q F R S N V H) (jetMul q F R S N U G)
    (jetUnit q F R S N) pos (poly_mul_red q F R S N V H pos) (poly_mul_red q F R S N U G pos)
    ((jet_add_comm q F N (jetMul q F R S N V H) (jetMul q F R S N U G)).eqTrans hBez)
  refine (poly_mod_congr q F R S N G d1 hL_eq).eqTrans ?_
  refine (poly_mod_sub q F R S N G d1 (jetUnit q F R S N) (jetMul q F R S N U G) hq hF hR hG
    (poly_mul_red q F R S N U G pos)).eqTrans ?_
  refine (poly_sub_congr q F N (poly_mod_unit q F R S N G d1 hq hF hR hG hd1)
    (poly_mod_mul_left_zero q F R S N G d1 U hq hF hR hG hU_m)).eqTrans ?_
  exact poly_sub_zero q F N (jetUnit q F R S N) pos (jet_unit_one q F R S N hq hF hR)

theorem poly_crtIdemL_mod_H [ModularCoefficients] [UnitalCoefficients]
    (q F R S N H V d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V) :
    Γ ⊢[PRAAx] polyMod q F R S N H d2 (polyCrtIdemL q F R S N V H) ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have hd1m : Γ ⊢[PRAAx] le d1 (monus N d2) :=
    crt_le_monus_add d2 d1 N
      (le_trans (le_add_right (d2 + d1) (d2 + d1))
        (le_congr (by ipra_ring : Γ ⊢[PRAAx] two * (d1 + d2) ≐ (d2 + d1) + (d2 + d1)) (.eqRefl N) h2d))
  exact poly_mod_mul_left_zero q F R S N H d2 V hq hF hR hH
    (poly_trunc_mono q F N V d1 (monus N d2) pos hV hd1m)

theorem poly_crtIdemR_mod_G [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G U d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U) :
    Γ ⊢[PRAAx] polyMod q F R S N G d1 (polyCrtIdemR q F R S N U G) ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  have hd2m : Γ ⊢[PRAAx] le d2 (monus N d1) :=
    crt_le_monus_add d1 d2 N
      (le_trans (le_add_right (d1 + d2) (d1 + d2)) (le_congr (crt_two_mul (d1 + d2)) (.eqRefl N) h2d))
  exact poly_mod_mul_left_zero q F R S N G d1 U hq hF hR hG
    (poly_trunc_mono q F N U d2 (monus N d1) pos hU hd2m)

theorem poly_crtIdemR_mod_H [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyMod q F R S N H d2 (polyCrtIdemR q F R S N U G) ≐ jetUnit q F R S N := by
  have pos := le_trans Common.one_le_two hq
  have hd1m : Γ ⊢[PRAAx] le d1 (monus N d2) :=
    crt_le_monus_add d2 d1 N
      (le_trans (le_add_right (d2 + d1) (d2 + d1))
        (le_congr (by ipra_ring : Γ ⊢[PRAAx] two * (d1 + d2) ≐ (d2 + d1) + (d2 + d1)) (.eqRefl N) h2d))
  have hV_m := poly_trunc_mono q F N V d1 (monus N d2) pos hV hd1m
  have hR_eq := poly_eq_sub_of_add_eq q F N (jetMul q F R S N U G) (jetMul q F R S N V H)
    (jetUnit q F R S N) pos (poly_mul_red q F R S N U G pos) (poly_mul_red q F R S N V H pos) hBez
  refine (poly_mod_congr q F R S N H d2 hR_eq).eqTrans ?_
  refine (poly_mod_sub q F R S N H d2 (jetUnit q F R S N) (jetMul q F R S N V H) hq hF hR hH
    (poly_mul_red q F R S N V H pos)).eqTrans ?_
  refine (poly_sub_congr q F N (poly_mod_unit q F R S N H d2 hq hF hR hH hd2)
    (poly_mod_mul_left_zero q F R S N H d2 V hq hF hR hH hV_m)).eqTrans ?_
  exact poly_sub_zero q F N (jetUnit q F R S N) pos (jet_unit_one q F R S N hq hF hR)

theorem poly_crtIdem_orth [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V) :
    let P := jetMul q F R S N G H
    let eL := polyCrtIdemL q F R S N V H
    let eR := polyCrtIdemR q F R S N U G
    Γ ⊢[PRAAx] polyModMul q F R S N P (d1 + d2) eL eR ≐ jetZero q F N := by
  intro P eL eR
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_sum_of_double d1 d2 N hG.andE₁ h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  have heL_t := poly_crtIdemL_trunc q F R S N d1 d2 V H pos hV hH.andE₂.andE₁
  have heR_t := poly_crtIdemR_trunc q F R S N d1 d2 U G pos hU hG.andE₂.andE₁
  have hUV_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N V U) (monus N (d1 + d2)) ≐
      jetMul q F R S N V U :=
    poly_trunc_mono q F N (jetMul q F R S N V U) (d1 + d2) (monus N (d1 + d2)) pos
      (poly_trunc_mul q F R S N V U d1 d2 pos hV hU)
      (crt_le_monus_of_double (d1 + d2) N h2d)
  have hfac : Γ ⊢[PRAAx] jetMul q F R S N eL eR ≐ jetMul q F R S N (jetMul q F R S N V U) P := by
    refine (jet_mul_assoc q F R S N V H (jetMul q F R S N U G) hq hF hR).eqTrans ?_
    refine (jet_mul_congr q F R S N (.eqRefl V)
      ((jet_mul_assoc q F R S N H U G hq hF hR).eqSymm.eqTrans
        ((jet_mul_congr q F R S N (jet_mul_comm q F R S N H U pos hF) (.eqRefl G)).eqTrans
          (jet_mul_assoc q F R S N U H G hq hF hR)))).eqTrans ?_
    exact (jet_mul_assoc q F R S N V U (jetMul q F R S N H G) hq hF hR).eqSymm.eqTrans
      (jet_mul_congr q F R S N (.eqRefl (jetMul q F R S N V U)) (jet_mul_comm q F R S N H G pos hF))
  exact (poly_modMul_eq_mod_of_trunc q F R S N P (d1 + d2) eL eR hq hF hR hP heL_t heR_t).eqTrans
    ((poly_mod_congr q F R S N P (d1 + d2) hfac).eqTrans
      (poly_mod_mul_left_zero q F R S N P (d1 + d2) (jetMul q F R S N V U) hq hF hR hP hUV_t))

theorem poly_crtIdemL_sq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    let P := jetMul q F R S N G H
    let eL := polyCrtIdemL q F R S N V H
    Γ ⊢[PRAAx] polyModMul q F R S N P (d1 + d2) eL eL ≐ eL := by
  intro P eL
  have pos := le_trans Common.one_le_two hq
  have hd12 : Γ ⊢[PRAAx] le one (d1 + d2) := le_trans hd1 (le_add_right d1 d2)
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_double_of_one (d1 + d2) N hd12 h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  let eR := polyCrtIdemR q F R S N U G
  have heL_t := poly_crtIdemL_trunc q F R S N d1 d2 V H pos hV hH.andE₂.andE₁
  have hsum := poly_crtIdem_sum q F R S N G H U V hBez
  have h1 : Γ ⊢[PRAAx] eL ≐ jetAdd q F N (polyModMul q F R S N P (d1 + d2) eL eL)
      (polyModMul q F R S N P (d1 + d2) eL eR) := by
    refine (poly_mod_eq_self_of_trunc q F R S N P (d1 + d2) eL hq hF hR hP heL_t).eqSymm.eqTrans ?_
    refine (poly_modMul_unit_right q F R S N P (d1 + d2) eL hq hF hR hP hd12).eqSymm.eqTrans ?_
    refine (poly_modMul_congr q F R S N P (d1 + d2) (.eqRefl eL) hsum.eqSymm).eqTrans ?_
    exact poly_modMul_add_right q F R S N P (d1 + d2) eL eL eR hq hF hR hP
  exact (h1.eqTrans ((jet_add_congr q F N (.eqRefl (polyModMul q F R S N P (d1 + d2) eL eL))
    (poly_crtIdem_orth q F R S N G H U V d1 d2 hq hF hR hG hH h2d hU hV)).eqTrans
    (poly_add_zero q F N (polyModMul q F R S N P (d1 + d2) eL eL) pos
      (poly_modMul_red q F R S N P (d1 + d2) eL eL hq hF hR hP)))).eqSymm

theorem poly_crtIdemR_sq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    let P := jetMul q F R S N G H
    let eR := polyCrtIdemR q F R S N U G
    Γ ⊢[PRAAx] polyModMul q F R S N P (d1 + d2) eR eR ≐ eR := by
  intro P eR
  have pos := le_trans Common.one_le_two hq
  have hd12 : Γ ⊢[PRAAx] le one (d1 + d2) := le_trans hd2 (le_add_left d2 d1)
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_double_of_one (d1 + d2) N hd12 h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  let eL := polyCrtIdemL q F R S N V H
  have heR_t := poly_crtIdemR_trunc q F R S N d1 d2 U G pos hU hG.andE₂.andE₁
  have hsum := poly_crtIdem_sum q F R S N G H U V hBez
  have h1 : Γ ⊢[PRAAx] eR ≐ jetAdd q F N (polyModMul q F R S N P (d1 + d2) eL eR)
      (polyModMul q F R S N P (d1 + d2) eR eR) := by
    refine (poly_mod_eq_self_of_trunc q F R S N P (d1 + d2) eR hq hF hR hP heR_t).eqSymm.eqTrans ?_
    refine (poly_modMul_unit_left q F R S N P (d1 + d2) eR hq hF hR hP hd12).eqSymm.eqTrans ?_
    refine (poly_modMul_congr q F R S N P (d1 + d2) hsum.eqSymm (.eqRefl eR)).eqTrans ?_
    exact poly_modMul_add_left q F R S N P (d1 + d2) eL eR eR hq hF hR hP
  exact (h1.eqTrans ((jet_add_congr q F N
    (poly_crtIdem_orth q F R S N G H U V d1 d2 hq hF hR hG hH h2d hU hV)
    (.eqRefl (polyModMul q F R S N P (d1 + d2) eR eR))).eqTrans
    (poly_zero_add q F N (polyModMul q F R S N P (d1 + d2) eR eR) pos
      (poly_modMul_red q F R S N P (d1 + d2) eR eR hq hF hR hP)))).eqSymm

/-- Constructive CRT reconstruction map `R[X]/(G) × R[X]/(H) -> R[X]/(G · H)`. -/
def polyCrt (q F R S N G H U V d1 d2 A B : PTm n) : PTm n :=
  polyMod q F R S N (jetMul q F R S N G H) (d1 + d2)
    (jetAdd q F N
      (jetMul q F R S N (polyMod q F R S N G d1 A) (polyCrtIdemL q F R S N V H))
      (jetMul q F R S N (polyMod q F R S N H d2 B) (polyCrtIdemR q F R S N U G)))
omit [Coefficients] in
ipra_subst polyCrt [subst_polyMod, subst_jetAdd, subst_jetMul, subst_polyCrtIdemL, subst_polyCrtIdemR]

theorem poly_crt_congr (q F R S N G H U V d1 d2 : PTm n) {A B A' B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2 A B ≐
      polyCrt q F R S N G H U V d1 d2 A' B' :=
  poly_mod_congr q F R S N (jetMul q F R S N G H) (d1 + d2)
    (jet_add_congr q F N
      (jet_mul_congr q F R S N (poly_mod_congr q F R S N G d1 hA) (.eqRefl (polyCrtIdemL q F R S N V H)))
      (jet_mul_congr q F R S N (poly_mod_congr q F R S N H d2 hB) (.eqRefl (polyCrtIdemR q F R S N U G))))

theorem poly_crt_mod_args [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2
        (polyMod q F R S N G d1 A) (polyMod q F R S N H d2 B) ≐
      polyCrt q F R S N G H U V d1 d2 A B :=
  poly_mod_congr q F R S N (jetMul q F R S N G H) (d1 + d2)
    (jet_add_congr q F N
      (jet_mul_congr q F R S N (poly_mod_idemp q F R S N G d1 A hq hF hR hG)
        (.eqRefl (polyCrtIdemL q F R S N V H)))
      (jet_mul_congr q F R S N (poly_mod_idemp q F R S N H d2 B hq hF hR hH)
        (.eqRefl (polyCrtIdemR q F R S N U G))))

theorem poly_crt_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd : Γ ⊢[PRAAx] lt (d1 + d2) N) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyCrt q F R S N G H U V d1 d2 A B) (d1 + d2) ≐
      polyCrt q F R S N G H U V d1 d2 A B :=
  poly_mod_trunc q F R S N (jetMul q F R S N G H) (d1 + d2)
    (jetAdd q F N
      (jetMul q F R S N (polyMod q F R S N G d1 A) (polyCrtIdemL q F R S N V H))
      (jetMul q F R S N (polyMod q F R S N H d2 B) (polyCrtIdemR q F R S N U G)))
    hq hF hR (poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hd)

theorem poly_crt_mod_G [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyMod q F R S N G d1 (polyCrt q F R S N G H U V d1 d2 A B) ≐
      polyMod q F R S N G d1 A := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    crt_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  let AG := polyMod q F R S N G d1 A
  let BH := polyMod q F R S N H d2 B
  let eL := polyCrtIdemL q F R S N V H
  let eR := polyCrtIdemR q F R S N U G
  have hAG_t := poly_mod_trunc q F R S N G d1 A hq hF hR hG
  have hBH_t := poly_mod_trunc q F R S N H d2 B hq hF hR hH
  have heL_t := poly_crtIdemL_trunc q F R S N d1 d2 V H pos hV hH.andE₂.andE₁
  have hd1_le : Γ ⊢[PRAAx] le (d1 + zero) (d1 + d2) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] d1 ≐ d1 + zero) (.eqRefl (d1 + d2)) (le_add_right d1 d2)
  have hd_L : Γ ⊢[PRAAx] le ((d1 + zero) + (d1 + d2)) N :=
    le_trans (Common.add_le_add hd1_le (le_refl (d1 + d2)))
      (le_congr (crt_two_mul (d1 + d2)) (.eqRefl N) h2d)
  refine (poly_mod_of_mul_factor q F R S N (jetMul q F R S N G H) G H (d1 + d2) d1 d2
    (jetAdd q F N (jetMul q F R S N AG eL) (jetMul q F R S N BH eR))
    hq hF hR hP hG hH.andE₂.andE₁ (.eqRefl (d1 + d2)) (.eqRefl (jetMul q F R S N G H))).eqTrans ?_
  refine (poly_mod_add q F R S N G d1 (jetMul q F R S N AG eL) (jetMul q F R S N BH eR) hq hF hR hG).eqTrans ?_
  have hL : Γ ⊢[PRAAx] polyMod q F R S N G d1 (jetMul q F R S N AG eL) ≐ AG := by
    refine (poly_mod_mul_eq_modMul q F R S N G d1 AG eL zero d2 hq hF hR hG
      ((poly_trunc_congr q F N (.eqRefl AG) (by ipra_ring : Γ ⊢[PRAAx] d1 + zero ≐ d1)).eqTrans hAG_t)
      heL_t hd_L).eqTrans ?_
    exact (poly_modMul_mod_right q F R S N G d1 AG eL hq hF hR hG).eqSymm.eqTrans
      ((poly_modMul_congr q F R S N G d1 (.eqRefl AG)
        (poly_crtIdemL_mod_G q F R S N G H U V d1 d2 hq hF hR hG hd1 h2d hU hBez)).eqTrans
        ((poly_modMul_unit_right q F R S N G d1 AG hq hF hR hG hd1).eqTrans
          (poly_mod_idemp q F R S N G d1 A hq hF hR hG)))
  have hR' : Γ ⊢[PRAAx] polyMod q F R S N G d1 (jetMul q F R S N BH eR) ≐ jetZero q F N := by
    have hfac : Γ ⊢[PRAAx] jetMul q F R S N BH eR ≐
        jetMul q F R S N (jetMul q F R S N BH U) G :=
      (jet_mul_assoc q F R S N BH U G hq hF hR).eqSymm
    have hBU_le : Γ ⊢[PRAAx] le (d2 + d2) (monus N d1) :=
      crt_le_monus_add d1 (d2 + d2) N
        (le_trans (le_add_right (d1 + (d2 + d2)) d1)
          (le_congr (by ipra_ring : Γ ⊢[PRAAx] two * (d1 + d2) ≐ (d1 + (d2 + d2)) + d1) (.eqRefl N) h2d))
    have hBU_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N BH U) (monus N d1) ≐
        jetMul q F R S N BH U :=
      poly_trunc_mono q F N (jetMul q F R S N BH U) (d2 + d2) (monus N d1) pos
        (poly_trunc_mul q F R S N BH U d2 d2 pos hBH_t hU) hBU_le
    exact (poly_mod_congr q F R S N G d1 hfac).eqTrans
      (poly_mod_mul_left_zero q F R S N G d1 (jetMul q F R S N BH U) hq hF hR hG hBU_t)
  exact (jet_add_congr q F N hL hR').eqTrans
    (poly_add_zero q F N AG pos (poly_mod_red q F R S N G d1 A hq hF hR hG))

theorem poly_crt_mod_H [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyMod q F R S N H d2 (polyCrt q F R S N G H U V d1 d2 A B) ≐
      polyMod q F R S N H d2 B := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N :=
    crt_lt_double_of_one (d1 + d2) N (le_trans hd2 (le_add_left d2 d1)) h2d
  have hP := poly_monic_mul q F R S N H G d2 d1 hq hF hR hH hG
    (lt_congr (add_comm d1 d2) (.eqRefl N) hdP)
  have hP_eq : Γ ⊢[PRAAx] jetMul q F R S N G H ≐ jetMul q F R S N H G :=
    jet_mul_comm q F R S N G H pos hF
  have hP_mon : Γ ⊢[PRAAx] polyMonic q F R S N (jetMul q F R S N G H) (d2 + d1) :=
    poly_monic_congr q F R S N (d2 + d1) hP_eq.eqSymm hP
  let AG := polyMod q F R S N G d1 A
  let BH := polyMod q F R S N H d2 B
  let eL := polyCrtIdemL q F R S N V H
  let eR := polyCrtIdemR q F R S N U G
  let Ssum := jetAdd q F N (jetMul q F R S N AG eL) (jetMul q F R S N BH eR)
  have hAG_t := poly_mod_trunc q F R S N G d1 A hq hF hR hG
  have hBH_t := poly_mod_trunc q F R S N H d2 B hq hF hR hH
  have heR_t := poly_crtIdemR_trunc q F R S N d1 d2 U G pos hU hG.andE₂.andE₁
  have hd2_le : Γ ⊢[PRAAx] le (d2 + zero) (d2 + d1) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] d2 ≐ d2 + zero) (.eqRefl (d2 + d1)) (le_add_right d2 d1)
  have hd_R : Γ ⊢[PRAAx] le ((d2 + zero) + (d2 + d1)) N :=
    le_trans (Common.add_le_add hd2_le (le_refl (d2 + d1)))
      (le_congr (by ipra_ring : Γ ⊢[PRAAx] two * (d1 + d2) ≐ (d2 + d1) + (d2 + d1)) (.eqRefl N) h2d)
  have hmod_swap : Γ ⊢[PRAAx] polyMod q F R S N (jetMul q F R S N G H) (d1 + d2) Ssum ≐
      polyMod q F R S N (jetMul q F R S N G H) (d2 + d1) Ssum := by
    have hd_eq : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := add_comm d1 d2
    have hm_eq : Γ ⊢[PRAAx] monus N (d1 + d2) ≐ monus N (d2 + d1) :=
      congrMonus (.eqRefl N) hd_eq
    have sp := poly_mod_spec_raw q F R S N (jetMul q F R S N G H) (d2 + d1) Ssum hq hF hR hP_mon
    have hP1 := poly_monic_congr_both q F R S N (.eqRefl (jetMul q F R S N G H)) hd_eq.eqSymm hP_mon
    exact (poly_mod_unique q F R S N (jetMul q F R S N G H)
      (polyModQuot q F R S N (jetMul q F R S N G H) (d2 + d1) Ssum)
      (polyMod q F R S N (jetMul q F R S N G H) (d2 + d1) Ssum)
      (d1 + d2) Ssum hq hF hR hP1
      ((poly_trunc_congr q F N (.eqRefl (polyModQuot q F R S N (jetMul q F R S N G H) (d2 + d1) Ssum)) hm_eq).eqTrans sp.andE₁)
      ((poly_trunc_congr q F N (.eqRefl (polyMod q F R S N (jetMul q F R S N G H) (d2 + d1) Ssum)) hd_eq).eqTrans sp.andE₂.andE₁)
      sp.andE₂.andE₂).andE₂
  refine (poly_mod_congr q F R S N H d2 hmod_swap).eqTrans ?_
  refine (poly_mod_of_mul_factor q F R S N (jetMul q F R S N G H) H G (d2 + d1) d2 d1 Ssum
    hq hF hR hP_mon hH hG.andE₂.andE₁ (.eqRefl (d2 + d1)) hP_eq).eqTrans ?_
  refine (poly_mod_add q F R S N H d2 (jetMul q F R S N AG eL) (jetMul q F R S N BH eR) hq hF hR hH).eqTrans ?_
  have hL : Γ ⊢[PRAAx] polyMod q F R S N H d2 (jetMul q F R S N AG eL) ≐ jetZero q F N := by
    have hfac : Γ ⊢[PRAAx] jetMul q F R S N AG eL ≐
        jetMul q F R S N (jetMul q F R S N AG V) H :=
      (jet_mul_assoc q F R S N AG V H hq hF hR).eqSymm
    have hAV_le : Γ ⊢[PRAAx] le (d1 + d1) (monus N d2) :=
      crt_le_monus_add d2 (d1 + d1) N
        (le_trans (le_add_right (d2 + (d1 + d1)) d2)
          (le_congr (by ipra_ring : Γ ⊢[PRAAx] two * (d1 + d2) ≐ (d2 + (d1 + d1)) + d2) (.eqRefl N) h2d))
    have hAV_t : Γ ⊢[PRAAx] polyTrunc q F N (jetMul q F R S N AG V) (monus N d2) ≐
        jetMul q F R S N AG V :=
      poly_trunc_mono q F N (jetMul q F R S N AG V) (d1 + d1) (monus N d2) pos
        (poly_trunc_mul q F R S N AG V d1 d1 pos hAG_t hV) hAV_le
    exact (poly_mod_congr q F R S N H d2 hfac).eqTrans
      (poly_mod_mul_left_zero q F R S N H d2 (jetMul q F R S N AG V) hq hF hR hH hAV_t)
  have hR' : Γ ⊢[PRAAx] polyMod q F R S N H d2 (jetMul q F R S N BH eR) ≐ BH := by
    refine (poly_mod_mul_eq_modMul q F R S N H d2 BH eR zero d1 hq hF hR hH
      ((poly_trunc_congr q F N (.eqRefl BH) (by ipra_ring : Γ ⊢[PRAAx] d2 + zero ≐ d2)).eqTrans hBH_t)
      ((poly_trunc_congr q F N (.eqRefl eR) (add_comm d2 d1)).eqTrans heR_t)
      hd_R).eqTrans ?_
    exact (poly_modMul_mod_right q F R S N H d2 BH eR hq hF hR hH).eqSymm.eqTrans
      ((poly_modMul_congr q F R S N H d2 (.eqRefl BH)
        (poly_crtIdemR_mod_H q F R S N G H U V d1 d2 hq hF hR hH hd2 h2d hV hBez)).eqTrans
        ((poly_modMul_unit_right q F R S N H d2 BH hq hF hR hH hd2).eqTrans
          (poly_mod_idemp q F R S N H d2 B hq hF hR hH)))
  exact (jet_add_congr q F N hL hR').eqTrans
    (poly_zero_add q F N BH pos (poly_mod_red q F R S N H d2 B hq hF hR hH))

/-- CRT uniqueness: congruences modulo `G` and `H` determine a unique class modulo `G · H`. -/
theorem poly_crt_unique [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hmG : Γ ⊢[PRAAx] polyMod q F R S N G d1 X ≐ polyMod q F R S N G d1 Y)
    (hmH : Γ ⊢[PRAAx] polyMod q F R S N H d2 X ≐ polyMod q F R S N H d2 Y) :
    Γ ⊢[PRAAx] polyMod q F R S N (jetMul q F R S N G H) (d1 + d2) X ≐
      polyMod q F R S N (jetMul q F R S N G H) (d1 + d2) Y := by
  have pos := le_trans Common.one_le_two hq
  let P := jetMul q F R S N G H
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_sum_of_double d1 d2 N hG.andE₁ h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  let XP := polyMod q F R S N P (d1 + d2) X
  let YP := polyMod q F R S N P (d1 + d2) Y
  let D := polySub q F N XP YP
  have hXP_red := poly_mod_red q F R S N P (d1 + d2) X hq hF hR hP
  have hYP_red := poly_mod_red q F R S N P (d1 + d2) Y hq hF hR hP
  have hD_tr : Γ ⊢[PRAAx] polyTrunc q F N D (d1 + d2) ≐ D :=
    poly_trunc_sub q F N XP YP (d1 + d2) pos
      (poly_mod_trunc q F R S N P (d1 + d2) X hq hF hR hP)
      (poly_mod_trunc q F R S N P (d1 + d2) Y hq hF hR hP)
  have hDG_zero : Γ ⊢[PRAAx] polyMod q F R S N G d1 D ≐ jetZero q F N := by
    refine (poly_mod_sub q F R S N G d1 XP YP hq hF hR hG hYP_red).eqTrans ?_
    have hX := (poly_mod_of_mul_factor q F R S N P G H (d1 + d2) d1 d2 X hq hF hR hP hG
      hH.andE₂.andE₁ (.eqRefl (d1 + d2)) (.eqRefl P)).eqTrans hmG
    have hY := poly_mod_of_mul_factor q F R S N P G H (d1 + d2) d1 d2 Y hq hF hR hP hG
      hH.andE₂.andE₁ (.eqRefl (d1 + d2)) (.eqRefl P)
    exact (poly_sub_congr q F N hX hY).eqTrans
      (poly_sub_self q F N (polyMod q F R S N G d1 Y) pos (poly_mod_red q F R S N G d1 Y hq hF hR hG))
  have hDH_zero : Γ ⊢[PRAAx] polyMod q F R S N H d2 D ≐ jetZero q F N := by
    refine (poly_mod_sub q F R S N H d2 XP YP hq hF hR hH hYP_red).eqTrans ?_
    have hP_eq : Γ ⊢[PRAAx] P ≐ jetMul q F R S N H G := jet_mul_comm q F R S N G H pos hF
    have hP_sw : Γ ⊢[PRAAx] polyMonic q F R S N P (d2 + d1) :=
      poly_monic_congr_both q F R S N (.eqRefl P) (add_comm d1 d2) hP
    have hXP_sw : Γ ⊢[PRAAx] XP ≐ polyMod q F R S N P (d2 + d1) X := by
      have sp := poly_mod_spec_raw q F R S N P (d2 + d1) X hq hF hR hP_sw
      have hd_eq : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := add_comm d1 d2
      exact (poly_mod_unique q F R S N P
        (polyModQuot q F R S N P (d2 + d1) X) (polyMod q F R S N P (d2 + d1) X)
        (d1 + d2) X hq hF hR hP
        ((poly_trunc_congr q F N (.eqRefl (polyModQuot q F R S N P (d2 + d1) X))
          (congrMonus (.eqRefl N) hd_eq)).eqTrans sp.andE₁)
        ((poly_trunc_congr q F N (.eqRefl (polyMod q F R S N P (d2 + d1) X)) hd_eq).eqTrans sp.andE₂.andE₁)
        sp.andE₂.andE₂).andE₂
    have hYP_sw : Γ ⊢[PRAAx] YP ≐ polyMod q F R S N P (d2 + d1) Y := by
      have sp := poly_mod_spec_raw q F R S N P (d2 + d1) Y hq hF hR hP_sw
      have hd_eq : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := add_comm d1 d2
      exact (poly_mod_unique q F R S N P
        (polyModQuot q F R S N P (d2 + d1) Y) (polyMod q F R S N P (d2 + d1) Y)
        (d1 + d2) Y hq hF hR hP
        ((poly_trunc_congr q F N (.eqRefl (polyModQuot q F R S N P (d2 + d1) Y))
          (congrMonus (.eqRefl N) hd_eq)).eqTrans sp.andE₁)
        ((poly_trunc_congr q F N (.eqRefl (polyMod q F R S N P (d2 + d1) Y)) hd_eq).eqTrans sp.andE₂.andE₁)
        sp.andE₂.andE₂).andE₂
    have hX := (poly_mod_congr q F R S N H d2 hXP_sw).eqTrans
      ((poly_mod_of_mul_factor q F R S N P H G (d2 + d1) d2 d1 X hq hF hR hP_sw hH
        hG.andE₂.andE₁ (.eqRefl (d2 + d1)) hP_eq).eqTrans hmH)
    have hY := (poly_mod_congr q F R S N H d2 hYP_sw).eqTrans
      (poly_mod_of_mul_factor q F R S N P H G (d2 + d1) d2 d1 Y hq hF hR hP_sw hH
        hG.andE₂.andE₁ (.eqRefl (d2 + d1)) hP_eq)
    exact (poly_sub_congr q F N hX hY).eqTrans
      (poly_sub_self q F N (polyMod q F R S N H d2 Y) pos (poly_mod_red q F R S N H d2 Y hq hF hR hH))
  have hD_red := poly_red_of_trunc q F N D (d1 + d2) pos hD_tr
  let QG := polyModQuot q F R S N G d1 D
  let QH := polyModQuot q F R S N H d2 D
  have hD_G := poly_mod_zero_iff_div q F R S N G d1 D hq hF hR hG hD_red hDG_zero
  have hD_H := poly_mod_zero_iff_div q F R S N H d2 D hq hF hR hH hD_red hDH_zero
  have hQG_t : Γ ⊢[PRAAx] polyTrunc q F N QG d2 ≐ QG :=
    poly_modQuot_trunc_of_trunc q F R S N G d1 D d2 hq hF hR hG hD_tr
      (le_trans (le_add_right (d1 + d2) (d1 + d2)) (le_congr (crt_two_mul (d1 + d2)) (.eqRefl N) h2d))
  have hQH_t : Γ ⊢[PRAAx] polyTrunc q F N QH d1 ≐ QH :=
    poly_modQuot_trunc_of_trunc q F R S N H d2 D d1 hq hF hR hH
      ((poly_trunc_congr q F N (.eqRefl D) (add_comm d2 d1)).eqTrans hD_tr)
      (le_trans (le_add_right (d2 + d1) (d2 + d1))
        (le_congr (by ipra_ring : Γ ⊢[PRAAx] two * (d1 + d2) ≐ (d2 + d1) + (d2 + d1)) (.eqRefl N) h2d))
  let K := jetAdd q F N (jetMul q F R S N QH U) (jetMul q F R S N QG V)
  have hK_t : Γ ⊢[PRAAx] polyTrunc q F N K (monus N (d1 + d2)) ≐ K := by
    refine poly_trunc_mono q F N K (d1 + d2) (monus N (d1 + d2)) pos ?_ (crt_le_monus_of_double (d1 + d2) N h2d)
    exact poly_trunc_add q F N (jetMul q F R S N QH U) (jetMul q F R S N QG V) (d1 + d2) pos
      (poly_trunc_mul q F R S N QH U d1 d2 pos hQH_t hU)
      ((poly_trunc_congr q F N (.eqRefl (jetMul q F R S N QG V)) (add_comm d1 d2)).eqTrans
        (poly_trunc_mul q F R S N QG V d2 d1 pos hQG_t hV))
  have hD_P : Γ ⊢[PRAAx] D ≐ jetMul q F R S N K P := by
    refine (poly_mul_unit_of_red q F R S N D hq hF hR hD_red).eqSymm.eqTrans ?_
    refine (jet_mul_congr q F R S N (.eqRefl D) hBez.eqSymm).eqTrans ?_
    refine (jet_mul_add q F R S N D (jetMul q F R S N U G) (jetMul q F R S N V H) pos).eqTrans ?_
    have h1 : Γ ⊢[PRAAx] jetMul q F R S N D (jetMul q F R S N U G) ≐
        jetMul q F R S N (jetMul q F R S N QH U) P := by
      refine (jet_mul_congr q F R S N hD_H (.eqRefl (jetMul q F R S N U G))).eqTrans ?_
      refine (jet_mul_assoc q F R S N QH H (jetMul q F R S N U G) hq hF hR).eqTrans ?_
      refine (jet_mul_congr q F R S N (.eqRefl QH)
        ((jet_mul_assoc q F R S N H U G hq hF hR).eqSymm.eqTrans
          ((jet_mul_congr q F R S N (jet_mul_comm q F R S N H U pos hF) (.eqRefl G)).eqTrans
            (jet_mul_assoc q F R S N U H G hq hF hR)))).eqTrans ?_
      exact (jet_mul_assoc q F R S N QH U (jetMul q F R S N H G) hq hF hR).eqSymm.eqTrans
        (jet_mul_congr q F R S N (.eqRefl (jetMul q F R S N QH U)) (jet_mul_comm q F R S N H G pos hF))
    have h2 : Γ ⊢[PRAAx] jetMul q F R S N D (jetMul q F R S N V H) ≐
        jetMul q F R S N (jetMul q F R S N QG V) P := by
      refine (jet_mul_congr q F R S N hD_G (.eqRefl (jetMul q F R S N V H))).eqTrans ?_
      refine (jet_mul_assoc q F R S N QG G (jetMul q F R S N V H) hq hF hR).eqTrans ?_
      refine (jet_mul_congr q F R S N (.eqRefl QG)
        ((jet_mul_assoc q F R S N G V H hq hF hR).eqSymm.eqTrans
          ((jet_mul_congr q F R S N (jet_mul_comm q F R S N G V pos hF) (.eqRefl H)).eqTrans
            (jet_mul_assoc q F R S N V G H hq hF hR)))).eqTrans ?_
      exact (jet_mul_assoc q F R S N QG V P hq hF hR).eqSymm
    exact (jet_add_congr q F N h1 h2).eqTrans (jet_add_mul q F R S N (jetMul q F R S N QH U) (jetMul q F R S N QG V) P pos).eqSymm
  have hD_zero : Γ ⊢[PRAAx] D ≐ jetZero q F N :=
    (poly_mod_eq_self_of_trunc q F R S N P (d1 + d2) D hq hF hR hP hD_tr).eqSymm.eqTrans
      ((poly_mod_congr q F R S N P (d1 + d2) hD_P).eqTrans
        (poly_mod_mul_left_zero q F R S N P (d1 + d2) K hq hF hR hP hK_t))
  exact poly_eq_of_sub_zero q F N XP YP pos hXP_red hYP_red hD_zero

theorem poly_crt_roundtrip [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2 X X ≐
      polyMod q F R S N (jetMul q F R S N G H) (d1 + d2) X := by
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  refine (poly_mod_eq_self_of_trunc q F R S N (jetMul q F R S N G H) (d1 + d2)
    (polyCrt q F R S N G H U V d1 d2 X X) hq hF hR hP
    (poly_crt_trunc q F R S N G H U V d1 d2 X X hq hF hR hG hH hdP)).eqSymm.eqTrans ?_
  exact poly_crt_unique q F R S N G H U V d1 d2 (polyCrt q F R S N G H U V d1 d2 X X) X
    hq hF hR hG hH h2d hU hV hBez
    (poly_crt_mod_G q F R S N G H U V d1 d2 X X hq hF hR hG hH hd1 h2d hU hV hBez)
    (poly_crt_mod_H q F R S N G H U V d1 d2 X X hq hF hR hG hH hd2 h2d hU hV hBez)

theorem poly_crt_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2 (jetZero q F N) (jetZero q F N) ≐ jetZero q F N := by
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  exact (poly_crt_roundtrip q F R S N G H U V d1 d2 (jetZero q F N) hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqTrans
    (poly_mod_zero q F R S N (jetMul q F R S N G H) (d1 + d2) hq hF hR hP)

theorem poly_crt_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2 (jetUnit q F R S N) (jetUnit q F R S N) ≐
      jetUnit q F R S N := by
  have hd12 : Γ ⊢[PRAAx] le one (d1 + d2) := le_trans hd1 (le_add_right d1 d2)
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_double_of_one (d1 + d2) N hd12 h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  exact (poly_crt_roundtrip q F R S N G H U V d1 d2 (jetUnit q F R S N) hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqTrans
    (poly_mod_unit q F R S N (jetMul q F R S N G H) (d1 + d2) hq hF hR hP hd12)

theorem poly_crt_add [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A1 B1 A2 B2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2 (jetAdd q F N A1 A2) (jetAdd q F N B1 B2) ≐
      jetAdd q F N (polyCrt q F R S N G H U V d1 d2 A1 B1)
        (polyCrt q F R S N G H U V d1 d2 A2 B2) := by
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  let L := polyCrt q F R S N G H U V d1 d2 (jetAdd q F N A1 A2) (jetAdd q F N B1 B2)
  let C1 := polyCrt q F R S N G H U V d1 d2 A1 B1
  let C2 := polyCrt q F R S N G H U V d1 d2 A2 B2
  have hL_mod : Γ ⊢[PRAAx] polyMod q F R S N (jetMul q F R S N G H) (d1 + d2) L ≐ L :=
    poly_mod_eq_self_of_trunc q F R S N (jetMul q F R S N G H) (d1 + d2) L hq hF hR hP
      (poly_crt_trunc q F R S N G H U V d1 d2 (jetAdd q F N A1 A2) (jetAdd q F N B1 B2)
        hq hF hR hG hH hdP)
  have hR_mod : Γ ⊢[PRAAx] polyMod q F R S N (jetMul q F R S N G H) (d1 + d2) (jetAdd q F N C1 C2) ≐
      jetAdd q F N C1 C2 :=
    poly_mod_eq_self_of_trunc q F R S N (jetMul q F R S N G H) (d1 + d2) (jetAdd q F N C1 C2) hq hF hR hP
      (poly_trunc_add q F N C1 C2 (d1 + d2) (le_trans Common.one_le_two hq)
        (poly_crt_trunc q F R S N G H U V d1 d2 A1 B1 hq hF hR hG hH hdP)
        (poly_crt_trunc q F R S N G H U V d1 d2 A2 B2 hq hF hR hG hH hdP))
  have hmG : Γ ⊢[PRAAx] polyMod q F R S N G d1 L ≐ polyMod q F R S N G d1 (jetAdd q F N C1 C2) :=
    (poly_crt_mod_G q F R S N G H U V d1 d2 (jetAdd q F N A1 A2) (jetAdd q F N B1 B2) hq hF hR hG hH hd1 h2d hU hV hBez).eqTrans
      ((poly_mod_add q F R S N G d1 A1 A2 hq hF hR hG).eqTrans
        ((jet_add_congr q F N
          (poly_crt_mod_G q F R S N G H U V d1 d2 A1 B1 hq hF hR hG hH hd1 h2d hU hV hBez).eqSymm
          (poly_crt_mod_G q F R S N G H U V d1 d2 A2 B2 hq hF hR hG hH hd1 h2d hU hV hBez).eqSymm).eqTrans
          (poly_mod_add q F R S N G d1 C1 C2 hq hF hR hG).eqSymm))
  have hmH : Γ ⊢[PRAAx] polyMod q F R S N H d2 L ≐ polyMod q F R S N H d2 (jetAdd q F N C1 C2) :=
    (poly_crt_mod_H q F R S N G H U V d1 d2 (jetAdd q F N A1 A2) (jetAdd q F N B1 B2) hq hF hR hG hH hd2 h2d hU hV hBez).eqTrans
      ((poly_mod_add q F R S N H d2 B1 B2 hq hF hR hH).eqTrans
        ((jet_add_congr q F N
          (poly_crt_mod_H q F R S N G H U V d1 d2 A1 B1 hq hF hR hG hH hd2 h2d hU hV hBez).eqSymm
          (poly_crt_mod_H q F R S N G H U V d1 d2 A2 B2 hq hF hR hG hH hd2 h2d hU hV hBez).eqSymm).eqTrans
          (poly_mod_add q F R S N H d2 C1 C2 hq hF hR hH).eqSymm))
  exact hL_mod.eqSymm.eqTrans ((poly_crt_unique q F R S N G H U V d1 d2 L (jetAdd q F N C1 C2)
    hq hF hR hG hH h2d hU hV hBez hmG hmH).eqTrans hR_mod)

theorem poly_crt_neg [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2 (polyNeg q F N A) (polyNeg q F N B) ≐
      polyNeg q F N (polyCrt q F R S N G H U V d1 d2 A B) := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  let C := polyCrt q F R S N G H U V d1 d2 A B
  let CN := polyCrt q F R S N G H U V d1 d2 (polyNeg q F N A) (polyNeg q F N B)
  have hsum : Γ ⊢[PRAAx] jetAdd q F N CN C ≐ jetZero q F N :=
    (poly_crt_add q F R S N G H U V d1 d2 (polyNeg q F N A) (polyNeg q F N B) A B hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqSymm.eqTrans
      ((poly_crt_congr q F R S N G H U V d1 d2
        ((jet_add_comm q F N (polyNeg q F N A) A).eqTrans (poly_add_neg q F N A pos hA))
        ((jet_add_comm q F N (polyNeg q F N B) B).eqTrans (poly_add_neg q F N B pos hB))).eqTrans
        (poly_crt_zero q F R S N G H U V d1 d2 hq hF hR hG hH hd1 hd2 h2d hU hV hBez))
  exact (poly_eq_sub_of_add_eq q F N CN C (jetZero q F N) pos
    (poly_mod_red q F R S N (jetMul q F R S N G H) (d1 + d2)
      (jetAdd q F N
        (jetMul q F R S N (polyMod q F R S N G d1 (polyNeg q F N A)) (polyCrtIdemL q F R S N V H))
        (jetMul q F R S N (polyMod q F R S N H d2 (polyNeg q F N B)) (polyCrtIdemR q F R S N U G)))
      hq hF hR hP)
    (poly_mod_red q F R S N (jetMul q F R S N G H) (d1 + d2)
      (jetAdd q F N
        (jetMul q F R S N (polyMod q F R S N G d1 A) (polyCrtIdemL q F R S N V H))
        (jetMul q F R S N (polyMod q F R S N H d2 B) (polyCrtIdemR q F R S N U G)))
      hq hF hR hP) hsum).eqTrans (poly_zero_sub q F N C pos)

theorem poly_crt_sub [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A1 B1 A2 B2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hA2 : Γ ⊢[PRAAx] jetScale q F N one A2 ≐ A2)
    (hB2 : Γ ⊢[PRAAx] jetScale q F N one B2 ≐ B2) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2 (polySub q F N A1 A2) (polySub q F N B1 B2) ≐
      polySub q F N (polyCrt q F R S N G H U V d1 d2 A1 B1)
        (polyCrt q F R S N G H U V d1 d2 A2 B2) :=
  (poly_crt_add q F R S N G H U V d1 d2 A1 B1 (polyNeg q F N A2) (polyNeg q F N B2)
    hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqTrans
    (jet_add_congr q F N (.eqRefl (polyCrt q F R S N G H U V d1 d2 A1 B1))
      (poly_crt_neg q F R S N G H U V d1 d2 A2 B2 hq hF hR hG hH hd1 hd2 h2d hU hV hBez hA2 hB2))

theorem poly_crt_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 z A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2 (jetAct q F R S N z A) (jetAct q F R S N z B) ≐
      jetAct q F R S N z (polyCrt q F R S N G H U V d1 d2 A B) := by
  have pos := le_trans Common.one_le_two hq
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  let L := polyCrt q F R S N G H U V d1 d2 (jetAct q F R S N z A) (jetAct q F R S N z B)
  let Rm := jetAct q F R S N z (polyCrt q F R S N G H U V d1 d2 A B)
  have hL_mod : Γ ⊢[PRAAx] polyMod q F R S N (jetMul q F R S N G H) (d1 + d2) L ≐ L :=
    poly_mod_eq_self_of_trunc q F R S N (jetMul q F R S N G H) (d1 + d2) L hq hF hR hP
      (poly_crt_trunc q F R S N G H U V d1 d2 (jetAct q F R S N z A) (jetAct q F R S N z B)
        hq hF hR hG hH hdP)
  have hR_mod : Γ ⊢[PRAAx] polyMod q F R S N (jetMul q F R S N G H) (d1 + d2) Rm ≐ Rm :=
    poly_mod_eq_self_of_trunc q F R S N (jetMul q F R S N G H) (d1 + d2) Rm hq hF hR hP
      (poly_trunc_act q F R S N z (polyCrt q F R S N G H U V d1 d2 A B) (d1 + d2) pos
        (poly_crt_trunc q F R S N G H U V d1 d2 A B hq hF hR hG hH hdP))
  have hmG : Γ ⊢[PRAAx] polyMod q F R S N G d1 L ≐ polyMod q F R S N G d1 Rm :=
    (poly_crt_mod_G q F R S N G H U V d1 d2 (jetAct q F R S N z A) (jetAct q F R S N z B)
      hq hF hR hG hH hd1 h2d hU hV hBez).eqTrans
      ((poly_mod_act q F R S N G d1 z A hq hF hR hG).eqTrans
        ((jet_act_congr q F R S N (.eqRefl z)
          (poly_crt_mod_G q F R S N G H U V d1 d2 A B hq hF hR hG hH hd1 h2d hU hV hBez).eqSymm).eqTrans
          (poly_mod_act q F R S N G d1 z (polyCrt q F R S N G H U V d1 d2 A B) hq hF hR hG).eqSymm))
  have hmH : Γ ⊢[PRAAx] polyMod q F R S N H d2 L ≐ polyMod q F R S N H d2 Rm :=
    (poly_crt_mod_H q F R S N G H U V d1 d2 (jetAct q F R S N z A) (jetAct q F R S N z B)
      hq hF hR hG hH hd2 h2d hU hV hBez).eqTrans
      ((poly_mod_act q F R S N H d2 z B hq hF hR hH).eqTrans
        ((jet_act_congr q F R S N (.eqRefl z)
          (poly_crt_mod_H q F R S N G H U V d1 d2 A B hq hF hR hG hH hd2 h2d hU hV hBez).eqSymm).eqTrans
          (poly_mod_act q F R S N H d2 z (polyCrt q F R S N G H U V d1 d2 A B) hq hF hR hH).eqSymm))
  exact hL_mod.eqSymm.eqTrans ((poly_crt_unique q F R S N G H U V d1 d2 L Rm hq hF hR hG hH h2d hU hV hBez hmG hmH).eqTrans hR_mod)

theorem poly_crt_scale [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 a A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2 (jetScale q F N a A) (jetScale q F N a B) ≐
      jetScale q F N a (polyCrt q F R S N G H U V d1 d2 A B) := by
  refine (poly_crt_congr q F R S N G H U V d1 d2
    (poly_act_scale_unit q F R S N a A hq hF hR).eqSymm
    (poly_act_scale_unit q F R S N a B hq hF hR).eqSymm).eqTrans ?_
  exact (poly_crt_act q F R S N G H U V d1 d2 (coeffScale q F a (coeffUnit q F R S)) A B
    hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqTrans
    (poly_act_scale_unit q F R S N a (polyCrt q F R S N G H U V d1 d2 A B) hq hF hR)

/-- Multiplicativity of CRT: `R[X]/(G·H) ≅ R[X]/(G) × R[X]/(H)`. -/
theorem poly_crt_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A1 B1 A2 B2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2
        (polyModMul q F R S N G d1 A1 A2) (polyModMul q F R S N H d2 B1 B2) ≐
      polyModMul q F R S N (jetMul q F R S N G H) (d1 + d2)
        (polyCrt q F R S N G H U V d1 d2 A1 B1)
        (polyCrt q F R S N G H U V d1 d2 A2 B2) := by
  let P := jetMul q F R S N G H
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_double_of_one (d1 + d2) N (le_trans hd1 (le_add_right d1 d2)) h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  have hP_sw : Γ ⊢[PRAAx] polyMonic q F R S N P (d2 + d1) :=
    poly_monic_congr_both q F R S N (.eqRefl P) (add_comm d1 d2) hP
  have h2sw : Γ ⊢[PRAAx] le (two * (d2 + d1)) N :=
    le_congr (congrMul (.eqRefl two) (add_comm d1 d2)) (.eqRefl N) h2d
  let AGm := polyModMul q F R S N G d1 A1 A2
  let BHm := polyModMul q F R S N H d2 B1 B2
  let lhs := polyCrt q F R S N G H U V d1 d2 AGm BHm
  let C1 := polyCrt q F R S N G H U V d1 d2 A1 B1
  let C2 := polyCrt q F R S N G H U V d1 d2 A2 B2
  let M := polyModMul q F R S N P (d1 + d2) C1 C2
  have hM_mod : Γ ⊢[PRAAx] polyMod q F R S N P (d1 + d2) M ≐ M :=
    poly_mod_eq_self_of_trunc q F R S N P (d1 + d2) M hq hF hR hP
      (poly_modMul_trunc q F R S N P (d1 + d2) C1 C2 hq hF hR hP)
  have hL_mod : Γ ⊢[PRAAx] polyMod q F R S N P (d1 + d2) lhs ≐ lhs :=
    poly_mod_eq_self_of_trunc q F R S N P (d1 + d2) lhs hq hF hR hP
      (poly_crt_trunc q F R S N G H U V d1 d2 AGm BHm hq hF hR hG hH hdP)
  have hmG : Γ ⊢[PRAAx] polyMod q F R S N G d1 lhs ≐ polyMod q F R S N G d1 M := by
    refine (poly_crt_mod_G q F R S N G H U V d1 d2 AGm BHm hq hF hR hG hH hd1 h2d hU hV hBez).eqTrans ?_
    refine (poly_modMul_mod_self q F R S N G d1 A1 A2 hq hF hR hG).eqTrans ?_
    refine (poly_modMul_mod_right q F R S N G d1 A1 A2 hq hF hR hG).eqSymm.eqTrans ?_
    refine (poly_modMul_mod_left q F R S N G d1 A1 (polyMod q F R S N G d1 A2) hq hF hR hG).eqSymm.eqTrans ?_
    refine (poly_modMul_congr q F R S N G d1
      (poly_crt_mod_G q F R S N G H U V d1 d2 A1 B1 hq hF hR hG hH hd1 h2d hU hV hBez).eqSymm
      (poly_crt_mod_G q F R S N G H U V d1 d2 A2 B2 hq hF hR hG hH hd1 h2d hU hV hBez).eqSymm).eqTrans ?_
    refine (poly_modMul_mod_left q F R S N G d1 C1 (polyMod q F R S N G d1 C2) hq hF hR hG).eqTrans ?_
    refine (poly_modMul_mod_right q F R S N G d1 C1 C2 hq hF hR hG).eqTrans ?_
    exact (poly_modMul_of_mul_factor q F R S N P G H (d1 + d2) d1 d2 C1 C2 hq hF hR hP hG
      hH.andE₂.andE₁ (.eqRefl (d1 + d2)) (.eqRefl P) h2d).eqSymm
  have hmH : Γ ⊢[PRAAx] polyMod q F R S N H d2 lhs ≐ polyMod q F R S N H d2 M := by
    have pos := le_trans Common.one_le_two hq
    have hP_eq : Γ ⊢[PRAAx] P ≐ jetMul q F R S N H G := jet_mul_comm q F R S N G H pos hF
    have hsw (X : PTm n) : Γ ⊢[PRAAx] polyMod q F R S N P (d1 + d2) X ≐
        polyMod q F R S N P (d2 + d1) X := by
      have sp := poly_mod_spec_raw q F R S N P (d2 + d1) X hq hF hR hP_sw
      have hd_eq : Γ ⊢[PRAAx] d1 + d2 ≐ d2 + d1 := add_comm d1 d2
      exact (poly_mod_unique q F R S N P
        (polyModQuot q F R S N P (d2 + d1) X) (polyMod q F R S N P (d2 + d1) X)
        (d1 + d2) X hq hF hR hP
        ((poly_trunc_congr q F N (.eqRefl (polyModQuot q F R S N P (d2 + d1) X))
          (congrMonus (.eqRefl N) hd_eq)).eqTrans sp.andE₁)
        ((poly_trunc_congr q F N (.eqRefl (polyMod q F R S N P (d2 + d1) X)) hd_eq).eqTrans sp.andE₂.andE₁)
        sp.andE₂.andE₂).andE₂
    have hM_sw : Γ ⊢[PRAAx] M ≐ polyModMul q F R S N P (d2 + d1) C1 C2 :=
      (hsw (jetMul q F R S N (polyMod q F R S N P (d1 + d2) C1) (polyMod q F R S N P (d1 + d2) C2))).eqTrans
        (poly_mod_congr q F R S N P (d2 + d1) (jet_mul_congr q F R S N (hsw C1) (hsw C2)))
    refine (poly_crt_mod_H q F R S N G H U V d1 d2 AGm BHm hq hF hR hG hH hd2 h2d hU hV hBez).eqTrans ?_
    refine (poly_modMul_mod_self q F R S N H d2 B1 B2 hq hF hR hH).eqTrans ?_
    refine (poly_modMul_mod_right q F R S N H d2 B1 B2 hq hF hR hH).eqSymm.eqTrans ?_
    refine (poly_modMul_mod_left q F R S N H d2 B1 (polyMod q F R S N H d2 B2) hq hF hR hH).eqSymm.eqTrans ?_
    refine (poly_modMul_congr q F R S N H d2
      (poly_crt_mod_H q F R S N G H U V d1 d2 A1 B1 hq hF hR hG hH hd2 h2d hU hV hBez).eqSymm
      (poly_crt_mod_H q F R S N G H U V d1 d2 A2 B2 hq hF hR hG hH hd2 h2d hU hV hBez).eqSymm).eqTrans ?_
    refine (poly_modMul_mod_left q F R S N H d2 C1 (polyMod q F R S N H d2 C2) hq hF hR hH).eqTrans ?_
    refine (poly_modMul_mod_right q F R S N H d2 C1 C2 hq hF hR hH).eqTrans ?_
    exact ((poly_modMul_of_mul_factor q F R S N P H G (d2 + d1) d2 d1 C1 C2 hq hF hR hP_sw hH
      hG.andE₂.andE₁ (.eqRefl (d2 + d1)) hP_eq h2sw).eqSymm).eqTrans
      (poly_mod_congr q F R S N H d2 hM_sw.eqSymm)
  exact hL_mod.eqSymm.eqTrans ((poly_crt_unique q F R S N G H U V d1 d2 lhs M
    hq hF hR hG hH h2d hU hV hBez hmG hmH).eqTrans hM_mod)

theorem poly_crt_pow [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyCrt q F R S N G H U V d1 d2
        (polyModPow q F R S N G d1 A m) (polyModPow q F R S N H d2 B m) ≐
      polyModPow q F R S N (jetMul q F R S N G H) (d1 + d2) (polyCrt q F R S N G H U V d1 d2 A B) m := by
  have hd12 : Γ ⊢[PRAAx] le one (d1 + d2) := le_trans hd1 (le_add_right d1 d2)
  have hdP : Γ ⊢[PRAAx] lt (d1 + d2) N := crt_lt_double_of_one (d1 + d2) N hd12 h2d
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hdP
  ipra_induct m using [subst_polyCrt, subst_polyModPow, subst_jetMul]
  · refine (poly_crt_congr q F R S N G H U V d1 d2
      (poly_modPow_zero_of_one q F R S N G d1 A hq hF hR hG hd1)
      (poly_modPow_zero_of_one q F R S N H d2 B hq hF hR hH hd2)).eqTrans ?_
    exact (poly_crt_unit q F R S N G H U V d1 d2 hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqTrans
      (poly_modPow_zero_of_one q F R S N (jetMul q F R S N G H) (d1 + d2)
        (polyCrt q F R S N G H U V d1 d2 A B) hq hF hR hP hd12).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG, hH, hd1, hd2, h2d, hU, hV, hBez]
      using [subst_polyCrt, subst_polyModPow, subst_jetMul]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, H, U, V, d1, d2, A, B]
    refine (poly_crt_congr q' F' R' S' N' G' H' U' V' d1' d2'
      (poly_modPow_succ q' F' R' S' N' G' d1' A' m')
      (poly_modPow_succ q' F' R' S' N' H' d2' B' m')).eqTrans ?_
    refine (poly_crt_mul q' F' R' S' N' G' H' U' V' d1' d2'
      (polyModPow q' F' R' S' N' G' d1' A' m') (polyModPow q' F' R' S' N' H' d2' B' m') A' B'
      hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqTrans ?_
    exact (poly_modMul_congr q' F' R' S' N' (jetMul q' F' R' S' N' G' H') (d1' + d2') ih
      (.eqRefl (polyCrt q' F' R' S' N' G' H' U' V' d1' d2' A' B'))).eqTrans
      (poly_modPow_succ q' F' R' S' N' (jetMul q' F' R' S' N' G' H') (d1' + d2')
        (polyCrt q' F' R' S' N' G' H' U' V' d1' d2' A' B') m').eqSymm

theorem poly_crt_unit_inv [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G H U V d1 d2 A A' B B' : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (h2d : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hU : Γ ⊢[PRAAx] polyTrunc q F N U d2 ≐ U)
    (hV : Γ ⊢[PRAAx] polyTrunc q F N V d1 ≐ V)
    (hBez : Γ ⊢[PRAAx] jetAdd q F N (jetMul q F R S N U G) (jetMul q F R S N V H) ≐
      jetUnit q F R S N)
    (hinvA : Γ ⊢[PRAAx] polyModMul q F R S N G d1 A A' ≐ jetUnit q F R S N)
    (hinvB : Γ ⊢[PRAAx] polyModMul q F R S N H d2 B B' ≐ jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyModMul q F R S N (jetMul q F R S N G H) (d1 + d2)
        (polyCrt q F R S N G H U V d1 d2 A B)
        (polyCrt q F R S N G H U V d1 d2 A' B') ≐
      jetUnit q F R S N :=
  (poly_crt_mul q F R S N G H U V d1 d2 A B A' B' hq hF hR hG hH hd1 hd2 h2d hU hV hBez).eqSymm.eqTrans
    ((poly_crt_congr q F R S N G H U V d1 d2 hinvA hinvB).eqTrans
      (poly_crt_unit q F R S N G H U V d1 d2 hq hF hR hG hH hd1 hd2 h2d hU hV hBez))

theorem jet_map_polyCrtIdemL (φ : PTm 2) (q F R S q' F' R' S' x N V H : PTm n)
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] jetMap φ N x (polyCrtIdemL q F R S N V H) ≐
      polyCrtIdemL q' F' R' S' N (jetMap φ N x V) (jetMap φ N x H) :=
  jet_map_mul φ q F R S q' F' R' S' x N V H hφ

theorem jet_map_polyCrtIdemR (φ : PTm 2) (q F R S q' F' R' S' x N U G : PTm n)
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] jetMap φ N x (polyCrtIdemR q F R S N U G) ≐
      polyCrtIdemR q' F' R' S' N (jetMap φ N x U) (jetMap φ N x G) :=
  jet_map_mul φ q F R S q' F' R' S' x N U G hφ

theorem jet_map_polyCrt [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x N G H U V d1 d2 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d1)
    (hH : Γ ⊢[PRAAx] polyMonic q F R S N H d2)
    (hd : Γ ⊢[PRAAx] lt (d1 + d2) N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyCrt q F R S N G H U V d1 d2 A B) ≐
      polyCrt q' F' R' S' N (jetMap φ N x G) (jetMap φ N x H)
        (jetMap φ N x U) (jetMap φ N x V) d1 d2 (jetMap φ N x A) (jetMap φ N x B) := by
  have hP := poly_monic_mul q F R S N G H d1 d2 hq hF hR hG hH hd
  let sumM := jetAdd q' F' N
    (jetMul q' F' R' S' N (polyMod q' F' R' S' N (jetMap φ N x G) d1 (jetMap φ N x A))
      (polyCrtIdemL q' F' R' S' N (jetMap φ N x V) (jetMap φ N x H)))
    (jetMul q' F' R' S' N (polyMod q' F' R' S' N (jetMap φ N x H) d2 (jetMap φ N x B))
      (polyCrtIdemR q' F' R' S' N (jetMap φ N x U) (jetMap φ N x G)))
  refine (jet_map_polyMod φ q F R S q' F' R' S' x N (jetMul q F R S N G H) (d1 + d2)
    (jetAdd q F N
      (jetMul q F R S N (polyMod q F R S N G d1 A) (polyCrtIdemL q F R S N V H))
      (jetMul q F R S N (polyMod q F R S N H d2 B) (polyCrtIdemR q F R S N U G)))
    hq hF hR hq' hF' hR' hφ hP).eqTrans ?_
  refine (poly_mod_congr q' F' R' S' N (jetMap φ N x (jetMul q F R S N G H)) (d1 + d2)
    ((jet_map_add φ q F R S q' F' R' S' x N
      (jetMul q F R S N (polyMod q F R S N G d1 A) (polyCrtIdemL q F R S N V H))
      (jetMul q F R S N (polyMod q F R S N H d2 B) (polyCrtIdemR q F R S N U G)) hφ).eqTrans
      (jet_add_congr q' F' N
        ((jet_map_mul φ q F R S q' F' R' S' x N
          (polyMod q F R S N G d1 A) (polyCrtIdemL q F R S N V H) hφ).eqTrans
          (jet_mul_congr q' F' R' S' N
            (jet_map_polyMod φ q F R S q' F' R' S' x N G d1 A hq hF hR hq' hF' hR' hφ hG)
            (jet_map_polyCrtIdemL φ q F R S q' F' R' S' x N V H hφ)))
        ((jet_map_mul φ q F R S q' F' R' S' x N
          (polyMod q F R S N H d2 B) (polyCrtIdemR q F R S N U G) hφ).eqTrans
          (jet_mul_congr q' F' R' S' N
            (jet_map_polyMod φ q F R S q' F' R' S' x N H d2 B hq hF hR hq' hF' hR' hφ hH)
            (jet_map_polyCrtIdemR φ q F R S q' F' R' S' x N U G hφ)))))).eqTrans ?_
  exact (poly_div_congr q' F' R' S' N (d1 + d2) (monus N (d1 + d2))
    (jet_map_mul φ q F R S q' F' R' S' x N G H hφ) (.eqRefl sumM)).andE₂

/-! ## Direct Hensel CRT Splitting -/

/-- Lift a modulo-nilpotent coprime factorization `P ≡ G0 · H0 (mod z)` (`z^K = 0`) to a full
exact factorization `P = G · H` with CRT idempotents and isomorphism `R[X]/(P) ≅ R[X]/(G) × R[X]/(H)`. -/
theorem hensel_crt_split [ModularCoefficients] [UnitalCoefficients]
    (q F R S N P d1 d2 z K G0 H0 U0 V0 A0 B0 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hz_nilp : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hP_mon : Γ ⊢[PRAAx] polyMonic q F R S N P (d1 + d2))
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
    let C := polyCrt q F R S N G H U V d1 d2 A B
    Γ ⊢[PRAAx] polyMonic q F R S N G d1 ⋏ polyMonic q F R S N H d2 ⋏
      P ≐ jetMul q F R S N G H ⋏
      polyMod q F R S N G d1 C ≐ polyMod q F R S N G d1 A ⋏
      polyMod q F R S N H d2 C ≐ polyMod q F R S N H d2 B := by
  intro G H U V C
  have hl := hensel_factor_lift q F R S N P d1 d2 z K G0 H0 U0 V0 A0 B0
    hq hF hR hz hz_nilp hd1 hN hP_mon.andE₂.andE₁ hG0 hH0 hU0 hV0 hE0 hEB0
  have hG := hl.andE₁
  have hH_t := hl.andE₂.andE₁
  have hU := hl.andE₂.andE₂.andE₁
  have hV := hl.andE₂.andE₂.andE₂.andE₁
  have hP_fac := hl.andE₂.andE₂.andE₂.andE₂.andE₁
  have hBez := hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hH := hensel_factor_monic_cofactor q F R S N P G H d1 d2 hq hF hR hP_mon hG hH_t hP_fac
  exact .andI hG (.andI hH (.andI hP_fac (.andI
    (poly_crt_mod_G q F R S N G H U V d1 d2 A B hq hF hR hG hH hd1 hN hU hV hBez)
    (poly_crt_mod_H q F R S N G H U V d1 d2 A B hq hF hR hG hH hd2 hN hU hV hBez))))

/-- `p^k`-adic Hensel CRT splitting directly from mod-`p` coprime factors. -/
theorem padic_hensel_crt_split [ModularCoefficients] [UnitalCoefficients]
    (p k F R S N P d1 d2 G0 H0 U0 V0 A0 B0 A B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hP_mon : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N P (d1 + d2))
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
    let G := henselFactorG q F R S N P d1 d2 G0 H0 U0 V0 k
    let H := henselFactorH q F R S N P d1 d2 G0 H0 U0 V0 k
    let U := henselFactorU q F R S N P d1 d2 G0 H0 U0 V0 k
    let V := henselFactorV q F R S N P d1 d2 G0 H0 U0 V0 k
    let C := polyCrt q F R S N G H U V d1 d2 A B
    Γ ⊢[PRAAx] polyMonic q F R S N G d1 ⋏ polyMonic q F R S N H d2 ⋏
      P ≐ jetMul q F R S N G H ⋏
      polyMod q F R S N G d1 C ≐ polyMod q F R S N G d1 A ⋏
      polyMod q F R S N H d2 C ≐ polyMod q F R S N H d2 B := by
  intro q G H U V C
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have hl := padic_hensel_factor_lift p k F R S N P d1 d2 G0 H0 U0 V0 A0 B0
    hp hk hF hR hd1 hN hP_mon.andE₂.andE₁ hG0 hH0 hU0 hV0 hE0 hEB0
  have hG := hl.andE₁
  have hH_t := hl.andE₂.andE₁
  have hU := hl.andE₂.andE₂.andE₁
  have hV := hl.andE₂.andE₂.andE₂.andE₁
  have hP_fac := hl.andE₂.andE₂.andE₂.andE₂.andE₁
  have hBez := hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hH := hensel_factor_monic_cofactor q F R S N P G H d1 d2 hq hF hR hP_mon hG hH_t hP_fac
  exact .andI hG (.andI hH (.andI hP_fac (.andI
    (poly_crt_mod_G q F R S N G H U V d1 d2 A B hq hF hR hG hH hd1 hN hU hV hBez)
    (poly_crt_mod_H q F R S N G H U V d1 d2 A B hq hF hR hG hH hd2 hN hU hV hBez))))

/-- Parameter/Eisenstein Hensel CRT splitting when `X^e = p • U0` (`(e · k)`-adic nilpotency). -/
theorem parameter_hensel_crt_split [ModularCoefficients] [UnitalCoefficients]
    (p k F R S N P d1 d2 X e U0 G0 H0 U1 V1 A0 B0 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hX_red : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXe : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X e ≐ coeffScale (pw p k) F p U0)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2)
    (hN : Γ ⊢[PRAAx] le (two * (d1 + d2)) N)
    (hP_mon : Γ ⊢[PRAAx] polyMonic (pw p k) F R S N P (d1 + d2))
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
    let C := polyCrt q F R S N G H U V d1 d2 A B
    Γ ⊢[PRAAx] polyMonic q F R S N G d1 ⋏ polyMonic q F R S N H d2 ⋏
      P ≐ jetMul q F R S N G H ⋏
      polyMod q F R S N G d1 C ≐ polyMod q F R S N G d1 A ⋏
      polyMod q F R S N H d2 C ≐ polyMod q F R S N H d2 B := by
  intro q G H U V C
  have hl := parameter_hensel_factor_lift p k F R S N P d1 d2 X e U0 G0 H0 U1 V1 A0 B0
    hq hF hR hX_red hXe hd1 hN hP_mon.andE₂.andE₁ hG0 hH0 hU1 hV1 hE0 hEB0
  have hG := hl.andE₁
  have hH_t := hl.andE₂.andE₁
  have hU := hl.andE₂.andE₂.andE₁
  have hV := hl.andE₂.andE₂.andE₂.andE₁
  have hP_fac := hl.andE₂.andE₂.andE₂.andE₂.andE₁
  have hBez := hl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hH := hensel_factor_monic_cofactor q F R S N P G H d1 d2 hq hF hR hP_mon hG hH_t hP_fac
  exact .andI hG (.andI hH (.andI hP_fac (.andI
    (poly_crt_mod_G q F R S N G H U V d1 d2 A B hq hF hR hG hH hd1 hN hU hV hBez)
    (poly_crt_mod_H q F R S N G H U V d1 d2 A B hq hF hR hG hH hd2 hN hU hV hBez))))

end LeanProofs.IPRA.Algebra.FiniteSeries
