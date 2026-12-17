import IPRADerivations.Algebra.FiniteSeries.PolyRamifiedTowerCRT
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-!
# Constructive Frobenius, `p`-Adic Power Lifting, Teichmüller Roots & Fourier Contraction in Ramified Towers

General constructive Frobenius theory, `p`-adic congruence lifting, Teichmüller
lifting and roots of unity, primitive-element power-basis recovery (`γ = w + X`,
Proposition `fr:prop:monic`), and exact Fourier orthogonality/contraction over arbitrary
monic quotient rings `(R[T] / (T^N)) / (G)` and nilpotent ramified towers
`𝒜 = (R[T] / (T^N)) / (f₀(T)^D - z · U₀(T))` over `[Coefficients]`,
`[ModularCoefficients]`, `[UnitalCoefficients]`, with zero `GRH` dependencies.

## Main Definitions & Theorems
- **Section 1 (Binomial Theorem, Characteristic-`p` Frobenius & `p`-Adic Power Lifting)**:
  `poly_modPow_unit`, `poly_modPow_mul_base`, `poly_modPow_scale`,
  `polyModBinomPair`, `polyModBinomCell`, `polyModBinomRow`, `poly_modBinomRow_trunc`,
  `poly_modPow_binomial`, `poly_modPow_frobenius_add`, `poly_modPow_frobenius_iter_add`,
  `poly_modPow_frobenius_scale`, `poly_modPow_frobenius_sub`,
  `poly_modPow_frobenius_sum`, `poly_compMod_frobenius_fixed`,
  `poly_compMod_frobenius_scalar`, `poly_ramified_frobenius_root`,
  `poly_ramified_frobenius_root_eq_hensel`,
  `polyModPrimeInnerWit`, `poly_modPrimeInnerWit_trunc`, `poly_modPow_add_prime_mod_p`,
  `polyModPrimeLiftWit`, `poly_modPrimeLiftWit_trunc`, `poly_modPow_add_primePow_step`,
  `polyModPrimeIterWit`, `poly_modPrimeIterWit_trunc`, `poly_modPow_add_primePow_iter`,
  `poly_modPow_congr_primePow_iter`,
  `polyModPrimeBaseWit`, `poly_modPrimeBaseWit_trunc`, `poly_modPow_add_prime_base`,
  `poly_modPow_congr_prime_power_scale`, `poly_modPow_congr_prime_power_zero`.
- **Section 2 (Ramified Tower Power Congruence, Teichmüller Lift & Exact Roots of Unity)**:
  `poly_ramified_pow_congr_of_ideal`, `polyTeichmullerLift`, `poly_teichmuller_congr`,
  `poly_teichmuller_trunc`, `poly_teichmuller_mul`, `poly_teichmuller_pow`,
  `poly_teichmuller_unit`, `poly_teichmuller_zero`, `poly_teichmuller_congr_eq`,
  `poly_teichmuller_fix`, `poly_teichmuller_resProj`, `poly_teichmuller_resProj_fixed`,
  `poly_teichmuller_unique`, `poly_teichmuller_root_of_unity`,
  `poly_teichmuller_separated_unit`, `poly_modGeoSum_zero_of_root`,
  `poly_modGeoSum_dvd_of_root`.
- **Section 3 (Primitive Element & Power-Basis Recovery `γ = w + X`)**:
  `poly_towerEmbed_pow`, `polyRamifiedPrimElem`, `poly_primElem_trunc`,
  `poly_primElem_char_p_recover`, `poly_primElem_teichmuller_recover`,
  `poly_primElem_pow_mod_p`, `polyPrimRecoverW`, `polyPrimRecoverX`,
  `poly_primRecoverW_trunc`, `poly_primRecoverX_trunc`,
  `poly_primElem_recover_W`, `poly_primElem_recover_X`.
- **Section 4 (Exact Fourier Gram Orthogonality & Lifted Contraction)**:
  `polyFourierEntry`, `poly_fourierEntry_trunc`, `polyFourierGram`,
  `poly_fourierGram_trunc`, `poly_ramified_fourier_gram_diag`,
  `poly_ramified_fourier_gram_diag_unit`, `poly_ramified_fourier_gram_diag_char_p`,
  `poly_ramified_fourier_gram_off`, `polyFourierForm`, `poly_fourierForm_trunc`,
  `polyFourierContract`, `poly_fourierContract_trunc`,
  `poly_ramified_fourier_form_contraction_of_gram`,
  `poly_ramified_fourier_form_contraction`, `poly_ramified_fourier_form_contraction_inv`,
  `poly_ramifiedResProj_fourierContract`, `poly_ramified_fourier_lift_contraction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (prime_dvd_binom fermat_at subst_prime)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrBinom congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_mul')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Private Arithmetic, Scaling & Quotient Power Helpers -/

omit [Coefficients] in
private theorem prtf_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

omit [Coefficients] in
private theorem prtf_mul_le_mul_left (a b c : PTm n) (h : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (a * b) (a * c) :=
  le_congr (.eqRefl (a * b))
    ((by ipra_ring : Γ ⊢[PRAAx] a * b + a * monus c b ≐ a * (b + monus c b)).eqTrans
      (congrMul (.eqRefl a) (prtf_add_monus b c h)))
    (le_add_right (a * b) (a * monus c b))

omit [Coefficients] in
private theorem prtf_mul_le_self_left (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le a (a * b) :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] a * one ≐ a) (.eqRefl (a * b))
    (prtf_mul_le_mul_left a one b hb)

omit [Coefficients] in
private theorem prtf_le_two_mul_of_add_one (d c N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + c) N) :
    Γ ⊢[PRAAx] le (two * d) N :=
  le_trans (le_add_right (two * d) c) h

omit [Coefficients] in
private theorem prtf_lt_of_two_mul_add_one (d N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + one) N) :
    Γ ⊢[PRAAx] lt d N :=
  le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] d + one ≐ succ d)
    (by ipra_ring : Γ ⊢[PRAAx] (d + one) + d ≐ two * d + one)
    (le_add_right (d + one) d)) h

omit [Coefficients] in
private theorem prtf_pred_add_one (r : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] succ (pred r) ≐ r :=
  (Common.pos_of_one_le hr).eqSymm

omit [Coefficients] in
private theorem prtf_le_succ_mul (r p : PTm n) (hr : Γ ⊢[PRAAx] le one r) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (succ r) (r * p) := by
  have h1 : Γ ⊢[PRAAx] le (succ r) (r + r) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] r + one ≐ succ r) (.eqRefl (r + r))
      (add_le_add_left r hr)
  have h2 : Γ ⊢[PRAAx] le (r + r) (r * p) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] r * two ≐ r + r) (.eqRefl (r * p))
      (prtf_mul_le_mul_left r two p hp)
  exact le_trans h1 h2

omit [Coefficients] in
private theorem prtf_le_pw_self (p m : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le m (pw p m) := by
  have hp1 := le_trans Common.one_le_two hp
  ipra_induct m using [pw]
  · exact zero_le _
  · ipra_step [ih] with [hp, hp1] using [pw]
    ipra_scope m' sh Δ shifting [p]
    have hpow1 := pw_one_le hp1 m'
    have hsum : Δ ⊢[PRAAx] le (succ m') (pw p' m' + pw p' m') :=
      le_congr (by ipra_ring : Δ ⊢[PRAAx] m' + one ≐ succ m') (.eqRefl _)
        (Common.add_le_add ih hpow1)
    have hmul : Δ ⊢[PRAAx] le (pw p' m' + pw p' m') (pw p' (succ m')) :=
      le_congr (by ipra_ring : Δ ⊢[PRAAx] pw p' m' * two ≐ pw p' m' + pw p' m')
        (pw_succ p' m').eqSymm (prtf_mul_le_mul_left (pw p' m') two p' hp)
    exact le_trans hsum hmul

omit [Coefficients] in
private theorem prtf_binom_prime_dvd (p j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj1 : Γ ⊢[PRAAx] le one j) (hjp : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] p * quo (binom p j) p ≐ binom p j := by
  have hp_pos := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  have hj_pos := Common.pos_of_one_le hj1
  have hlt : Γ ⊢[PRAAx] lt (pred j) (pred p) :=
    Common.le_of_lt_succ (le_congr (congrSucc hj_pos) hp_pos hjp)
  have hdvd : Γ ⊢[PRAAx] dvd p (binom p j) :=
    dvd_congr (congrBinom (.eqRefl p) hj_pos.eqSymm) (prime_dvd_binom hp hp_pos hlt)
  exact (eq_of_dvd' hp_pos hdvd).eqSymm

omit [Coefficients] in
private theorem prtf_dvd_pw_mono (q p k m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hkm : Γ ⊢[PRAAx] le k m)
    (hdvd : Γ ⊢[PRAAx] dvd q (pw p k)) :
    Γ ⊢[PRAAx] dvd q (pw p m) := by
  have hexp : Γ ⊢[PRAAx] pw p m ≐ pw p k * pw p (monus m k) :=
    (congrPw (.eqRefl p) (prtf_add_monus k m hkm).eqSymm).eqTrans (pw_add p k (monus m k))
  exact dvd_congr hexp.eqSymm (dvd_mul' (Common.pos_of_one_le hq) (pw p (monus m k)) hdvd)

omit [Coefficients] in
private theorem prtf_rem_pw_prime_pow (p a e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (pw a (pw p e)) p ≐ rem a p := by
  ipra_induct e using [rem, pw]
  · ipra_rw [pw_zero, pw_one] using [rem, pw]
  · ipra_step [ih] with [hp] using [rem, pw, subst_prime]
    ipra_rw [pw_succ, (pw_pow _ _ _).eqSymm] using [rem, pw]
    exact (fermat_at hp _).eqTrans ih

private theorem prtf_jet_scale_mul_scale [ModularCoefficients] (q F N a b A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N a (jetScale q F N b A) ≐ jetScale q F N (a * b) A := by
  refine poly_eq_of_entries q F N _ _
    (poly_scale_red q F N a _ hq) (poly_scale_red q F N (a * b) A hq) ?_
  ipra_enter [hi] with [hq] using [subst_jetScale]
  ipra_scope i sh Δ shifting [q, F, N, a, b, A]
  exact (jet_scale_at q' F' N' a' _ i hi).eqTrans
    ((scalar_right_congr q' F' a' (jet_scale_at q' F' N' b' A' i hi)).eqTrans
      ((scale_mul q' F' a' b' (entry A' i) hq).eqTrans
        (jet_scale_at q' F' N' (a' * b') A' i hi).eqSymm))

private theorem prtf_jet_scale_zero [ModularCoefficients] (q F N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N zero A ≐ jetZero q F N := by
  refine sequence_congr_bounded jetScaleBody (var 1) _ _ _ ?_
  ipra_enter [_hi] with [hq] using [subst_jetScaleData, subst_coeffZero]
  exact (jet_scale_body _ _ _ _ _).eqTrans (coeff_scale_zero _ _ _ hq)

private theorem prtf_jet_scale_zero_poly (q F N c : PTm n) :
    Γ ⊢[PRAAx] jetScale q F N c (jetZero q F N) ≐ jetZero q F N := by
  refine sequence_congr_bounded jetScaleBody (var 1) _ _ _ ?_
  ipra_enter [hi] using [subst_jetScaleData, subst_jetZero, subst_coeffZero]
  exact (jet_scale_body _ _ _ _ _).eqTrans
    ((scalar_right_congr _ _ _ (jet_zero_at _ _ _ _ hi)).eqTrans (scalar_zero_vec _ _ _))

private theorem prtf_jet_scale_add_poly [ModularCoefficients] (q F N a A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N a (jetAdd q F N A B) ≐
      jetAdd q F N (jetScale q F N a A) (jetScale q F N a B) := by
  refine poly_eq_of_entries q F N _ _
    (poly_scale_red q F N a _ hq)
    (poly_add_red q F N _ _ hq (poly_scale_red q F N a A hq) (poly_scale_red q F N a B hq)) ?_
  ipra_enter [hi] with [hq] using [subst_jetScale, subst_jetAdd]
  ipra_scope i sh Δ shifting [q, F, N, a, A, B]
  refine (jet_scale_at q' F' N' a' _ i hi).eqTrans (Prf.eqTrans ?_ (jet_add_at q' F' N' _ _ i hi).eqSymm)
  exact (scalar_right_congr q' F' a' (jet_add_at q' F' N' A' B' i hi)).eqTrans
    ((scalar_sum_vec q' F' a' (entry A' i) (entry B' i) hq).eqTrans
      (sum_congr q' F'
        (jet_scale_at q' F' N' a' A' i hi).eqSymm
        (jet_scale_at q' F' N' a' B' i hi).eqSymm))

private theorem prtf_jet_scale_rem [ModularCoefficients] (p F N a A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] jetScale p F N a A ≐ jetScale p F N (rem a p) A := by
  refine poly_eq_of_entries p F N _ _
    (poly_scale_red p F N a A hp) (poly_scale_red p F N (rem a p) A hp) ?_
  ipra_enter [hi] with [hp] using [subst_jetScale, rem]
  ipra_scope i sh Δ shifting [p, F, N, a, A]
  exact (jet_scale_at p' F' N' a' A' i hi).eqTrans
    ((coeff_scale_rem p' F' a' (entry A' i) hp).eqTrans
      (jet_scale_at p' F' N' (rem a' p') A' i hi).eqSymm)

private def jetShiftBody (f : PTm 2) : PTm 2 :=
  inst2 f (succ (var 0)) (var 1)

omit [Coefficients] in
private theorem prtf_jetShiftBody_at (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetShiftBody f) i x ≐ inst2 f (succ i) x := by
  ipra_eval [jetShiftBody, subst_inst2]

private theorem prtf_jetSum_shift_split [ModularCoefficients]
    (f : PTm 2) (q F N t x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h0 : Γ ⊢[PRAAx] jetScale q F N one (inst2 f zero x) ≐ inst2 f zero x) :
    Γ ⊢[PRAAx] jetSum f q F N (succ t) x ≐
      jetAdd q F N (inst2 f zero x) (jetSum (jetShiftBody f) q F N t x) := by
  ipra_induct t using [subst_jetSum, subst_jetAdd, subst_inst2]
  · refine (jet_sum_succ f q F N zero x).eqTrans ?_
    refine (jet_add_congr q F N (jet_sum_zero f q F N x) (.eqRefl _)).eqTrans ?_
    refine (poly_zero_add q F N _ hq h0).eqTrans ?_
    exact (poly_add_zero q F N _ hq h0).eqSymm.eqTrans
      (jet_add_congr q F N (.eqRefl _) (jet_sum_zero (jetShiftBody f) q F N x).eqSymm)
  · ipra_step [ih] with [hq] using [subst_jetSum, subst_jetAdd, subst_inst2]
    ipra_scope k sh Δ shifting [q, F, N, x]
    refine (jet_sum_succ f q' F' N' (succ k) x').eqTrans ?_
    refine (jet_add_congr q' F' N' ih (prtf_jetShiftBody_at f k x').eqSymm).eqTrans ?_
    exact (jet_add_assoc q' F' N' (inst2 f zero x') (jetSum (jetShiftBody f) q' F' N' k x')
      (inst2 (jetShiftBody f) k x') hq).eqTrans
      (jet_add_congr q' F' N' (.eqRefl _) (jet_sum_succ (jetShiftBody f) q' F' N' k x').eqSymm)

private theorem prtf_jetSum_scale [ModularCoefficients]
    (f g : PTm 2) (q F N c t x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift c) (inst2 f (var 0) (Syn.shift x)) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetScale q F N c (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_jetScale, subst_jetSum]
  · exact (jet_scale_congr q F N (.eqRefl c) (jet_sum_zero f q F N x)).eqTrans
      ((prtf_jet_scale_zero_poly q F N c).eqTrans (jet_sum_zero g q F N y).eqSymm)
  · ipra_step [ih, hi] with [hq] using [subst_jetScale, subst_jetSum]
    refine (jet_scale_congr _ _ _ (.eqRefl _) (jet_sum_succ f _ _ _ _ _)).eqTrans ?_
    refine (prtf_jet_scale_add_poly _ _ _ _ _ _ hq).eqTrans ?_
    exact (jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi)).eqTrans
      (jet_sum_succ g _ _ _ _ _).eqSymm

private theorem prtf_jetSum_trunc [ModularCoefficients]
    (f : PTm 2) (q F N d t x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      polyTrunc (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift d) ≐ inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] polyTrunc q F N (jetSum f q F N t x) d ≐ jetSum f q F N t x := by
  ipra_induct_upto t using [subst_polyTrunc, subst_jetSum]
  · exact (poly_trunc_congr q F N (jet_sum_zero f q F N x) (.eqRefl d)).eqTrans
      ((poly_trunc_zero q F N d hq).eqTrans (jet_sum_zero f q F N x).eqSymm)
  · ipra_step [ih, hi] with [hq] using [subst_polyTrunc, subst_jetSum]
    exact (poly_trunc_congr _ _ _ (jet_sum_succ f _ _ _ _ _) (.eqRefl _)).eqTrans
      ((poly_trunc_add _ _ _ _ _ _ hq ih (h.allOpen.wk2.impE hi)).eqTrans
        (jet_sum_succ f _ _ _ _ _).eqSymm)

private theorem prtf_mod_add_sub_cancel [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetAdd q F N B (polySub q F N A B)) ≐
      polyMod q F R S N G d A := by
  have pos := le_trans Common.one_le_two hq
  have hBm := poly_mod_red q F R S N G d B hq hF hR hG
  have hAm := poly_mod_red q F R S N G d A hq hF hR hG
  refine (poly_mod_add q F R S N G d B (polySub q F N A B) hq hF hR hG).eqTrans ?_
  refine (jet_add_congr q F N (.eqRefl _)
    ((poly_mod_add q F R S N G d A (polyNeg q F N B) hq hF hR hG).eqTrans
      (jet_add_congr q F N (.eqRefl _) (poly_mod_scale q F R S N G d (pred q) B hq hF hR hG)))).eqTrans ?_
  refine ((jet_add_assoc q F N (polyMod q F R S N G d B) (polyMod q F R S N G d A)
      (polyNeg q F N (polyMod q F R S N G d B)) pos).eqSymm.eqTrans ?_)
  refine (jet_add_congr q F N
    (jet_add_comm q F N (polyMod q F R S N G d B) (polyMod q F R S N G d A)) (.eqRefl _)).eqTrans ?_
  exact (jet_add_assoc q F N (polyMod q F R S N G d A) (polyMod q F R S N G d B)
      (polyNeg q F N (polyMod q F R S N G d B)) pos).eqTrans
    ((jet_add_congr q F N (.eqRefl _) (poly_add_neg q F N _ pos hBm)).eqTrans
      (poly_add_zero q F N _ pos hAm))

private theorem prtf_mod_congr_of_sub_eq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B M : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hsub : Γ ⊢[PRAAx] polyMod q F R S N G d (polySub q F N A B) ≐ polyMod q F R S N G d M) :
    Γ ⊢[PRAAx] polyMod q F R S N G d A ≐ polyMod q F R S N G d (jetAdd q F N B M) :=
  (prtf_mod_add_sub_cancel q F R S N G d A B hq hF hR hG).eqSymm.eqTrans
    ((poly_mod_add q F R S N G d B (polySub q F N A B) hq hF hR hG).eqTrans
      ((jet_add_congr q F N (.eqRefl _) hsub).eqTrans
        (poly_mod_add q F R S N G d B M hq hF hR hG).eqSymm))

private theorem prtf_modPow_zero_pos [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetZero q F N) m ≐ jetZero q F N := by
  refine (poly_modPow_congr q F R S N G d (.eqRefl _) (Common.pos_of_one_le hm)).eqTrans ?_
  exact (poly_modPow_succ q F R S N G d (jetZero q F N) (pred m)).eqTrans
    (poly_modMul_zero_right q F R S N G d _ hq hF hR hG)

private theorem prtf_modPow_mul_exp [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A (a * b) ≐
      polyModPow q F R S N G d (polyModPow q F R S N G d A a) b := by
  ipra_induct b using [subst_polyModPow, PTm.subst_mul]
  · exact (poly_modPow_congr q F R S N G d (.eqRefl A) (mul_zero a)).eqTrans
      ((poly_modPow_zero q F R S N G d A).eqTrans (poly_modPow_zero q F R S N G d _).eqSymm)
  · ipra_step [ih] with [hq, hF, hR, hG, hd, h2d] using [subst_polyModPow, PTm.subst_mul]
    ipra_scope b' sh Δ shifting [q, F, R, S, N, G, d, A, a]
    refine (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') (mul_succ a' b')).eqTrans ?_
    refine (poly_modPow_add q' F' R' S' N' G' d' A' (a' * b') a' hq hF hR hG hd h2d).eqTrans ?_
    exact (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans
      (poly_modPow_succ q' F' R' S' N' G' d' _ b').eqSymm

private theorem prtf_modPow_zero_ge [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d P m k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hz : Γ ⊢[PRAAx] polyModPow q F R S N G d P m ≐ jetZero q F N)
    (hmk : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d P k ≐ jetZero q F N :=
  (poly_modPow_congr q F R S N G d (.eqRefl P) (prtf_add_monus m k hmk).eqSymm).eqTrans
    ((poly_modPow_add q F R S N G d P m (monus k m) hq hF hR hG hd h2d).eqTrans
      ((poly_modMul_congr q F R S N G d hz (.eqRefl _)).eqTrans
        (poly_modMul_zero_left q F R S N G d _ hq hF hR hG)))

theorem poly_modPow_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetUnit q F R S N) m ≐ jetUnit q F R S N := by
  ipra_induct m using [subst_polyModPow, subst_jetUnit]
  · exact poly_modPow_zero_of_one q F R S N G d (jetUnit q F R S N) hq hF hR hG hd
  · ipra_step [ih] with [hq, hF, hR, hG, hd] using [subst_polyModPow, subst_jetUnit]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d]
    exact (poly_modPow_succ q' F' R' S' N' G' d' (jetUnit q' F' R' S' N') m').eqTrans
      ((poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans
        ((poly_modMul_unit_left q' F' R' S' N' G' d' (jetUnit q' F' R' S' N') hq hF hR hG hd).eqTrans
          (poly_mod_unit q' F' R' S' N' G' d' hq hF hR hG hd)))

theorem poly_modPow_mul_base [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (polyModMul q F R S N G d A B) m ≐
      polyModMul q F R S N G d (polyModPow q F R S N G d A m) (polyModPow q F R S N G d B m) :=
  poly_modPow_mul q F R S N G d A B m hq hF hR hG hd h2d

theorem poly_modPow_scale [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d c A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetScale q F N c A) m ≐
      jetScale q F N (pw c m) (polyModPow q F R S N G d A m) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyModPow, subst_jetScale, pw]
  · refine (poly_modPow_zero_of_one q F R S N G d _ hq hF hR hG hd).eqTrans ?_
    refine (jet_unit_one q F R S N hq hF hR).eqSymm.eqTrans ?_
    exact jet_scale_congr q F N (pw_zero c).eqSymm
      (poly_modPow_zero_of_one q F R S N G d A hq hF hR hG hd).eqSymm
  · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyModPow, subst_jetScale, pw]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, c, A]
    let Pm := polyModPow q' F' R' S' N' G' d' A' m'
    refine (poly_modPow_succ q' F' R' S' N' G' d' (jetScale q' F' N' c' A') m').eqTrans ?_
    refine (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans ?_
    refine (poly_modMul_scale_left q' F' R' S' N' G' d' (pw c' m') Pm (jetScale q' F' N' c' A')
      hq hF hR hG).eqTrans ?_
    refine (jet_scale_congr q' F' N' (.eqRefl (pw c' m'))
      ((poly_modMul_comm q' F' R' S' N' G' d' Pm (jetScale q' F' N' c' A') hq hF).eqTrans
        ((poly_modMul_scale_left q' F' R' S' N' G' d' c' A' Pm hq hF hR hG).eqTrans
          (jet_scale_congr q' F' N' (.eqRefl c')
            (poly_modMul_comm q' F' R' S' N' G' d' A' Pm hq hF))))).eqTrans ?_
    exact (prtf_jet_scale_mul_scale q' F' N' (pw c' m') c' _ pos).eqTrans
      (jet_scale_congr q' F' N' (pw_succ c' m').eqSymm
        (poly_modPow_succ q' F' R' S' N' G' d' A' m').eqSymm)

/-! ## Section 1: Binomial Theorem, Characteristic-`p` Frobenius & `p`-Adic Power Lifting in `R[T]/(G)` -/

/-- Pair of modular powers `A^i · B^j (mod G, T^N)`. -/
def polyModBinomPair (q F R S N G d A B i j : PTm n) : PTm n :=
  polyModMul q F R S N G d (polyModPow q F R S N G d A i) (polyModPow q F R S N G d B j)
omit [Coefficients] in
ipra_subst polyModBinomPair [subst_polyModMul, subst_polyModPow]

private theorem poly_modBinomPair_first [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (polyModBinomPair q F R S N G d A B i j) A ≐
      polyModBinomPair q F R S N G d A B (succ i) j := by
  unfold polyModBinomPair
  refine (poly_modMul_assoc q F R S N G d _ _ A hq hF hR hG h2d).eqTrans ?_
  refine (poly_modMul_congr q F R S N G d (.eqRefl _)
    (poly_modMul_comm q F R S N G d _ A hq hF)).eqTrans ?_
  refine (poly_modMul_assoc q F R S N G d _ A _ hq hF hR hG h2d).eqSymm.eqTrans ?_
  exact poly_modMul_congr q F R S N G d
    (poly_modPow_succ q F R S N G d A i).eqSymm (.eqRefl _)

private theorem poly_modBinomPair_second [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (polyModBinomPair q F R S N G d A B i j) B ≐
      polyModBinomPair q F R S N G d A B i (succ j) := by
  unfold polyModBinomPair
  exact (poly_modMul_assoc q F R S N G d _ _ B hq hF hR hG h2d).eqTrans
    (poly_modMul_congr q F R S N G d (.eqRefl _)
      (poly_modPow_succ q F R S N G d B j).eqSymm)

private theorem poly_modBinomPair_initial [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModBinomPair q F R S N G d A B zero zero ≐ jetUnit q F R S N := by
  unfold polyModBinomPair
  exact (poly_modMul_congr q F R S N G d
      (poly_modPow_zero_of_one q F R S N G d A hq hF hR hG hd)
      (poly_modPow_zero_of_one q F R S N G d B hq hF hR hG hd)).eqTrans
    ((poly_modMul_unit_left q F R S N G d (jetUnit q F R S N) hq hF hR hG hd).eqTrans
      (poly_mod_unit q F R S N G d hq hF hR hG hd))

/-- Single binomial term `C(m, i) · A^i · B^(m ∸ i) (mod G, T^N)`. -/
def polyModBinomCell (q F R S N G d A B m i : PTm n) : PTm n :=
  jetScale q F N (binom m i) (polyModBinomPair q F R S N G d A B i (monus m i))
omit [Coefficients] in
ipra_subst polyModBinomCell
  [subst_jetScale, subst_polyModBinomPair, binom, bden, Analysis.Products.fact, PTm.subst_monus]

private theorem poly_modBinomPair_shift (q F R S N G d A B i : PTm n) {j k : PTm n}
    (h : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] polyModBinomPair q F R S N G d A B i j ≐
      polyModBinomPair q F R S N G d A B i k := by
  ipra_rw [h] using [subst_polyModBinomPair]

private theorem poly_modBinom_pascal [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hi : Γ ⊢[PRAAx] lt i m) :
    let c := polyModBinomCell q F R S N G d A B
    let mul := polyModMul q F R S N G d
    Γ ⊢[PRAAx] c (succ m) (succ i) ≐ jetAdd q F N (mul (c m i) A) (mul (c m (succ i)) B) := by
  have pos := le_trans Common.one_le_two hq
  intro c mul
  let P := polyModBinomPair q F R S N G d A B
  let T := P (succ i) (monus m i)
  have hleft : Γ ⊢[PRAAx] mul (c m i) A ≐ jetScale q F N (binom m i) T :=
    (poly_modMul_scale_left q F R S N G d (binom m i) _ A hq hF hR hG).eqTrans
      (jet_scale_congr q F N (.eqRefl _) (poly_modBinomPair_first q F R S N G d A B i (monus m i) hq hF hR hG h2d))
  have hright : Γ ⊢[PRAAx] mul (c m (succ i)) B ≐ jetScale q F N (binom m (succ i)) T :=
    (poly_modMul_scale_left q F R S N G d (binom m (succ i)) _ B hq hF hR hG).eqTrans
      (jet_scale_congr q F N (.eqRefl _)
        ((poly_modBinomPair_second q F R S N G d A B (succ i) (monus m (succ i)) hq hF hR hG h2d).eqTrans
          (poly_modBinomPair_shift q F R S N G d A B (succ i) (Common.monus_succ_of_lt hi).eqSymm)))
  exact (jet_scale_congr q F N (pascal_at hi)
      (poly_modBinomPair_shift q F R S N G d A B (succ i) (succ_monus_succ m i))).eqTrans
    ((jet_scale_add q F N _ _ T pos).eqTrans (jet_add_congr q F N hleft hright).eqSymm)

private theorem poly_modBinom_pascal_first [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    let c := polyModBinomCell q F R S N G d A B
    Γ ⊢[PRAAx] c (succ m) zero ≐ polyModMul q F R S N G d (c m zero) B := by
  intro c
  have hk := (binom_zero' (Γ := Γ) (succ m)).eqTrans (binom_zero' m).eqSymm
  have he := (monus_zero (Γ := Γ) (succ m)).eqTrans (congrSucc (monus_zero m).eqSymm)
  refine (jet_scale_congr q F N hk (poly_modBinomPair_shift q F R S N G d A B zero he)).eqTrans ?_
  exact ((poly_modMul_scale_left q F R S N G d (binom m zero) _ B hq hF hR hG).eqTrans
    (jet_scale_congr q F N (.eqRefl _)
      (poly_modBinomPair_second q F R S N G d A B zero (monus m zero) hq hF hR hG h2d))).eqSymm

private theorem poly_modBinom_pascal_last [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    let c := polyModBinomCell q F R S N G d A B
    Γ ⊢[PRAAx] c (succ m) (succ m) ≐ polyModMul q F R S N G d (c m m) A := by
  intro c
  have hk := (binom_self' (Γ := Γ) (succ m)).eqTrans (binom_self' m).eqSymm
  refine (jet_scale_congr q F N hk
    (poly_modBinomPair_shift q F R S N G d A B (succ m) (succ_monus_succ m m))).eqTrans ?_
  exact ((poly_modMul_scale_left q F R S N G d (binom m m) _ A hq hF hR hG).eqTrans
    (jet_scale_congr q F N (.eqRefl _)
      (poly_modBinomPair_first q F R S N G d A B m (monus m m) hq hF hR hG h2d))).eqSymm

private def polyModBinomData (q F R S N G d A B m : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d (pairT (pairT A B) m)))
omit [Coefficients] in
ipra_subst polyModBinomData

private def polyModBinomRowBody : PTm 2 :=
  let L := fstT (var 1)
  let R1 := sndT (var 1)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let dABm := sndT R1
  let ABm := sndT dABm
  let AB := fstT ABm
  polyModBinomCell (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG) (sndT nG)
    (fstT dABm) (fstT AB) (sndT AB) (sndT ABm) (var 0)

private theorem poly_modBinomRow_body (q F R S N G d A B m i : PTm n) :
    Γ ⊢[PRAAx] inst2 polyModBinomRowBody i (polyModBinomData q F R S N G d A B m) ≐
      polyModBinomCell q F R S N G d A B m i := by
  ipra_eval [polyModBinomRowBody, polyModBinomData, subst_polyModBinomCell]

/-- Partial binomial sum `∑_{i < t} C(m, i) · A^i · B^(m ∸ i) (mod G, T^N)`. -/
def polyModBinomRow (q F R S N G d A B m t : PTm n) : PTm n :=
  jetSum polyModBinomRowBody q F N t (polyModBinomData q F R S N G d A B m)
omit [Coefficients] in
ipra_subst polyModBinomRow [subst_jetSum, subst_polyModBinomData]

private theorem poly_modBinomRow_succ (q F R S N G d A B m t : PTm n) :
    Γ ⊢[PRAAx] polyModBinomRow q F R S N G d A B m (succ t) ≐
      jetAdd q F N (polyModBinomRow q F R S N G d A B m t)
        (polyModBinomCell q F R S N G d A B m t) :=
  (jet_sum_succ _ _ _ _ _ _).eqTrans
    (jet_add_congr q F N (.eqRefl _) (poly_modBinomRow_body q F R S N G d A B m t))

private theorem poly_modBinomRow_one (q F R S N G d A B m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polyModBinomRow q F R S N G d A B m one ≐ polyModBinomCell q F R S N G d A B m zero :=
  jet_sum_one _ _ _ _ _ _ _ hq (poly_modBinomRow_body q F R S N G d A B m zero)

private theorem prtf_binom_rotate (q F N a b c d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let add := jetAdd q F N
    Γ ⊢[PRAAx] add (add a b) (add c d) ≐ add (add a (add b d)) c :=
  (jet_add_congr q F N (.eqRefl _) (jet_add_comm q F N c d)).eqTrans
    ((jet_add_assoc q F N (jetAdd q F N a b) d c hq).eqSymm.eqTrans
      (jet_add_congr q F N (jet_add_assoc q F N a b d hq) (.eqRefl _)))

private theorem poly_modBinomRow_partial [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hi : Γ ⊢[PRAAx] le i m) :
    let c := polyModBinomCell q F R S N G d A B
    Γ ⊢[PRAAx] polyModMul q F R S N G d
        (polyModBinomRow q F R S N G d A B m (succ i)) (jetAdd q F N A B) ≐
      jetAdd q F N (polyModBinomRow q F R S N G d A B (succ m) (succ i))
        (polyModMul q F R S N G d (c m i) A) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct_upto i using [subst_polyModMul, subst_polyModBinomRow, subst_jetAdd, subst_polyModBinomCell]
  · refine (poly_modMul_congr q F R S N G d
      (poly_modBinomRow_one q F R S N G d A B m pos) (.eqRefl _)).eqTrans ?_
    refine (poly_modMul_add_right q F R S N G d _ A B hq hF hR hG).eqTrans ?_
    exact (jet_add_comm q F N _ _).eqTrans
      (jet_add_congr q F N ((poly_modBinom_pascal_first q F R S N G d A B m hq hF hR hG h2d).eqSymm.eqTrans
        (poly_modBinomRow_one q F R S N G d A B (succ m) pos).eqSymm) (.eqRefl _))
  · ipra_step [ih, hj] with [pos, hq, hF, hR, hG, h2d, hi] using
      [subst_polyModMul, subst_polyModBinomRow, subst_jetAdd, subst_polyModBinomCell]
    ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, A, B, m]
    have he := poly_modBinom_pascal q' F' R' S' N' G' d' A' B' m' j hq hF hR hG h2d (lt_of_lt_of_le hj hi)
    refine (poly_modMul_congr q' F' R' S' N' G' d'
      (poly_modBinomRow_succ q' F' R' S' N' G' d' A' B' m' (succ j)) (.eqRefl _)).eqTrans ?_
    refine (poly_modMul_add_left q' F' R' S' N' G' d' _ _ (jetAdd q' F' N' A' B') hq hF hR hG).eqTrans ?_
    refine (jet_add_congr q' F' N' ih
      (poly_modMul_add_right q' F' R' S' N' G' d' _ A' B' hq hF hR hG)).eqTrans ?_
    refine (prtf_binom_rotate q' F' N' _ _ _ _ pos).eqTrans ?_
    exact jet_add_congr q' F' N'
      ((jet_add_congr q' F' N' (.eqRefl _) he.eqSymm).eqTrans
        (poly_modBinomRow_succ q' F' R' S' N' G' d' A' B' (succ m') (succ j)).eqSymm)
      (.eqRefl _)

private theorem poly_modBinomRow_next [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d
        (polyModBinomRow q F R S N G d A B m (succ m)) (jetAdd q F N A B) ≐
      polyModBinomRow q F R S N G d A B (succ m) (succ (succ m)) :=
  (poly_modBinomRow_partial q F R S N G d A B m m hq hF hR hG h2d (le_refl m)).eqTrans
    ((jet_add_congr q F N (.eqRefl _)
      (poly_modBinom_pascal_last q F R S N G d A B m hq hF hR hG h2d).eqSymm).eqTrans
      (poly_modBinomRow_succ q F R S N G d A B (succ m) (succ m)).eqSymm)

/-- Truncation invariance of `polyModBinomRow` at degree `< d`. -/
theorem poly_modBinomRow_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModBinomRow q F R S N G d A B m t) d ≐
      polyModBinomRow q F R S N G d A B m t := by
  have pos := le_trans Common.one_le_two hq
  refine prtf_jetSum_trunc polyModBinomRowBody q F N d t _ pos ?_
  ipra_enter [_hi] with [pos, hq, hF, hR, hG] using [subst_polyModBinomData, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, R, S, N, G, d, A, B, m]
  exact (poly_trunc_congr q' F' N' (poly_modBinomRow_body q' F' R' S' N' G' d' A' B' m' i) (.eqRefl d')).eqTrans
    ((poly_trunc_scale q' F' N' _ _ d' pos
      (poly_modMul_trunc q' F' R' S' N' G' d' _ _ hq hF hR hG)).eqTrans
      (poly_modBinomRow_body q' F' R' S' N' G' d' A' B' m' i).eqSymm)

/-- Binomial theorem in `(R[T]/(T^N)) / (G)` requiring only `2 * d ≤ N`. -/
theorem poly_modPow_binomial [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetAdd q F N A B) m ≐
      polyModBinomRow q F R S N G d A B m (succ m) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyModPow, subst_polyModBinomRow, subst_jetAdd]
  · refine (poly_modPow_zero_of_one q F R S N G d _ hq hF hR hG hd).eqTrans ?_
    refine Prf.eqTrans ?_ (poly_modBinomRow_one q F R S N G d A B zero pos).eqSymm
    unfold polyModBinomCell
    exact (jet_unit_one q F R S N hq hF hR).eqSymm.eqTrans
      (jet_scale_congr q F N (binom_zero' zero)
        ((poly_modBinomPair_shift q F R S N G d A B zero (monus_zero zero)).eqTrans
          (poly_modBinomPair_initial q F R S N G d A B hq hF hR hG hd))).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG, hd, h2d] using [subst_polyModPow, subst_polyModBinomRow, subst_jetAdd]
    exact (poly_modPow_succ _ _ _ _ _ _ _ _ _).eqTrans
      ((poly_modMul_congr _ _ _ _ _ _ _ ih (.eqRefl _)).eqTrans
        (poly_modBinomRow_next _ _ _ _ _ _ _ _ _ _ hq hF hR hG h2d))

private theorem prtf_modBinomCell_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModBinomCell q F R S N G d A B m zero ≐ polyModPow q F R S N G d B m := by
  have pos := le_trans Common.one_le_two hq
  unfold polyModBinomCell polyModBinomPair
  refine (jet_scale_congr q F N (binom_zero' m)
    (poly_modMul_congr q F R S N G d
      (poly_modPow_zero_of_one q F R S N G d A hq hF hR hG hd)
      (poly_modPow_congr q F R S N G d (.eqRefl B) (monus_zero m)))).eqTrans ?_
  exact (jet_scale_congr q F N (.eqRefl one)
    ((poly_modMul_unit_left q F R S N G d _ hq hF hR hG hd).eqTrans
      (poly_modPow_mod q F R S N G d B m hq hF hR hG))).eqTrans
    (poly_red_of_trunc q F N _ d pos (poly_modPow_trunc q F R S N G d B m hq hF hR hG))

private theorem prtf_modBinomCell_self [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModBinomCell q F R S N G d A B m m ≐ polyModPow q F R S N G d A m := by
  have pos := le_trans Common.one_le_two hq
  unfold polyModBinomCell polyModBinomPair
  refine (jet_scale_congr q F N (binom_self' m)
    (poly_modMul_congr q F R S N G d (.eqRefl _)
      ((poly_modPow_congr q F R S N G d (.eqRefl B) (monus_self m)).eqTrans
        (poly_modPow_zero_of_one q F R S N G d B hq hF hR hG hd)))).eqTrans ?_
  exact (jet_scale_congr q F N (.eqRefl one)
    ((poly_modMul_unit_right q F R S N G d _ hq hF hR hG hd).eqTrans
      (poly_modPow_mod q F R S N G d A m hq hF hR hG))).eqTrans
    (poly_red_of_trunc q F N _ d pos (poly_modPow_trunc q F R S N G d A m hq hF hR hG))

/-- Freshman's dream in characteristic `p`: `(A + B)^p ≡ A^p + B^p (mod G, T^N)`. -/
theorem poly_modPow_frobenius_add [ModularCoefficients] [UnitalCoefficients]
    (p F R S N G d A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hG : Γ ⊢[PRAAx] polyMonic p F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow p F R S N G d (jetAdd p F N A B) p ≐
      jetAdd p F N (polyModPow p F R S N G d A p) (polyModPow p F R S N G d B p) := by
  have hp2 := hp.andE₁
  have pos := le_trans Common.one_le_two hp2
  have hrow1 : Γ ⊢[PRAAx] polyModBinomRow p F R S N G d A B p p ≐
      polyModPow p F R S N G d B p := by
    refine (jet_sum_extend polyModBinomRowBody p F N one p _ pos pos ?_).eqTrans
      ((poly_modBinomRow_one p F R S N G d A B p pos).eqTrans
        (prtf_modBinomCell_zero p F R S N G d A B p hp2 hF hR hG hd))
    ipra_enter [hi, h1i] with [hp, pos] using
      [subst_polyModBinomData, subst_jetZero, subst_prime, binom, bden, Analysis.Products.fact]
    ipra_scope i sh Δ shifting [p, F, R, S, N, G, d, A, B]
    have hpdvd : Δ ⊢[PRAAx] dvd p' (binom p' i) := by
      have hi_pos := Common.pos_of_one_le h1i
      have hp_pos := Common.pos_of_one_le pos
      have hlt : Δ ⊢[PRAAx] lt (pred i) (pred p') :=
        Common.le_of_lt_succ (le_congr (congrSucc hi_pos) hp_pos hi)
      exact dvd_congr (congrBinom (.eqRefl p') hi_pos.eqSymm) (prime_dvd_binom hp hp_pos hlt)
    exact (poly_modBinomRow_body p' F' R' S' N' G' d' A' B' p' i).eqTrans
      (jet_scale_dvd p' F' N' (binom p' i) _ pos hpdvd)
  exact (poly_modPow_binomial p F R S N G d A B p hp2 hF hR hG hd h2d).eqTrans
    ((poly_modBinomRow_succ p F R S N G d A B p p).eqTrans
      ((jet_add_congr p F N hrow1 (prtf_modBinomCell_self p F R S N G d A B p hp2 hF hR hG hd)).eqTrans
        (jet_add_comm p F N _ _)))

/-- Iterated Frobenius in characteristic `p`: `(A + B)^(p^e) ≡ A^(p^e) + B^(p^e) (mod G, T^N)`. -/
theorem poly_modPow_frobenius_iter_add [ModularCoefficients] [UnitalCoefficients]
    (p F R S N G d A B e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hG : Γ ⊢[PRAAx] polyMonic p F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow p F R S N G d (jetAdd p F N A B) (pw p e) ≐
      jetAdd p F N (polyModPow p F R S N G d A (pw p e)) (polyModPow p F R S N G d B (pw p e)) := by
  have hp2 := hp.andE₁
  ipra_induct e using [subst_polyModPow, subst_jetAdd, pw]
  · refine (poly_modPow_congr p F R S N G d (.eqRefl _) (pw_zero p)).eqTrans ?_
    refine (poly_modPow_one p F R S N G d (jetAdd p F N A B) hp2 hF hR hG hd).eqTrans ?_
    exact (poly_mod_add p F R S N G d A B hp2 hF hR hG).eqTrans
      (jet_add_congr p F N
        ((poly_modPow_one p F R S N G d A hp2 hF hR hG hd).eqSymm.eqTrans
          (poly_modPow_congr p F R S N G d (.eqRefl A) (pw_zero p).eqSymm))
        ((poly_modPow_one p F R S N G d B hp2 hF hR hG hd).eqSymm.eqTrans
          (poly_modPow_congr p F R S N G d (.eqRefl B) (pw_zero p).eqSymm)))
  · ipra_step [ih] with [hp, hp2, hF, hR, hG, hd, h2d] using
      [subst_polyModPow, subst_jetAdd, subst_prime, pw]
    ipra_scope e' sh Δ shifting [p, F, R, S, N, G, d, A, B]
    refine (poly_modPow_congr p' F' R' S' N' G' d' (.eqRefl _) (pw_succ p' e')).eqTrans ?_
    refine (prtf_modPow_mul_exp p' F' R' S' N' G' d' (jetAdd p' F' N' A' B') (pw p' e') p'
      hp2 hF hR hG hd h2d).eqTrans ?_
    refine (poly_modPow_congr p' F' R' S' N' G' d' ih (.eqRefl p')).eqTrans ?_
    refine (poly_modPow_frobenius_add p' F' R' S' N' G' d' _ _ hp hF hR hG hd h2d).eqTrans ?_
    exact jet_add_congr p' F' N'
      ((prtf_modPow_mul_exp p' F' R' S' N' G' d' A' (pw p' e') p' hp2 hF hR hG hd h2d).eqSymm.eqTrans
        (poly_modPow_congr p' F' R' S' N' G' d' (.eqRefl A') (pw_succ p' e').eqSymm))
      ((prtf_modPow_mul_exp p' F' R' S' N' G' d' B' (pw p' e') p' hp2 hF hR hG hd h2d).eqSymm.eqTrans
        (poly_modPow_congr p' F' R' S' N' G' d' (.eqRefl B') (pw_succ p' e').eqSymm))

/-- Iterated Frobenius fixes natural scalar multipliers in characteristic `p`:
`(c · A)^(p^e) ≡ c · A^(p^e) (mod G, T^N)`. -/
theorem poly_modPow_frobenius_scale [ModularCoefficients] [UnitalCoefficients]
    (p F R S N G d c A e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hG : Γ ⊢[PRAAx] polyMonic p F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyModPow p F R S N G d (jetScale p F N c A) (pw p e) ≐
      jetScale p F N c (polyModPow p F R S N G d A (pw p e)) := by
  have hp2 := hp.andE₁
  have pos := le_trans Common.one_le_two hp2
  exact (poly_modPow_scale p F R S N G d c A (pw p e) hp2 hF hR hG hd).eqTrans
    ((prtf_jet_scale_rem p F N (pw c (pw p e)) _ pos).eqTrans
      ((jet_scale_congr p F N (prtf_rem_pw_prime_pow p c e hp) (.eqRefl _)).eqTrans
        (prtf_jet_scale_rem p F N c _ pos).eqSymm))

/-- Iterated Frobenius commutes with modular subtraction in characteristic `p`. -/
theorem poly_modPow_frobenius_sub [ModularCoefficients] [UnitalCoefficients]
    (p F R S N G d A B e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hG : Γ ⊢[PRAAx] polyMonic p F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow p F R S N G d (polySub p F N A B) (pw p e) ≐
      polySub p F N (polyModPow p F R S N G d A (pw p e)) (polyModPow p F R S N G d B (pw p e)) :=
  (poly_modPow_frobenius_iter_add p F R S N G d A (polyNeg p F N B) e hp hF hR hG hd h2d).eqTrans
    (jet_add_congr p F N (.eqRefl _)
      (poly_modPow_frobenius_scale p F R S N G d (pred p) B e hp hF hR hG hd))

/-- Iterated Frobenius distributes over any finite `jetSum` in characteristic `p`. -/
theorem poly_modPow_frobenius_sum [ModularCoefficients] [UnitalCoefficients]
    (f fpow : PTm 2) (p F R S N G d t x y e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hG : Γ ⊢[PRAAx] polyMonic p F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      polyModPow (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift G) (Syn.shift d) (inst2 f (var 0) (Syn.shift x)) (pw (Syn.shift p) (Syn.shift e)) ≐
        inst2 fpow (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] polyModPow p F R S N G d (jetSum f p F N t x) (pw p e) ≐
      jetSum fpow p F N t y := by
  have hp1 := le_trans Common.one_le_two hp.andE₁
  have hpe : Γ ⊢[PRAAx] le one (pw p e) := pw_one_le hp1 e
  ipra_induct_upto t using [subst_polyModPow, subst_jetSum, pw]
  · exact (poly_modPow_congr p F R S N G d (jet_sum_zero f p F N x) (.eqRefl _)).eqTrans
      ((prtf_modPow_zero_pos p F R S N G d (pw p e) hp.andE₁ hF hR hG hpe).eqTrans
        (jet_sum_zero fpow p F N y).eqSymm)
  · ipra_step [ih, hi] with [hp, hF, hR, hG, hd, h2d] using [subst_polyModPow, subst_jetSum, pw]
    refine (poly_modPow_congr _ _ _ _ _ _ _ (jet_sum_succ f _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (poly_modPow_frobenius_iter_add _ _ _ _ _ _ _ _ _ _ hp hF hR hG hd h2d).eqTrans ?_
    exact (jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi)).eqTrans
      (jet_sum_succ fpow _ _ _ _ _).eqSymm

/-- Frobenius invariance for polynomial evaluation `P(A)^{p^e} = P(A^{p^e}) (mod G)`
when every coefficient of `P` below degree `m` is fixed by `c ↦ c^{p^e}`. -/
theorem poly_compMod_frobenius_fixed [ModularCoefficients] [UnitalCoefficients]
    (p F R S N G d P A m e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hG : Γ ⊢[PRAAx] polyMonic p F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hfixed : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      coeffPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (entry (Syn.shift P) (var 0)) (pw (Syn.shift p) (Syn.shift e)) ≐
        entry (Syn.shift P) (var 0))) :
    Γ ⊢[PRAAx] polyModPow p F R S N G d (polyCompMod p F R S N G d P A m) (pw p e) ≐
      polyCompMod p F R S N G d P (polyModPow p F R S N G d A (pw p e)) m := by
  have hp2 := hp.andE₁
  have pos := le_trans Common.one_le_two hp2
  have hpe : Γ ⊢[PRAAx] le one (pw p e) := pw_one_le pos e
  ipra_induct_upto m using [subst_polyModPow, subst_polyCompMod, pw]
  · exact (poly_modPow_congr p F R S N G d (poly_compMod_zero p F R S N G d P A) (.eqRefl _)).eqTrans
      ((prtf_modPow_zero_pos p F R S N G d (pw p e) hp2 hF hR hG hpe).eqTrans
        (poly_compMod_zero p F R S N G d P _).eqSymm)
  · ipra_step [ih, hm] with [hp, hp2, pos, hF, hR, hG, hd, h2d] using
      [subst_polyModPow, subst_polyCompMod, subst_coeffPower, subst_entry, subst_prime, pw]
    ipra_scope m' sh Δ shifting [p, F, R, S, N, G, d, P, A, e]
    let Cm := polyCompMod p' F' R' S' N' G' d' P' A' m'
    let Ape := polyModPow p' F' R' S' N' G' d' A' (pw p' e')
    have hcoeff := hfixed.allOpen.wk2.impE hm
    have hterm : Δ ⊢[PRAAx]
        polyModPow p' F' R' S' N' G' d'
          (jetAct p' F' R' S' N' (entry P' m') (polyModPow p' F' R' S' N' G' d' A' m')) (pw p' e') ≐
        jetAct p' F' R' S' N' (entry P' m') (polyModPow p' F' R' S' N' G' d' Ape m') := by
      refine (poly_modPow_act p' F' R' S' N' G' d' (entry P' m') _ (pw p' e') hp2 hF hR hG hd).eqTrans ?_
      refine jet_act_congr p' F' R' S' N' hcoeff ?_
      exact (prtf_modPow_mul_exp p' F' R' S' N' G' d' A' m' (pw p' e') hp2 hF hR hG hd h2d).eqSymm.eqTrans
        ((poly_modPow_congr p' F' R' S' N' G' d' (.eqRefl A') (mul_comm m' (pw p' e'))).eqTrans
          (prtf_modPow_mul_exp p' F' R' S' N' G' d' A' (pw p' e') m' hp2 hF hR hG hd h2d))
    refine (poly_modPow_congr p' F' R' S' N' G' d'
      (poly_compMod_succ p' F' R' S' N' G' d' P' A' m') (.eqRefl _)).eqTrans ?_
    refine (poly_modPow_mod_arg p' F' R' S' N' G' d' _ (pw p' e') hp2 hF hR hG).eqTrans ?_
    refine (poly_modPow_frobenius_iter_add p' F' R' S' N' G' d' Cm _ e' hp hF hR hG hd h2d).eqTrans ?_
    refine (jet_add_congr p' F' N' ih hterm).eqTrans ?_
    exact (poly_mod_eq_self_of_trunc p' F' R' S' N' G' d'
      (jetAdd p' F' N' (polyCompMod p' F' R' S' N' G' d' P' Ape m')
        (jetAct p' F' R' S' N' (entry P' m') (polyModPow p' F' R' S' N' G' d' Ape m')))
      hp2 hF hR hG
      (poly_trunc_add p' F' N' _ _ d' pos
        (poly_compMod_trunc p' F' R' S' N' G' d' P' Ape m' hp2 hF hR hG)
        (poly_trunc_act p' F' R' S' N' (entry P' m') _ d' pos
          (poly_modPow_trunc p' F' R' S' N' G' d' Ape m' hp2 hF hR hG)))).eqSymm.eqTrans
      (poly_compMod_succ p' F' R' S' N' G' d' P' Ape m').eqSymm

/-- Characteristic-`p` Frobenius invariance for polynomials with prime-field scalar coefficients. -/
theorem poly_compMod_frobenius_scalar [ModularCoefficients] [UnitalCoefficients]
    (p F R S N G d P C A m e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hG : Γ ⊢[PRAAx] polyMonic p F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hscalar : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift P) (var 0) ≐
        coeffScale (Syn.shift p) (Syn.shift F) (entry (Syn.shift C) (var 0))
          (coeffUnit (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)))) :
    Γ ⊢[PRAAx] polyModPow p F R S N G d (polyCompMod p F R S N G d P A m) (pw p e) ≐
      polyCompMod p F R S N G d P (polyModPow p F R S N G d A (pw p e)) m := by
  refine poly_compMod_frobenius_fixed p F R S N G d P A m e hp hF hR hG hd h2d ?_
  ipra_enter [hi] with [hp, hF, hR] using
    [subst_coeffPower, subst_entry, subst_coeffScale, subst_coeffUnit, subst_prime, pw]
  have hsc := hscalar.allOpen.wk.impE hi
  exact (coeff_power_congr _ _ _ _ hsc (.eqRefl _)).eqTrans
    ((prime_scalar_power _ _ _ _ _ _ hp hF hR).eqTrans hsc.eqSymm)

/-- In `𝔽_p[T]/(f₀(T)^D)` with `f₀` Frobenius-fixed at `p^e` and `D ≤ p^e`,
`T^(p^e)` is an exact root of `f₀`. -/
theorem poly_ramified_frobenius_root [ModularCoefficients] [UnitalCoefficients]
    (p F R S N f0 a D e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hf0 : Γ ⊢[PRAAx] polyMonic p F R S N f0 a) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hDe : Γ ⊢[PRAAx] le D (pw p e))
    (hfixed : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ a)) ⟶
      coeffPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (entry (Syn.shift f0) (var 0)) (pw (Syn.shift p) (Syn.shift e)) ≐
        entry (Syn.shift f0) (var 0))) :
    let G := jetPower p F R S N f0 D
    let T := polyRamifiedIndet p F R S N G (a * D)
    let W := polyModPow p F R S N G (a * D) T (pw p e)
    Γ ⊢[PRAAx] polyCompMod p F R S N G (a * D) f0 W (succ a) ≐ jetZero p F N := by
  intro G T W
  have hp2 := hp.andE₁
  have h2d : Γ ⊢[PRAAx] le (two * (a * D)) N := prtf_le_two_mul_of_add_one (a * D) (succ a) N hN
  have hd : Γ ⊢[PRAAx] le one (a * D) := le_trans ha (prtf_mul_le_self_left a D hD)
  have hN1 : Γ ⊢[PRAAx] le (two * (a * D) + one) N :=
    le_trans (add_le_add_left (two * (a * D)) (Common.one_le_succ a)) hN
  have hdeg : Γ ⊢[PRAAx] lt (a * D) N := prtf_lt_of_two_mul_add_one (a * D) N hN1
  have hG : Γ ⊢[PRAAx] polyMonic p F R S N G (a * D) :=
    poly_monic_power p F R S N f0 a D hp2 hF hR (lt_of_le_of_lt (zero_le _) hdeg) hf0 hdeg
  have hf0T : Γ ⊢[PRAAx] polyCompMod p F R S N G (a * D) f0 T (succ a) ≐
      polyMod p F R S N G (a * D) f0 := by
    refine (poly_compMod_mod_arg p F R S N G (a * D) f0 _ (succ a) hp2 hF hR hG).eqTrans ?_
    exact (poly_compMod_at_indet p F R S N G (a * D) f0 (succ a) hp2 hF hR hG hd hN).eqTrans
      (poly_mod_congr p F R S N G (a * D) hf0.andE₂.andE₁)
  have hf0D : Γ ⊢[PRAAx] polyModPow p F R S N G (a * D) f0 D ≐ jetZero p F N :=
    poly_modPow_power_self_zero p F R S N f0 a D hp2 hF hR hf0 ha hD h2d
  have hf0pe : Γ ⊢[PRAAx] polyModPow p F R S N G (a * D) f0 (pw p e) ≐ jetZero p F N :=
    (poly_modPow_congr p F R S N G (a * D) (.eqRefl f0) (prtf_add_monus D (pw p e) hDe).eqSymm).eqTrans
      ((poly_modPow_add p F R S N G (a * D) f0 D (monus (pw p e) D) hp2 hF hR hG hd h2d).eqTrans
        ((poly_modMul_congr p F R S N G (a * D) hf0D (.eqRefl _)).eqTrans
          (poly_modMul_zero_left p F R S N G (a * D) _ hp2 hF hR hG)))
  exact (poly_compMod_frobenius_fixed p F R S N G (a * D) f0 T (succ a) e
      hp hF hR hG hd h2d hfixed).eqSymm.eqTrans
    ((poly_modPow_congr p F R S N G (a * D) hf0T (.eqRefl _)).eqTrans
      ((poly_modPow_mod_arg p F R S N G (a * D) f0 (pw p e) hp2 hF hR hG).eqTrans hf0pe))

private def polyFrobIterData (p F R S N G d f0 T v0 a : PTm n) : PTm n :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT N G) (pairT (pairT d f0) (pairT T (pairT v0 a))))
omit [Coefficients] in
ipra_subst polyFrobIterData

private def polyFrobIterStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  jetZero (fstT qF) (sndT qF) (fstT nG)

private def polyFrobIterStep : PTm 3 :=
  let L := fstT (var 2)
  let R1 := sndT (var 2)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let tail := sndT R1
  let df0 := fstT tail
  let Tva := sndT tail
  let va := sndT Tva
  let p := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT df0
  let f0 := sndT df0
  let v0 := fstT va
  let a := sndT va
  let W_k := var 1
  jetAdd p F N v0
    (polyModMul p F R S N G d
      (polyModPow p F R S N G d f0 (pred (pw p a)))
      (polyModPow p F R S N G d W_k (pw p a)))

private def polyFrobIterWit (p F R S N G d f0 T v0 a s : PTm n) : PTm n :=
  ap2 (rec2 polyFrobIterStart polyFrobIterStep) s (polyFrobIterData p F R S N G d f0 T v0 a)
omit [Coefficients] in
ipra_subst polyFrobIterWit [subst_ap2, subst_polyFrobIterData]

private theorem poly_frobIterWit_zero (p F R S N G d f0 T v0 a : PTm n) :
    Γ ⊢[PRAAx] polyFrobIterWit p F R S N G d f0 T v0 a zero ≐ jetZero p F N := by
  refine (rec2_zero polyFrobIterStart polyFrobIterStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyFrobIterStart (polyFrobIterData p F R S N G d f0 T v0 a) ≐ _
  ipra_eval [inst1, polyFrobIterStart, polyFrobIterData, subst_jetZero]

private theorem poly_frobIterWit_succ (p F R S N G d f0 T v0 a s : PTm n) :
    Γ ⊢[PRAAx] polyFrobIterWit p F R S N G d f0 T v0 a (succ s) ≐
      jetAdd p F N v0
        (polyModMul p F R S N G d
          (polyModPow p F R S N G d f0 (pred (pw p a)))
          (polyModPow p F R S N G d (polyFrobIterWit p F R S N G d f0 T v0 a s) (pw p a))) := by
  refine (rec2_succ polyFrobIterStart polyFrobIterStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyFrobIterStep s
    (polyFrobIterWit p F R S N G d f0 T v0 a s) (polyFrobIterData p F R S N G d f0 T v0 a) ≐ _
  ipra_eval [polyFrobIterStep, polyFrobIterData, subst_jetAdd, subst_polyModMul, subst_polyModPow,
    PTm.subst_pred, pw]

private theorem prtf_ramifiedMod_zero_eq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (haD : Γ ⊢[PRAAx] lt (a * D) N) :
    Γ ⊢[PRAAx] polyRamifiedMod q F R S N f0 D (coeffZero q F) (jetZero q F N) ≐
      jetPower q F R S N f0 D := by
  have pos := le_trans Common.one_le_two hq
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) haD
  have hGD := poly_monic_power q F R S N f0 a D hq hF hR hN0 hf0 haD
  have hred : Γ ⊢[PRAAx] jetScale q F N one (jetPower q F R S N f0 D) ≐
      jetPower q F R S N f0 D :=
    poly_red_of_trunc q F N _ (succ (a * D)) pos hGD.andE₂.andE₁
  unfold polyRamifiedMod
  exact (poly_sub_congr q F N (.eqRefl _) (poly_act_zero_coeff q F R S N (jetZero q F N))).eqTrans
    (poly_sub_zero q F N _ pos hred)

/-- In `𝔽_p[T]/(f₀(T)^D)` with `D ≤ p^(a·s)` and `T^(p^a) ≡ T (mod f₀)`, `T^(p^(a·s))`
coincides with the unique Hensel root of `f₀` starting from `(T, u0)`. -/
theorem poly_ramified_frobenius_root_eq_hensel [ModularCoefficients] [UnitalCoefficients]
    (p F R S N f0 a D s u0 b0 v0 v1 C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hf0 : Γ ⊢[PRAAx] polyMonic p F R S N f0 a) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hDe : Γ ⊢[PRAAx] le D (pw p (a * s)))
    (hfixed : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ a)) ⟶
      coeffPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (entry (Syn.shift f0) (var 0)) (pw (Syn.shift p) (Syn.shift (a * s))) ≐
        entry (Syn.shift f0) (var 0)))
    (hTfrob : Γ ⊢[PRAAx] polyModPow p F R S N (jetPower p F R S N f0 D) (a * D)
        (polyRamifiedIndet p F R S N (jetPower p F R S N f0 D) (a * D)) (pw p a) ≐
      jetAdd p F N
        (polyRamifiedIndet p F R S N (jetPower p F R S N f0 D) (a * D))
        (polyModMul p F R S N (jetPower p F R S N f0 D) (a * D) f0 v0))
    (hv : Γ ⊢[PRAAx] polyTrunc p F N C (a * D) ≐ C)
    (hfv : Γ ⊢[PRAAx] polyCompMod p F R S N (jetPower p F R S N f0 D) (a * D) f0 C (succ a) ≐
      jetZero p F N)
    (hv0 : Γ ⊢[PRAAx] C ≐ jetAdd p F N
      (polyRamifiedIndet p F R S N (jetPower p F R S N f0 D) (a * D))
      (polyModMul p F R S N (jetPower p F R S N f0 D) (a * D) f0 v1))
    (hinv0 : Γ ⊢[PRAAx] polySub p F N (jetUnit p F R S N)
      (polyModMul p F R S N (jetPower p F R S N f0 D) (a * D) (polyDeriv p F N f0) u0) ≐
      polyModMul p F R S N (jetPower p F R S N f0 D) (a * D) f0 b0) :
    let G := jetPower p F R S N f0 D
    let T := polyRamifiedIndet p F R S N G (a * D)
    Γ ⊢[PRAAx] polyModPow p F R S N G (a * D) T (pw p (a * s)) ≐ C := by
  intro G T
  have hp2 := hp.andE₁
  have pos := le_trans Common.one_le_two hp2
  have hd : Γ ⊢[PRAAx] le one (a * D) := le_trans ha (prtf_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * (a * D)) N := prtf_le_two_mul_of_add_one (a * D) (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * (a * D) + one) N :=
    le_trans (add_le_add_left (two * (a * D)) (Common.one_le_succ a)) hN
  have hdeg : Γ ⊢[PRAAx] lt (a * D) N := prtf_lt_of_two_mul_add_one (a * D) N hN1
  have hG : Γ ⊢[PRAAx] polyMonic p F R S N G (a * D) :=
    poly_monic_power p F R S N f0 a D hp2 hF hR (lt_of_le_of_lt (zero_le _) hdeg) hf0 hdeg
  have hG0 : Γ ⊢[PRAAx] polyRamifiedMod p F R S N f0 D (coeffZero p F) (jetZero p F N) ≐ G :=
    prtf_ramifiedMod_zero_eq p F R S N f0 a D hp2 hF hR hf0 hdeg
  have hU0_tr : Γ ⊢[PRAAx] polyTrunc p F N (jetZero p F N) (a * D) ≐ jetZero p F N :=
    poly_trunc_zero p F N (a * D) pos
  have hz1 : Γ ⊢[PRAAx] coeffPower p F R S (coeffZero p F) one ≐ coeffZero p F :=
    (coeff_power_succ p F R S (coeffZero p F) zero).eqTrans (empty_product p F R S _)
  let d := a * D
  let W := polyModPow p F R S N G d T (pw p (a * s))
  have hW_tr : Γ ⊢[PRAAx] polyTrunc p F N W d ≐ W :=
    poly_modPow_trunc p F R S N G d T (pw p (a * s)) hp2 hF hR hG
  have hfW : Γ ⊢[PRAAx] polyCompMod p F R S N G d f0 W (succ a) ≐ jetZero p F N :=
    poly_ramified_frobenius_root p F R S N f0 a D (a * s) hp hF hR hf0 ha hD hN hDe hfixed
  have hpa1 : Γ ⊢[PRAAx] le one (pw p a) := pw_one_le pos a
  have hpas : Γ ⊢[PRAAx] pw p a ≐ succ (pred (pw p a)) := Common.pos_of_one_le hpa1
  have hTfrob_s : Γ ⊢[PRAAx] polyModPow p F R S N G d T (pw p (a * s)) ≐
      jetAdd p F N T (polyModMul p F R S N G d f0 (polyFrobIterWit p F R S N G d f0 T v0 a s)) := by
    dsimp only [T, G, d] at hTfrob hG ⊢
    ipra_induct s using [subst_polyModPow, subst_jetAdd, subst_polyModMul, subst_polyFrobIterWit, pw]
    · have hT_mod : Γ ⊢[PRAAx] polyMod p F R S N G d T ≐ T := poly_mod_idemp p F R S N G d _ hp2 hF hR hG
      have hT_red : Γ ⊢[PRAAx] jetScale p F N one T ≐ T := poly_mod_red p F R S N G d _ hp2 hF hR hG
      refine (poly_modPow_congr p F R S N G d (.eqRefl T)
        ((congrPw (.eqRefl p) (mul_zero a)).eqTrans (pw_zero p))).eqTrans ?_
      refine (poly_modPow_one p F R S N G d T hp2 hF hR hG hd).eqTrans (hT_mod.eqTrans ?_)
      exact (poly_add_zero p F N T pos hT_red).eqSymm.eqTrans
        (jet_add_congr p F N (.eqRefl T)
          ((poly_modMul_zero_right p F R S N G d f0 hp2 hF hR hG).eqSymm.eqTrans
            (poly_modMul_congr p F R S N G d (.eqRefl f0) (poly_frobIterWit_zero p F R S N G d f0 T v0 a).eqSymm)))
    · ipra_step [ih] with [hp, hp2, pos, hF, hR, hG, hd, h2d, hTfrob, hpas] using
        [subst_polyModPow, subst_jetAdd, subst_polyModMul, subst_polyFrobIterWit, subst_polyRamifiedIndet,
         subst_jetPower, subst_prime, pw]
      ipra_scope k sh Δ shifting [p, F, R, S, N, f0, a, D, u0, b0, v0, v1, C]
      let G' := jetPower p' F' R' S' N' f0' D'
      let d' := a' * D'
      let T' := polyRamifiedIndet p' F' R' S' N' G' d'
      let Wk := polyFrobIterWit p' F' R' S' N' G' d' f0' T' v0' a' k
      have hexp : Δ ⊢[PRAAx] pw p' (a' * succ k) ≐ pw p' (a' * k) * pw p' a' :=
        (congrPw (.eqRefl p') (mul_succ a' k)).eqTrans (pw_add p' (a' * k) a')
      have hfpow : Δ ⊢[PRAAx] polyModPow p' F' R' S' N' G' d' (polyModMul p' F' R' S' N' G' d' f0' Wk) (pw p' a') ≐
          polyModMul p' F' R' S' N' G' d' f0'
            (polyModMul p' F' R' S' N' G' d' (polyModPow p' F' R' S' N' G' d' f0' (pred (pw p' a')))
              (polyModPow p' F' R' S' N' G' d' Wk (pw p' a'))) := by
        refine (poly_modPow_mul_base p' F' R' S' N' G' d' f0' Wk (pw p' a') hp2 hF hR hG hd h2d).eqTrans ?_
        refine (poly_modMul_congr p' F' R' S' N' G' d'
          ((poly_modPow_congr p' F' R' S' N' G' d' (.eqRefl f0') hpas).eqTrans
            ((poly_modPow_succ p' F' R' S' N' G' d' f0' (pred (pw p' a'))).eqTrans
              (poly_modMul_comm p' F' R' S' N' G' d' _ f0' hp2 hF))) (.eqRefl _)).eqTrans ?_
        exact poly_modMul_assoc p' F' R' S' N' G' d' f0' _ _ hp2 hF hR hG h2d
      have hsucc_pow : Δ ⊢[PRAAx] polyModPow p' F' R' S' N' G' d' T' (pw p' (a' * succ k)) ≐
          jetAdd p' F' N' (jetAdd p' F' N' T' (polyModMul p' F' R' S' N' G' d' f0' v0'))
            (polyModMul p' F' R' S' N' G' d' f0'
              (polyModMul p' F' R' S' N' G' d' (polyModPow p' F' R' S' N' G' d' f0' (pred (pw p' a')))
                (polyModPow p' F' R' S' N' G' d' Wk (pw p' a')))) :=
        (poly_modPow_congr p' F' R' S' N' G' d' (.eqRefl T') hexp).eqTrans
          ((prtf_modPow_mul_exp p' F' R' S' N' G' d' T' (pw p' (a' * k)) (pw p' a') hp2 hF hR hG hd h2d).eqTrans
            ((poly_modPow_congr p' F' R' S' N' G' d' ih (.eqRefl (pw p' a'))).eqTrans
              ((poly_modPow_frobenius_iter_add p' F' R' S' N' G' d' T' _ a' hp hF hR hG hd h2d).eqTrans
                (jet_add_congr p' F' N' hTfrob hfpow))))
      exact hsucc_pow.eqTrans
        ((jet_add_assoc p' F' N' T' _ _ pos).eqTrans
          (jet_add_congr p' F' N' (.eqRefl T')
            ((poly_modMul_add_right p' F' R' S' N' G' d' f0' v0' _ hp2 hF hR hG).eqSymm.eqTrans
              (poly_modMul_congr p' F' R' S' N' G' d' (.eqRefl f0')
                (poly_frobIterWit_succ p' F' R' S' N' G' d' f0' T' v0' a' k).eqSymm))))
  let G0 := polyRamifiedMod p F R S N f0 D (coeffZero p F) (jetZero p F N)
  have hT0 : Γ ⊢[PRAAx] T ≐ polyRamifiedIndet p F R S N G0 d := by
    ipra_congr (polyRamifiedIndet (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [.eqRefl p, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG0.eqSymm, .eqRefl d]
  have hW_uniq : Γ ⊢[PRAAx]
      W ≐ jetAdd p F N (polyRamifiedIndet p F R S N G0 d)
        (polyModMul p F R S N G0 d f0 (polyFrobIterWit p F R S N G d f0 T v0 a s)) :=
    hTfrob_s.eqTrans (jet_add_congr p F N hT0 (by
      ipra_congr (polyModMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
        with [.eqRefl p, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG0.eqSymm, .eqRefl d, .eqRefl f0,
          .eqRefl (polyFrobIterWit p F R S N G d f0 T v0 a s)]))
  have hC_uniq : Γ ⊢[PRAAx]
      C ≐ jetAdd p F N (polyRamifiedIndet p F R S N G0 d) (polyModMul p F R S N G0 d f0 v1) :=
    hv0.eqTrans (jet_add_congr p F N hT0 (by
      ipra_congr (polyModMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
        with [.eqRefl p, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG0.eqSymm, .eqRefl d, .eqRefl f0, .eqRefl v1]))
  have hfW0 : Γ ⊢[PRAAx] polyCompMod p F R S N G0 d f0 W (succ a) ≐ jetZero p F N :=
    (by
      ipra_congr (polyCompMod (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
        with [.eqRefl p, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG0, .eqRefl d, .eqRefl f0, .eqRefl W, .eqRefl (succ a)] :
      Γ ⊢[PRAAx] polyCompMod p F R S N G0 d f0 W (succ a) ≐ polyCompMod p F R S N G d f0 W (succ a)).eqTrans hfW
  have hfv0 : Γ ⊢[PRAAx] polyCompMod p F R S N G0 d f0 C (succ a) ≐ jetZero p F N :=
    (by
      ipra_congr (polyCompMod (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
        with [.eqRefl p, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG0, .eqRefl d, .eqRefl f0, .eqRefl C, .eqRefl (succ a)] :
      Γ ⊢[PRAAx] polyCompMod p F R S N G0 d f0 C (succ a) ≐ polyCompMod p F R S N G d f0 C (succ a)).eqTrans hfv
  have hinv0' : Γ ⊢[PRAAx] polySub p F N (jetUnit p F R S N)
      (polyModMul p F R S N G0 d (polyDeriv p F N f0) u0) ≐ polyModMul p F R S N G0 d f0 b0 :=
    (poly_sub_congr p F N (.eqRefl _) (by
      ipra_congr (polyModMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
        with [.eqRefl p, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG0, .eqRefl d, .eqRefl (polyDeriv p F N f0), .eqRefl u0])).eqTrans
      (hinv0.eqTrans (by
        ipra_congr (polyModMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
          with [.eqRefl p, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, hG0.eqSymm, .eqRefl d, .eqRefl f0, .eqRefl b0]))
  exact poly_ramified_root_unique p F R S N f0 a D (coeffZero p F) one (jetZero p F N)
    u0 b0 v1 (polyFrobIterWit p F R S N G d f0 T v0 a s) C W
    hp2 hF hR hf0 ha hD hU0_tr hN hz1 hv hW_tr hfv0 hfW0 hC_uniq hW_uniq hinv0'

/-! ### Constructive `p`-adic Power-Congruence Lifting in Any `R[T]/(G)` -/

private def polyModPrimeInnerData (q F R S N G d p A B : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d (pairT p (pairT A B))))
omit [Coefficients] in
ipra_subst polyModPrimeInnerData

private def polyModPrimeInnerBody : PTm 2 :=
  let L := fstT (var 1)
  let R1 := sndT (var 1)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let dpab := sndT R1
  let pab := sndT dpab
  let ab := sndT pab
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT dpab
  let p := fstT pab
  let A := fstT ab
  let B := sndT ab
  let j := succ (var 0)
  jetScale q F N (quo (binom p j) p) (polyModBinomPair q F R S N G d A B j (monus p j))

private theorem poly_modPrimeInner_body (q F R S N G d p A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 polyModPrimeInnerBody i (polyModPrimeInnerData q F R S N G d p A B) ≐
      jetScale q F N (quo (binom p (succ i)) p)
        (polyModBinomPair q F R S N G d A B (succ i) (monus p (succ i))) := by
  ipra_eval [polyModPrimeInnerBody, polyModPrimeInnerData, subst_jetScale, subst_polyModBinomPair,
    quo, binom, bden, Analysis.Products.fact, PTm.subst_monus, PTm.subst_succ]

/-- Explicit witness `W` for `(A + B)^p ≡ A^p + B^p + p · W (mod G, T^N)`. -/
def polyModPrimeInnerWit (q F R S N G d p A B : PTm n) : PTm n :=
  jetSum polyModPrimeInnerBody q F N (pred p) (polyModPrimeInnerData q F R S N G d p A B)
omit [Coefficients] in
ipra_subst polyModPrimeInnerWit [subst_jetSum, subst_polyModPrimeInnerData, PTm.subst_pred]

theorem poly_modPrimeInnerWit_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModPrimeInnerWit q F R S N G d p A B) d ≐
      polyModPrimeInnerWit q F R S N G d p A B := by
  have pos := le_trans Common.one_le_two hq
  refine prtf_jetSum_trunc polyModPrimeInnerBody q F N d (pred p) _ pos ?_
  ipra_enter [_hi] with [pos, hq, hF, hR, hG] using [subst_polyModPrimeInnerData, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, R, S, N, G, d, p, A, B]
  exact (poly_trunc_congr q' F' N' (poly_modPrimeInner_body q' F' R' S' N' G' d' p' A' B' i) (.eqRefl d')).eqTrans
    ((poly_trunc_scale q' F' N' _ _ d' pos
      (poly_modMul_trunc q' F' R' S' N' G' d' _ _ hq hF hR hG)).eqTrans
      (poly_modPrimeInner_body q' F' R' S' N' G' d' p' A' B' i).eqSymm)

/-- Explicit `p`-th power binomial identity separating `p`:
`(A + B)^p = A^p + B^p + p · polyModPrimeInnerWit(p, A, B) (mod G, T^N)`. -/
theorem poly_modPow_add_prime_mod_p [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetAdd q F N A B) p ≐
      jetAdd q F N
        (jetAdd q F N (polyModPow q F R S N G d A p) (polyModPow q F R S N G d B p))
        (jetScale q F N p (polyModPrimeInnerWit q F R S N G d p A B)) := by
  have pos := le_trans Common.one_le_two hq
  have hp1 := le_trans Common.one_le_two hp.andE₁
  have hppred : Γ ⊢[PRAAx] succ (pred p) ≐ p := prtf_pred_add_one p hp1
  have hcell0_red : Γ ⊢[PRAAx]
      jetScale q F N one (inst2 polyModBinomRowBody zero (polyModBinomData q F R S N G d A B p)) ≐
        inst2 polyModBinomRowBody zero (polyModBinomData q F R S N G d A B p) :=
    (jet_scale_congr q F N (.eqRefl one) (poly_modBinomRow_body q F R S N G d A B p zero)).eqTrans
      ((poly_scale_red q F N (binom p zero) _ pos).eqTrans
        (poly_modBinomRow_body q F R S N G d A B p zero).eqSymm)
  have hinner_eq : Γ ⊢[PRAAx]
      jetSum (jetShiftBody polyModBinomRowBody) q F N (pred p) (polyModBinomData q F R S N G d A B p) ≐
      jetScale q F N p (polyModPrimeInnerWit q F R S N G d p A B) := by
    refine (prtf_jetSum_scale polyModPrimeInnerBody (jetShiftBody polyModBinomRowBody)
      q F N p (pred p) _ _ pos ?_).eqSymm
    ipra_enter [hi] with [pos, hp, hp1, hppred] using
      [subst_inst2, subst_polyModPrimeInnerData, subst_polyModBinomData,
       subst_jetScale, PTm.subst_pred, subst_prime]
    ipra_scope i sh Δ shifting [q, F, R, S, N, G, d, p, A, B]
    have hsi_lt : Δ ⊢[PRAAx] lt (succ i) p' :=
      le_congr (.eqRefl (succ (succ i))) hppred (Common.succ_le_succ hi)
    have hpdvd := prtf_binom_prime_dvd p' (succ i) hp (Common.one_le_succ i) hsi_lt
    exact (jet_scale_congr q' F' N' (.eqRefl p')
        (poly_modPrimeInner_body q' F' R' S' N' G' d' p' A' B' i)).eqTrans
      ((prtf_jet_scale_mul_scale q' F' N' p' (quo (binom p' (succ i)) p') _ pos).eqTrans
        ((jet_scale_congr q' F' N' hpdvd (.eqRefl _)).eqTrans
          ((poly_modBinomRow_body q' F' R' S' N' G' d' A' B' p' (succ i)).eqSymm.eqTrans
            (prtf_jetShiftBody_at polyModBinomRowBody i _).eqSymm)))
  have hrow_p : Γ ⊢[PRAAx] polyModBinomRow q F R S N G d A B p p ≐
      jetAdd q F N (polyModPow q F R S N G d B p)
        (jetScale q F N p (polyModPrimeInnerWit q F R S N G d p A B)) := by
    refine (by
      ipra_congr (polyModBinomRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
        with [.eqRefl q, .eqRefl F, .eqRefl R, .eqRefl S, .eqRefl N, .eqRefl G,
          .eqRefl d, .eqRefl A, .eqRefl B, .eqRefl p, hppred.eqSymm] :
      Γ ⊢[PRAAx] polyModBinomRow q F R S N G d A B p p ≐
        polyModBinomRow q F R S N G d A B p (succ (pred p))).eqTrans ?_
    unfold polyModBinomRow
    refine (prtf_jetSum_shift_split polyModBinomRowBody q F N (pred p) _ pos hcell0_red).eqTrans ?_
    exact jet_add_congr q F N
      ((poly_modBinomRow_body q F R S N G d A B p zero).eqTrans
        (prtf_modBinomCell_zero q F R S N G d A B p hq hF hR hG hd))
      hinner_eq
  exact (poly_modPow_binomial q F R S N G d A B p hq hF hR hG hd h2d).eqTrans
    ((poly_modBinomRow_succ q F R S N G d A B p p).eqTrans
      ((jet_add_congr q F N hrow_p (prtf_modBinomCell_self q F R S N G d A B p hq hF hR hG hd)).eqTrans
        ((jet_add_comm q F N _ _).eqTrans
          ((jet_add_assoc q F N (polyModPow q F R S N G d A p) (polyModPow q F R S N G d B p) _ pos).eqSymm))))

private theorem prtf_modMul_scale_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d a A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (jetScale q F N a B) ≐
      jetScale q F N a (polyModMul q F R S N G d A B) :=
  (poly_modMul_comm q F R S N G d A (jetScale q F N a B) hq hF).eqTrans
    ((poly_modMul_scale_left q F R S N G d a B A hq hF hR hG).eqTrans
      (jet_scale_congr q F N (.eqRefl a) (poly_modMul_comm q F R S N G d B A hq hF)))

private theorem prtf_jetSum_scale_eq [ModularCoefficients]
    (f g : PTm 2) (q F N c1 c2 t x1 x2 : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift c1)
        (inst2 f (var 0) (Syn.shift x1)) ≐
      jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift c2)
        (inst2 g (var 0) (Syn.shift x2)))) :
    Γ ⊢[PRAAx] jetScale q F N c1 (jetSum f q F N t x1) ≐
      jetScale q F N c2 (jetSum g q F N t x2) := by
  ipra_induct_upto t using [subst_jetScale, subst_jetSum]
  · exact (jet_scale_congr q F N (.eqRefl c1) (jet_sum_zero f q F N x1)).eqTrans
      ((prtf_jet_scale_zero_poly q F N c1).eqTrans
        ((prtf_jet_scale_zero_poly q F N c2).eqSymm.eqTrans
          (jet_scale_congr q F N (.eqRefl c2) (jet_sum_zero g q F N x2).eqSymm)))
  · ipra_step [ih, hi] with [hq] using [subst_jetScale, subst_jetSum]
    refine (jet_scale_congr _ _ _ (.eqRefl _) (jet_sum_succ f _ _ _ _ _)).eqTrans ?_
    refine (prtf_jet_scale_add_poly _ _ _ _ _ _ hq).eqTrans ?_
    refine (jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi)).eqTrans ?_
    exact (prtf_jet_scale_add_poly _ _ _ _ _ _ hq).eqSymm.eqTrans
      (jet_scale_congr _ _ _ (.eqRefl _) (jet_sum_succ g _ _ _ _ _).eqSymm)

private def polyModPrimeLiftData (q F R S N G d p r A B : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d (pairT p (pairT r (pairT A B)))))
omit [Coefficients] in
ipra_subst polyModPrimeLiftData

private def polyModPrimeLiftBody : PTm 2 :=
  let L := fstT (var 1)
  let R1 := sndT (var 1)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let tail := sndT R1
  let prab := sndT tail
  let rab := sndT prab
  let ab := sndT rab
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT tail
  let p := fstT prab
  let r := fstT rab
  let A := fstT ab
  let B := sndT ab
  let j := succ (var 0)
  let e := monus p j
  jetScale q F N (pw p (monus (r * e) r) * quo (binom p j) p)
    (polyModBinomPair q F R S N G d A B j e)

private theorem poly_modPrimeLift_body (q F R S N G d p r A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 polyModPrimeLiftBody i (polyModPrimeLiftData q F R S N G d p r A B) ≐
      jetScale q F N (pw p (monus (r * monus p (succ i)) r) * quo (binom p (succ i)) p)
        (polyModBinomPair q F R S N G d A B (succ i) (monus p (succ i))) := by
  ipra_eval [polyModPrimeLiftBody, polyModPrimeLiftData, subst_jetScale, subst_polyModBinomPair,
    quo, binom, bden, Analysis.Products.fact, PTm.subst_monus, PTm.subst_succ, PTm.subst_mul, pw]

/-- Explicit witness for `(A + p^r · B)^p ≡ A^p + p^(r+1) · W (mod G, T^N)`. -/
def polyModPrimeLiftWit (q F R S N G d p r A B : PTm n) : PTm n :=
  jetAdd q F N
    (jetScale q F N (pw p (monus (r * p) (succ r))) (polyModPow q F R S N G d B p))
    (jetSum polyModPrimeLiftBody q F N (pred p) (polyModPrimeLiftData q F R S N G d p r A B))
omit [Coefficients] in
ipra_subst polyModPrimeLiftWit
  [subst_jetAdd, subst_jetScale, subst_polyModPow, subst_jetSum,
   subst_polyModPrimeLiftData, PTm.subst_pred, PTm.subst_succ, PTm.subst_monus,
   PTm.subst_mul, pw]

theorem poly_modPrimeLiftWit_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p r A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModPrimeLiftWit q F R S N G d p r A B) d ≐
      polyModPrimeLiftWit q F R S N G d p r A B := by
  have pos := le_trans Common.one_le_two hq
  refine poly_trunc_add q F N _ _ d pos
    (poly_trunc_scale q F N _ _ d pos (poly_modPow_trunc q F R S N G d B p hq hF hR hG))
    (prtf_jetSum_trunc polyModPrimeLiftBody q F N d (pred p) _ pos ?_)
  ipra_enter [_hi] with [pos, hq, hF, hR, hG] using [subst_polyModPrimeLiftData, subst_polyTrunc]
  ipra_scope i sh Δ shifting [q, F, R, S, N, G, d, p, r, A, B]
  exact (poly_trunc_congr q' F' N' (poly_modPrimeLift_body q' F' R' S' N' G' d' p' r' A' B' i) (.eqRefl d')).eqTrans
    ((poly_trunc_scale q' F' N' _ _ d' pos
      (poly_modMul_trunc q' F' R' S' N' G' d' _ _ hq hF hR hG)).eqTrans
      (poly_modPrimeLift_body q' F' R' S' N' G' d' p' r' A' B' i).eqSymm)

/-- Single `p`-adic lifting step for `r ≥ 1`:
`(A + p^r · B)^p ≡ A^p + p^(r+1) · polyModPrimeLiftWit(p, r, A, B) (mod G, T^N)`. -/
theorem poly_modPow_add_primePow_step [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p r A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetAdd q F N A (jetScale q F N (pw p r) B)) p ≐
      jetAdd q F N (polyModPow q F R S N G d A p)
        (jetScale q F N (pw p (succ r)) (polyModPrimeLiftWit q F R S N G d p r A B)) := by
  have pos := le_trans Common.one_le_two hq
  have hp2 := hp.andE₁
  have hp1 := le_trans Common.one_le_two hp2
  have hppred : Γ ⊢[PRAAx] succ (pred p) ≐ p := prtf_pred_add_one p hp1
  have hsr : Γ ⊢[PRAAx] le (succ r) (r * p) := prtf_le_succ_mul r p hr hp2
  have hpow_top : Γ ⊢[PRAAx]
      polyModPow q F R S N G d (jetScale q F N (pw p r) B) p ≐
      jetScale q F N (pw p (succ r))
        (jetScale q F N (pw p (monus (r * p) (succ r))) (polyModPow q F R S N G d B p)) := by
    have hexp : Γ ⊢[PRAAx] pw (pw p r) p ≐ pw p (succ r) * pw p (monus (r * p) (succ r)) :=
      (pw_pow p r p).eqTrans
        ((congrPw (.eqRefl p) (prtf_add_monus (succ r) (r * p) hsr).eqSymm).eqTrans
          (pw_add p (succ r) (monus (r * p) (succ r))))
    exact (poly_modPow_scale q F R S N G d (pw p r) B p hq hF hR hG hd).eqTrans
      ((jet_scale_congr q F N hexp (.eqRefl _)).eqTrans
        (prtf_jet_scale_mul_scale q F N (pw p (succ r)) (pw p (monus (r * p) (succ r))) _ pos).eqSymm)
  have hinner : Γ ⊢[PRAAx]
      jetScale q F N p (polyModPrimeInnerWit q F R S N G d p A (jetScale q F N (pw p r) B)) ≐
      jetScale q F N (pw p (succ r))
        (jetSum polyModPrimeLiftBody q F N (pred p) (polyModPrimeLiftData q F R S N G d p r A B)) := by
    refine prtf_jetSum_scale_eq polyModPrimeInnerBody polyModPrimeLiftBody q F N p (pw p (succ r))
      (pred p) _ _ pos ?_
    ipra_enter [hi] with [pos, hq, hF, hR, hG, hd, hp, hp1, hppred, hr] using
      [subst_jetScale, subst_inst2, subst_polyModPrimeInnerData, subst_polyModPrimeLiftData,
       PTm.subst_pred, subst_prime, pw]
    ipra_scope i sh Δ shifting [q, F, R, S, N, G, d, p, r, A, B]
    let e := monus p' (succ i)
    let c := quo (binom p' (succ i)) p'
    have hsi_lt : Δ ⊢[PRAAx] lt (succ i) p' :=
      le_congr (.eqRefl (succ (succ i))) hppred (Common.succ_le_succ hi)
    have he1 : Δ ⊢[PRAAx] le one e := Common.one_le_monus_of_lt (succ i) p' hsi_lt
    have hre : Δ ⊢[PRAAx] le r' (r' * e) := prtf_mul_le_self_left r' e he1
    have hpow_re : Δ ⊢[PRAAx] pw (pw p' r') e ≐ pw p' r' * pw p' (monus (r' * e) r') :=
      (pw_pow p' r' e).eqTrans
        ((congrPw (.eqRefl p') (prtf_add_monus r' (r' * e) hre).eqSymm).eqTrans
          (pw_add p' r' (monus (r' * e) r')))
    have hcoeff : Δ ⊢[PRAAx] p' * (c * pw (pw p' r') e) ≐ pw p' (succ r') * (pw p' (monus (r' * e) r') * c) :=
      (congrMul (.eqRefl p') (congrMul (.eqRefl c) hpow_re)).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] p' * (c * (pw p' r' * pw p' (monus (r' * e) r'))) ≐
            (pw p' r' * p') * (pw p' (monus (r' * e) r') * c)).eqTrans
          (congrMul (pw_succ p' r').eqSymm (.eqRefl _)))
    have hpair : Δ ⊢[PRAAx]
        polyModBinomPair q' F' R' S' N' G' d' A' (jetScale q' F' N' (pw p' r') B') (succ i) e ≐
        jetScale q' F' N' (pw (pw p' r') e) (polyModBinomPair q' F' R' S' N' G' d' A' B' (succ i) e) :=
      (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
        (poly_modPow_scale q' F' R' S' N' G' d' (pw p' r') B' e hq hF hR hG hd)).eqTrans
        (prtf_modMul_scale_right q' F' R' S' N' G' d' (pw (pw p' r') e) _ _ hq hF hR hG)
    have hL : Δ ⊢[PRAAx]
        jetScale q' F' N' p' (inst2 polyModPrimeInnerBody i
          (polyModPrimeInnerData q' F' R' S' N' G' d' p' A' (jetScale q' F' N' (pw p' r') B'))) ≐
        jetScale q' F' N' (p' * (c * pw (pw p' r') e))
          (polyModBinomPair q' F' R' S' N' G' d' A' B' (succ i) e) :=
      (jet_scale_congr q' F' N' (.eqRefl p')
        ((poly_modPrimeInner_body q' F' R' S' N' G' d' p' A' _ i).eqTrans
          ((jet_scale_congr q' F' N' (.eqRefl c) hpair).eqTrans
            (prtf_jet_scale_mul_scale q' F' N' c (pw (pw p' r') e) _ pos)))).eqTrans
        (prtf_jet_scale_mul_scale q' F' N' p' (c * pw (pw p' r') e) _ pos)
    have hR' : Δ ⊢[PRAAx]
        jetScale q' F' N' (pw p' (succ r'))
          (inst2 polyModPrimeLiftBody i (polyModPrimeLiftData q' F' R' S' N' G' d' p' r' A' B')) ≐
        jetScale q' F' N' (pw p' (succ r') * (pw p' (monus (r' * e) r') * c))
          (polyModBinomPair q' F' R' S' N' G' d' A' B' (succ i) e) :=
      (jet_scale_congr q' F' N' (.eqRefl (pw p' (succ r')))
        (poly_modPrimeLift_body q' F' R' S' N' G' d' p' r' A' B' i)).eqTrans
        (prtf_jet_scale_mul_scale q' F' N' (pw p' (succ r')) _ _ pos)
    exact hL.eqTrans ((jet_scale_congr q' F' N' hcoeff (.eqRefl _)).eqTrans hR'.eqSymm)
  refine (poly_modPow_add_prime_mod_p q F R S N G d p A (jetScale q F N (pw p r) B)
    hq hF hR hG hd h2d hp).eqTrans ?_
  refine (jet_add_congr q F N (jet_add_congr q F N (.eqRefl _) hpow_top) hinner).eqTrans ?_
  exact (jet_add_assoc q F N (polyModPow q F R S N G d A p) _ _ pos).eqTrans
    (jet_add_congr q F N (.eqRefl _)
      (prtf_jet_scale_add_poly q F N (pw p (succ r)) _ _ pos).eqSymm)

private def polyModPrimeIterData (q F R S N G d p r A B : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d (pairT p (pairT r (pairT A B)))))
omit [Coefficients] in
ipra_subst polyModPrimeIterData

private def polyModPrimeIterBase : PTm 1 :=
  let L := fstT (var 0)
  let R1 := sndT (var 0)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let tail := sndT R1
  let prab := sndT tail
  let rab := sndT prab
  let ab := sndT rab
  polyMod (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG) (sndT nG) (fstT tail) (sndT ab)

private def polyModPrimeIterStep : PTm 3 :=
  let L := fstT (var 2)
  let R1 := sndT (var 2)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let tail := sndT R1
  let prab := sndT tail
  let rab := sndT prab
  let ab := sndT rab
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT tail
  let p := fstT prab
  let r := fstT rab
  let A := fstT ab
  let k := var 0
  let Wk := var 1
  polyModPrimeLiftWit q F R S N G d p (r + k) (polyModPow q F R S N G d A (pw p k)) Wk

/-- Iterated `p`-adic lifting witness for `(A + p^r · B)^(p^s) ≡ A^(p^s) + p^(r+s) · W`. -/
def polyModPrimeIterWit (q F R S N G d p r A B s : PTm n) : PTm n :=
  ap2 (rec2 polyModPrimeIterBase polyModPrimeIterStep) s (polyModPrimeIterData q F R S N G d p r A B)
omit [Coefficients] in
ipra_subst polyModPrimeIterWit [subst_ap2, subst_polyModPrimeIterData]

private theorem poly_modPrimeIterWit_zero (q F R S N G d p r A B : PTm n) :
    Γ ⊢[PRAAx] polyModPrimeIterWit q F R S N G d p r A B zero ≐ polyMod q F R S N G d B := by
  refine (rec2_zero polyModPrimeIterBase polyModPrimeIterStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyModPrimeIterBase (polyModPrimeIterData q F R S N G d p r A B) ≐ _
  ipra_eval [inst1, polyModPrimeIterBase, polyModPrimeIterData, subst_polyMod]

private theorem poly_modPrimeIterWit_succ (q F R S N G d p r A B k : PTm n) :
    Γ ⊢[PRAAx] polyModPrimeIterWit q F R S N G d p r A B (succ k) ≐
      polyModPrimeLiftWit q F R S N G d p (r + k)
        (polyModPow q F R S N G d A (pw p k))
        (polyModPrimeIterWit q F R S N G d p r A B k) := by
  refine (rec2_succ polyModPrimeIterBase polyModPrimeIterStep k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyModPrimeIterStep k (polyModPrimeIterWit q F R S N G d p r A B k)
    (polyModPrimeIterData q F R S N G d p r A B) ≐ _
  ipra_eval [polyModPrimeIterStep, polyModPrimeIterData, subst_polyModPrimeLiftWit,
    subst_polyModPow, PTm.subst_add, pw]

private theorem poly_modPrimeIterWit_congr_s (q F R S N G d p r A B : PTm n) {s s' : PTm n}
    (hs : Γ ⊢[PRAAx] s ≐ s') :
    Γ ⊢[PRAAx] polyModPrimeIterWit q F R S N G d p r A B s ≐
      polyModPrimeIterWit q F R S N G d p r A B s' :=
  congrAp2 (rec2 polyModPrimeIterBase polyModPrimeIterStep) hs (.eqRefl _)

theorem poly_modPrimeIterWit_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p r A B s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModPrimeIterWit q F R S N G d p r A B s) d ≐
      polyModPrimeIterWit q F R S N G d p r A B s := by
  ipra_cases (zero_or_succ s) as [hz, hs] with [hq, hF, hR, hG]
  · have hs0 :=
      (poly_modPrimeIterWit_congr_s q F R S N G d p r A B hz).eqTrans
        (poly_modPrimeIterWit_zero q F R S N G d p r A B)
    exact (poly_trunc_congr q F N hs0 (.eqRefl d)).eqTrans
      ((poly_mod_trunc q F R S N G d B hq hF hR hG).eqTrans hs0.eqSymm)
  · have hss := (poly_modPrimeIterWit_congr_s q F R S N G d p r A B hs).eqTrans
      (poly_modPrimeIterWit_succ q F R S N G d p r A B (pred s))
    exact (poly_trunc_congr q F N hss (.eqRefl d)).eqTrans
      ((poly_modPrimeLiftWit_trunc q F R S N G d p (r + pred s) _ _ hq hF hR hG).eqTrans hss.eqSymm)

/-- Iterated `p`-adic lifting for `r ≥ 1`:
`(A + p^r · B)^(p^s) ≡ A^(p^s) + p^(r+s) · polyModPrimeIterWit(p, r, A, B, s) (mod G, T^N)`. -/
theorem poly_modPow_add_primePow_iter [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p r A B s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetAdd q F N A (jetScale q F N (pw p r) B)) (pw p s) ≐
      jetAdd q F N (polyModPow q F R S N G d A (pw p s))
        (jetScale q F N (pw p (r + s)) (polyModPrimeIterWit q F R S N G d p r A B s)) := by
  ipra_induct s using [subst_polyModPow, subst_jetAdd, subst_jetScale, subst_polyModPrimeIterWit, PTm.subst_add, pw]
  · refine (poly_modPow_congr q F R S N G d (.eqRefl _) (pw_zero p)).eqTrans ?_
    refine (poly_modPow_one q F R S N G d _ hq hF hR hG hd).eqTrans ?_
    refine (poly_mod_add q F R S N G d A (jetScale q F N (pw p r) B) hq hF hR hG).eqTrans ?_
    exact jet_add_congr q F N
      ((poly_modPow_one q F R S N G d A hq hF hR hG hd).eqSymm.eqTrans
        (poly_modPow_congr q F R S N G d (.eqRefl A) (pw_zero p).eqSymm))
      ((poly_mod_scale q F R S N G d (pw p r) B hq hF hR hG).eqTrans
        (jet_scale_congr q F N (congrPw (.eqRefl p) (add_zero r).eqSymm)
          (poly_modPrimeIterWit_zero q F R S N G d p r A B).eqSymm))
  · ipra_step [ih] with [hq, hF, hR, hG, hd, h2d, hp, hr] using
      [subst_polyModPow, subst_jetAdd, subst_jetScale, subst_polyModPrimeIterWit, PTm.subst_add, subst_prime, pw]
    ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, p, r, A, B]
    have hrk : Δ ⊢[PRAAx] le one (r' + k) := le_trans hr (le_add_right r' k)
    refine (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl _) (pw_succ p' k)).eqTrans ?_
    refine (prtf_modPow_mul_exp q' F' R' S' N' G' d' _ (pw p' k) p' hq hF hR hG hd h2d).eqTrans ?_
    refine (poly_modPow_congr q' F' R' S' N' G' d' ih (.eqRefl p')).eqTrans ?_
    refine (poly_modPow_add_primePow_step q' F' R' S' N' G' d' p' (r' + k) _ _
      hq hF hR hG hd h2d hp hrk).eqTrans ?_
    exact jet_add_congr q' F' N'
      ((prtf_modPow_mul_exp q' F' R' S' N' G' d' A' (pw p' k) p' hq hF hR hG hd h2d).eqSymm.eqTrans
        (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') (pw_succ p' k).eqSymm))
      (jet_scale_congr q' F' N' (congrPw (.eqRefl p') (add_succ r' k).eqSymm)
        (poly_modPrimeIterWit_succ q' F' R' S' N' G' d' p' r' A' B' k).eqSymm)

/-- Lifting a modular congruence `A - B ≡ p^r · C (mod G, T^N)` (`r ≥ 1`) to powers `p^s`. -/
theorem poly_modPow_congr_primePow_iter [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p r A B C s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one r)
    (hsub : Γ ⊢[PRAAx] polyMod q F R S N G d (polySub q F N A B) ≐
      polyMod q F R S N G d (jetScale q F N (pw p r) C)) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A (pw p s) ≐
      jetAdd q F N (polyModPow q F R S N G d B (pw p s))
        (jetScale q F N (pw p (r + s)) (polyModPrimeIterWit q F R S N G d p r B C s)) := by
  have hAB := prtf_mod_congr_of_sub_eq q F R S N G d A B (jetScale q F N (pw p r) C) hq hF hR hG hsub
  exact (poly_modPow_mod_arg q F R S N G d A (pw p s) hq hF hR hG).eqSymm.eqTrans
    ((poly_modPow_congr q F R S N G d hAB (.eqRefl _)).eqTrans
      ((poly_modPow_mod_arg q F R S N G d _ (pw p s) hq hF hR hG).eqTrans
        (poly_modPow_add_primePow_iter q F R S N G d p r B C s hq hF hR hG hd h2d hp hr)))

private def polyModPrimeBaseData (q F R S N G d p A B : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d (pairT p (pairT A B))))
omit [Coefficients] in
ipra_subst polyModPrimeBaseData

private def polyModPrimeBaseStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  let nG := fstT (sndT (var 0))
  jetZero (fstT qF) (sndT qF) (fstT nG)

private def polyModPrimeBaseStep : PTm 3 :=
  let L := fstT (var 2)
  let R1 := sndT (var 2)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let tail := sndT R1
  let pab := sndT tail
  let ab := sndT pab
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT tail
  let p := fstT pab
  let A := fstT ab
  let B := sndT ab
  let k := var 0
  let Wk := var 1
  let Ak := polyModPow q F R S N G d A (pw p k)
  let Bk := polyModPow q F R S N G d B (pw p k)
  jetAdd q F N
    (polyModPrimeInnerWit q F R S N G d p Ak Bk)
    (jetScale q F N p (polyModPrimeLiftWit q F R S N G d p one (jetAdd q F N Ak Bk) Wk))

/-- Explicit `p`-multiple witness `W` for `(A + B)^(p^m) ≡ A^(p^m) + B^(p^m) + p · W (mod G, T^N)`. -/
def polyModPrimeBaseWit (q F R S N G d p A B m : PTm n) : PTm n :=
  ap2 (rec2 polyModPrimeBaseStart polyModPrimeBaseStep) m (polyModPrimeBaseData q F R S N G d p A B)
omit [Coefficients] in
ipra_subst polyModPrimeBaseWit [subst_ap2, subst_polyModPrimeBaseData]

private theorem poly_modPrimeBaseWit_zero (q F R S N G d p A B : PTm n) :
    Γ ⊢[PRAAx] polyModPrimeBaseWit q F R S N G d p A B zero ≐ jetZero q F N := by
  refine (rec2_zero polyModPrimeBaseStart polyModPrimeBaseStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyModPrimeBaseStart (polyModPrimeBaseData q F R S N G d p A B) ≐ _
  ipra_eval [inst1, polyModPrimeBaseStart, polyModPrimeBaseData, subst_jetZero]

private theorem poly_modPrimeBaseWit_succ (q F R S N G d p A B k : PTm n) :
    Γ ⊢[PRAAx] polyModPrimeBaseWit q F R S N G d p A B (succ k) ≐
      jetAdd q F N
        (polyModPrimeInnerWit q F R S N G d p
          (polyModPow q F R S N G d A (pw p k)) (polyModPow q F R S N G d B (pw p k)))
        (jetScale q F N p (polyModPrimeLiftWit q F R S N G d p one
          (jetAdd q F N (polyModPow q F R S N G d A (pw p k)) (polyModPow q F R S N G d B (pw p k)))
          (polyModPrimeBaseWit q F R S N G d p A B k))) := by
  refine (rec2_succ polyModPrimeBaseStart polyModPrimeBaseStep k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyModPrimeBaseStep k (polyModPrimeBaseWit q F R S N G d p A B k)
    (polyModPrimeBaseData q F R S N G d p A B) ≐ _
  ipra_eval [polyModPrimeBaseStep, polyModPrimeBaseData, subst_jetAdd, subst_jetScale,
    subst_polyModPrimeInnerWit, subst_polyModPrimeLiftWit, subst_polyModPow, pw]

private theorem poly_modPrimeBaseWit_congr_m (q F R S N G d p A B : PTm n) {m m' : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyModPrimeBaseWit q F R S N G d p A B m ≐
      polyModPrimeBaseWit q F R S N G d p A B m' :=
  congrAp2 (rec2 polyModPrimeBaseStart polyModPrimeBaseStep) hm (.eqRefl _)

theorem poly_modPrimeBaseWit_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyModPrimeBaseWit q F R S N G d p A B m) d ≐
      polyModPrimeBaseWit q F R S N G d p A B m := by
  have pos := le_trans Common.one_le_two hq
  ipra_cases (zero_or_succ m) as [hz, hs] with [pos, hq, hF, hR, hG]
  · have hm0 :=
      (poly_modPrimeBaseWit_congr_m q F R S N G d p A B hz).eqTrans
        (poly_modPrimeBaseWit_zero q F R S N G d p A B)
    exact (poly_trunc_congr q F N hm0 (.eqRefl d)).eqTrans
      ((poly_trunc_zero q F N d pos).eqTrans hm0.eqSymm)
  · have hms := (poly_modPrimeBaseWit_congr_m q F R S N G d p A B hs).eqTrans
      (poly_modPrimeBaseWit_succ q F R S N G d p A B (pred m))
    refine (poly_trunc_congr q F N hms (.eqRefl d)).eqTrans ?_
    exact (poly_trunc_add q F N _ _ d pos
      (poly_modPrimeInnerWit_trunc q F R S N G d p _ _ hq hF hR hG)
      (poly_trunc_scale q F N _ _ d pos
        (poly_modPrimeLiftWit_trunc q F R S N G d p one _ _ hq hF hR hG))).eqTrans hms.eqSymm

/-- Base `p^m`-th power binomial decomposition over any monic `R[T]/(G)`:
`(A + B)^(p^m) ≡ A^(p^m) + B^(p^m) + p · polyModPrimeBaseWit(p, A, B, m) (mod G, T^N)`. -/
theorem poly_modPow_add_prime_base [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (jetAdd q F N A B) (pw p m) ≐
      jetAdd q F N
        (jetAdd q F N (polyModPow q F R S N G d A (pw p m)) (polyModPow q F R S N G d B (pw p m)))
        (jetScale q F N p (polyModPrimeBaseWit q F R S N G d p A B m)) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using
    [subst_polyModPow, subst_jetAdd, subst_jetScale, subst_polyModPrimeBaseWit, pw]
  · have hA1 : Γ ⊢[PRAAx] polyModPow q F R S N G d A (pw p zero) ≐ polyMod q F R S N G d A :=
      (poly_modPow_congr q F R S N G d (.eqRefl A) (pw_zero p)).eqTrans
        (poly_modPow_one q F R S N G d A hq hF hR hG hd)
    have hB1 : Γ ⊢[PRAAx] polyModPow q F R S N G d B (pw p zero) ≐ polyMod q F R S N G d B :=
      (poly_modPow_congr q F R S N G d (.eqRefl B) (pw_zero p)).eqTrans
        (poly_modPow_one q F R S N G d B hq hF hR hG hd)
    have hsum_red : Γ ⊢[PRAAx]
        jetScale q F N one (jetAdd q F N (polyModPow q F R S N G d A (pw p zero))
          (polyModPow q F R S N G d B (pw p zero))) ≐
        jetAdd q F N (polyModPow q F R S N G d A (pw p zero))
          (polyModPow q F R S N G d B (pw p zero)) :=
      poly_add_red q F N _ _ pos
        (poly_red_of_trunc q F N _ d pos (poly_modPow_trunc q F R S N G d A (pw p zero) hq hF hR hG))
        (poly_red_of_trunc q F N _ d pos (poly_modPow_trunc q F R S N G d B (pw p zero) hq hF hR hG))
    refine (poly_modPow_congr q F R S N G d (.eqRefl _) (pw_zero p)).eqTrans ?_
    refine (poly_modPow_one q F R S N G d (jetAdd q F N A B) hq hF hR hG hd).eqTrans ?_
    refine (poly_mod_add q F R S N G d A B hq hF hR hG).eqTrans ?_
    refine (jet_add_congr q F N hA1.eqSymm hB1.eqSymm).eqTrans ?_
    exact (poly_add_zero q F N _ pos hsum_red).eqSymm.eqTrans
      (jet_add_congr q F N (.eqRefl _)
        ((prtf_jet_scale_zero_poly q F N p).eqSymm.eqTrans
          (jet_scale_congr q F N (.eqRefl p) (poly_modPrimeBaseWit_zero q F R S N G d p A B).eqSymm)))
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d, hp] using
      [subst_polyModPow, subst_jetAdd, subst_jetScale, subst_polyModPrimeBaseWit, subst_prime, pw]
    ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, p, A, B]
    let Ak := polyModPow q' F' R' S' N' G' d' A' (pw p' k)
    let Bk := polyModPow q' F' R' S' N' G' d' B' (pw p' k)
    let Wk := polyModPrimeBaseWit q' F' R' S' N' G' d' p' A' B' k
    have hp1 : Δ ⊢[PRAAx] pw p' one ≐ p' := pw_one p'
    have hp2_pw : Δ ⊢[PRAAx] pw p' (succ one) ≐ p' * p' :=
      (pw_succ p' one).eqTrans (congrMul hp1 (.eqRefl p'))
    have hstep : Δ ⊢[PRAAx]
        polyModPow q' F' R' S' N' G' d'
          (jetAdd q' F' N' (jetAdd q' F' N' Ak Bk) (jetScale q' F' N' p' Wk)) p' ≐
        jetAdd q' F' N' (polyModPow q' F' R' S' N' G' d' (jetAdd q' F' N' Ak Bk) p')
          (jetScale q' F' N' (pw p' (succ one))
            (polyModPrimeLiftWit q' F' R' S' N' G' d' p' one (jetAdd q' F' N' Ak Bk) Wk)) :=
      (poly_modPow_congr q' F' R' S' N' G' d'
        (jet_add_congr q' F' N' (.eqRefl _) (jet_scale_congr q' F' N' hp1.eqSymm (.eqRefl Wk)))
        (.eqRefl p')).eqTrans
        (poly_modPow_add_primePow_step q' F' R' S' N' G' d' p' one
          (jetAdd q' F' N' Ak Bk) Wk hq hF hR hG hd h2d hp (le_refl one))
    have hinner := poly_modPow_add_prime_mod_p q' F' R' S' N' G' d' p' Ak Bk
      hq hF hR hG hd h2d hp
    have hAk1 : Δ ⊢[PRAAx] polyModPow q' F' R' S' N' G' d' Ak p' ≐
        polyModPow q' F' R' S' N' G' d' A' (pw p' (succ k)) :=
      (prtf_modPow_mul_exp q' F' R' S' N' G' d' A' (pw p' k) p' hq hF hR hG hd h2d).eqSymm.eqTrans
        (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl A') (pw_succ p' k).eqSymm)
    have hBk1 : Δ ⊢[PRAAx] polyModPow q' F' R' S' N' G' d' Bk p' ≐
        polyModPow q' F' R' S' N' G' d' B' (pw p' (succ k)) :=
      (prtf_modPow_mul_exp q' F' R' S' N' G' d' B' (pw p' k) p' hq hF hR hG hd h2d).eqSymm.eqTrans
        (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl B') (pw_succ p' k).eqSymm)
    have htail : Δ ⊢[PRAAx]
        jetScale q' F' N' (pw p' (succ one))
          (polyModPrimeLiftWit q' F' R' S' N' G' d' p' one (jetAdd q' F' N' Ak Bk) Wk) ≐
        jetScale q' F' N' p' (jetScale q' F' N' p'
          (polyModPrimeLiftWit q' F' R' S' N' G' d' p' one (jetAdd q' F' N' Ak Bk) Wk)) :=
      (jet_scale_congr q' F' N' hp2_pw (.eqRefl _)).eqTrans
        (prtf_jet_scale_mul_scale q' F' N' p' p' _ pos).eqSymm
    refine (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl _) (pw_succ p' k)).eqTrans ?_
    refine (prtf_modPow_mul_exp q' F' R' S' N' G' d' _ (pw p' k) p' hq hF hR hG hd h2d).eqTrans ?_
    refine (poly_modPow_congr q' F' R' S' N' G' d' ih (.eqRefl p')).eqTrans ?_
    refine hstep.eqTrans ?_
    refine (jet_add_congr q' F' N' (hinner.eqTrans (jet_add_congr q' F' N'
      (jet_add_congr q' F' N' hAk1 hBk1) (.eqRefl _))) htail).eqTrans ?_
    exact (jet_add_assoc q' F' N' _ _ _ pos).eqTrans
      (jet_add_congr q' F' N' (.eqRefl _)
        ((prtf_jet_scale_add_poly q' F' N' p' _ _ pos).eqSymm.eqTrans
          (jet_scale_congr q' F' N' (.eqRefl p')
            (poly_modPrimeBaseWit_succ q' F' R' S' N' G' d' p' A' B' k).eqSymm)))

/-- Congruence lifting at exponent `p^m` when `(A - B)^(p^m) ≡ p · C'`. -/
theorem poly_modPow_congr_prime_power_scale [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p A B C C' m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hp : Γ ⊢[PRAAx] prime p)
    (hsub : Γ ⊢[PRAAx] polyMod q F R S N G d (polySub q F N A B) ≐ polyMod q F R S N G d C)
    (hCpm : Γ ⊢[PRAAx] polyModPow q F R S N G d C (pw p m) ≐ jetScale q F N p C') :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A (pw p m) ≐
      jetAdd q F N (polyModPow q F R S N G d B (pw p m))
        (jetScale q F N p (jetAdd q F N C' (polyModPrimeBaseWit q F R S N G d p B C m))) := by
  have pos := le_trans Common.one_le_two hq
  have hAB := prtf_mod_congr_of_sub_eq q F R S N G d A B C hq hF hR hG hsub
  refine (poly_modPow_mod_arg q F R S N G d A (pw p m) hq hF hR hG).eqSymm.eqTrans ?_
  refine (poly_modPow_congr q F R S N G d hAB (.eqRefl _)).eqTrans ?_
  refine (poly_modPow_mod_arg q F R S N G d (jetAdd q F N B C) (pw p m) hq hF hR hG).eqTrans ?_
  refine (poly_modPow_add_prime_base q F R S N G d p B C m hq hF hR hG hd h2d hp).eqTrans ?_
  exact (jet_add_congr q F N (jet_add_congr q F N (.eqRefl _) hCpm) (.eqRefl _)).eqTrans
    ((jet_add_assoc q F N (polyModPow q F R S N G d B (pw p m)) (jetScale q F N p C') _ pos).eqTrans
      (jet_add_congr q F N (.eqRefl _)
        (prtf_jet_scale_add_poly q F N p C' _ pos).eqSymm))

/-- Congruence lifting at exponent `p^m` when `(A - B)^(p^m) ≡ 0`. -/
theorem poly_modPow_congr_prime_power_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p A B C m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hp : Γ ⊢[PRAAx] prime p)
    (hsub : Γ ⊢[PRAAx] polyMod q F R S N G d (polySub q F N A B) ≐ polyMod q F R S N G d C)
    (hC0 : Γ ⊢[PRAAx] polyModPow q F R S N G d C (pw p m) ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d A (pw p m) ≐
      jetAdd q F N (polyModPow q F R S N G d B (pw p m))
        (jetScale q F N p (polyModPrimeBaseWit q F R S N G d p B C m)) := by
  have pos := le_trans Common.one_le_two hq
  refine (poly_modPow_congr_prime_power_scale q F R S N G d p A B C (jetZero q F N) m
    hq hF hR hG hd h2d hp hsub (hC0.eqTrans (prtf_jet_scale_zero_poly q F N p).eqSymm)).eqTrans ?_
  have hBred : Γ ⊢[PRAAx]
      jetScale q F N one (polyModPrimeBaseWit q F R S N G d p B C m) ≐
      polyModPrimeBaseWit q F R S N G d p B C m :=
    poly_red_of_trunc q F N _ d pos (poly_modPrimeBaseWit_trunc q F R S N G d p B C m hq hF hR hG)
  exact jet_add_congr q F N (.eqRefl _)
    (jet_scale_congr q F N (.eqRefl p) (poly_zero_add q F N _ pos hBred))

/-! ## Section 2: Ramified Tower Power Congruence, Teichmüller Lift & Exact Roots of Unity -/

private theorem prtf_coeffPower_scale_unit_zero [ModularCoefficients]
    (q F R S p k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hdvd : Γ ⊢[PRAAx] dvd q (pw p k)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffScale q F p (coeffUnit q F R S)) k ≐ coeffZero q F :=
  (coeff_power_scaled_unit q F R S p k hq hF hR).eqTrans
    (ModularCoefficients.coeff_scale_dvd q F (pw p k) _ (le_trans Common.one_le_two hq) hdvd)

/-- Lifting `(p, f₀)`-ideal congruence to equal powers `p^(m + s)` in the ramified tower
`𝒜 = (R[T]/(T^N)) / (f₀(T)^D - p · U₀(T))` whenever `p^k = 0` in `R`, `D ≤ p^m`, `k ≤ s + 1`. -/
theorem poly_ramified_pow_congr_of_ideal [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D U0 p X Y M A0 B0 k m s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hp : Γ ⊢[PRAAx] prime p) (hdvd : Γ ⊢[PRAAx] dvd q (pw p k))
    (hDm : Γ ⊢[PRAAx] le D (pw p m)) (hks : Γ ⊢[PRAAx] le k (succ s))
    (hXY : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (polySub q F N X Y) ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) M)
    (hM : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) M ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (jetAdd q F N (jetScale q F N p A0)
          (polyModMul q F R S N
            (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) f0 B0))) :
    let z_p := coeffScale q F p (coeffUnit q F R S)
    let G := polyRamifiedMod q F R S N f0 D z_p U0
    Γ ⊢[PRAAx] polyModPow q F R S N G (a * D) X (pw p (m + s)) ≐
      polyModPow q F R S N G (a * D) Y (pw p (m + s)) := by
  intro z_p G
  have pos := le_trans Common.one_le_two hq
  let d := a * D
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prtf_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtf_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtf_lt_of_two_mul_add_one d N hN
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z_p U0 hq hF hR hf0 hD hdeg hU0
  have hM_act : Γ ⊢[PRAAx] polyMod q F R S N G d M ≐
      polyMod q F R S N G d (jetAdd q F N (jetAct q F R S N z_p A0) (polyModMul q F R S N G d f0 B0)) :=
    hM.eqTrans (poly_mod_congr q F R S N G d
      (jet_add_congr q F N (poly_act_scale_unit q F R S N p A0 hq hF hR).eqSymm (.eqRefl _)))
  have hMD := poly_ramified_ideal_pow_D q F R S N f0 a D z_p U0 M A0 B0
    hq hF hR hf0 ha hD hU0 hN hM_act
  let WD := jetAdd q F N (polyRamifiedIdealWitness q F R S N G d f0 z_p A0 B0 D)
    (polyModMul q F R S N G d U0 (polyModPow q F R S N G d B0 D))
  have hMD_scale : Γ ⊢[PRAAx] polyModPow q F R S N G d M D ≐ jetScale q F N p WD :=
    hMD.eqTrans (poly_act_scale_unit q F R S N p WD hq hF hR)
  let C' := polyModMul q F R S N G d WD (polyModPow q F R S N G d M (monus (pw p m) D))
  have hMpm : Γ ⊢[PRAAx] polyModPow q F R S N G d M (pw p m) ≐ jetScale q F N p C' :=
    (poly_modPow_congr q F R S N G d (.eqRefl M) (prtf_add_monus D (pw p m) hDm).eqSymm).eqTrans
      ((poly_modPow_add q F R S N G d M D (monus (pw p m) D) hq hF hR hG hd h2d).eqTrans
        ((poly_modMul_congr q F R S N G d hMD_scale (.eqRefl _)).eqTrans
          (poly_modMul_scale_left q F R S N G d p WD _ hq hF hR hG)))
  have hm_eq := poly_modPow_congr_prime_power_scale q F R S N G d p X Y M C' m
    hq hF hR hG hd h2d hp hXY hMpm
  let Ctot := jetAdd q F N C' (polyModPrimeBaseWit q F R S N G d p Y M m)
  have hm_one : Γ ⊢[PRAAx] polyModPow q F R S N G d X (pw p m) ≐
      jetAdd q F N (polyModPow q F R S N G d Y (pw p m)) (jetScale q F N (pw p one) Ctot) :=
    hm_eq.eqTrans (jet_add_congr q F N (.eqRefl _) (jet_scale_congr q F N (pw_one p).eqSymm (.eqRefl _)))
  have hlifted : Γ ⊢[PRAAx]
      polyModPow q F R S N G d X (pw p (m + s)) ≐
      jetAdd q F N (polyModPow q F R S N G d Y (pw p (m + s)))
        (jetScale q F N (pw p (one + s))
          (polyModPrimeIterWit q F R S N G d p one (polyModPow q F R S N G d Y (pw p m)) Ctot s)) :=
    (poly_modPow_congr q F R S N G d (.eqRefl X) (pw_add p m s)).eqTrans
      ((prtf_modPow_mul_exp q F R S N G d X (pw p m) (pw p s) hq hF hR hG hd h2d).eqTrans
        ((poly_modPow_congr q F R S N G d hm_one (.eqRefl (pw p s))).eqTrans
          ((poly_modPow_add_primePow_iter q F R S N G d p one
            (polyModPow q F R S N G d Y (pw p m)) Ctot s hq hF hR hG hd h2d hp (le_refl one)).eqTrans
            (jet_add_congr q F N
              ((prtf_modPow_mul_exp q F R S N G d Y (pw p m) (pw p s) hq hF hR hG hd h2d).eqSymm.eqTrans
                (poly_modPow_congr q F R S N G d (.eqRefl Y) (pw_add p m s).eqSymm))
              (.eqRefl _)))))
  have hks' : Γ ⊢[PRAAx] le k (one + s) :=
    le_congr (.eqRefl k) (by ipra_ring : Γ ⊢[PRAAx] succ s ≐ one + s) hks
  have hdvd_os : Γ ⊢[PRAAx] dvd q (pw p (one + s)) :=
    prtf_dvd_pw_mono q p k (one + s) pos hks' hdvd
  exact hlifted.eqTrans
    ((jet_add_congr q F N (.eqRefl _) (jet_scale_dvd q F N (pw p (one + s)) _ pos hdvd_os)).eqTrans
      (poly_add_zero q F N _ pos (poly_red_of_trunc q F N _ d pos
        (poly_modPow_trunc q F R S N G d Y (pw p (m + s)) hq hF hR hG))))

/-- Constructive Teichmüller lift `τ(A) = A^(p^(a·(D + k))) (mod G, T^N)`. -/
def polyTeichmullerLift (q F R S N G d p a D k A : PTm n) : PTm n :=
  polyModPow q F R S N G d A (pw p (a * (D + k)))
omit [Coefficients] in
ipra_subst polyTeichmullerLift [subst_polyModPow, PTm.subst_add, PTm.subst_mul, pw]

theorem poly_teichmuller_congr (q F R S N G d p a D k : PTm n) {A A' : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] polyTeichmullerLift q F R S N G d p a D k A ≐
      polyTeichmullerLift q F R S N G d p a D k A' :=
  poly_modPow_congr q F R S N G d h (.eqRefl _)

theorem poly_teichmuller_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p a D k A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyTeichmullerLift q F R S N G d p a D k A) d ≐
      polyTeichmullerLift q F R S N G d p a D k A :=
  poly_modPow_trunc q F R S N G d A _ hq hF hR hG

theorem poly_teichmuller_mul [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p a D k A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyTeichmullerLift q F R S N G d p a D k (polyModMul q F R S N G d A B) ≐
      polyModMul q F R S N G d
        (polyTeichmullerLift q F R S N G d p a D k A)
        (polyTeichmullerLift q F R S N G d p a D k B) :=
  poly_modPow_mul q F R S N G d A B _ hq hF hR hG hd h2d

theorem poly_teichmuller_pow [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p a D k A t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (polyTeichmullerLift q F R S N G d p a D k A) t ≐
      polyTeichmullerLift q F R S N G d p a D k (polyModPow q F R S N G d A t) :=
  (prtf_modPow_mul_exp q F R S N G d A _ t hq hF hR hG hd h2d).eqSymm.eqTrans
    ((poly_modPow_congr q F R S N G d (.eqRefl A) (mul_comm _ t)).eqTrans
      (prtf_modPow_mul_exp q F R S N G d A t _ hq hF hR hG hd h2d))

theorem poly_teichmuller_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p a D k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polyTeichmullerLift q F R S N G d p a D k (jetUnit q F R S N) ≐ jetUnit q F R S N :=
  poly_modPow_unit q F R S N G d _ hq hF hR hG hd

theorem poly_teichmuller_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p a D k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] polyTeichmullerLift q F R S N G d p a D k (jetZero q F N) ≐ jetZero q F N :=
  prtf_modPow_zero_pos q F R S N G d _ hq hF hR hG (pw_one_le hp _)

/-- Two lifts agreeing modulo `(p, f₀)` have identical Teichmüller lifts in `𝒜`. -/
theorem poly_teichmuller_congr_eq [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D U0 p X Y M A0 B0 k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hp : Γ ⊢[PRAAx] prime p) (hdvd : Γ ⊢[PRAAx] dvd q (pw p k))
    (hXY : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (polySub q F N X Y) ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) M)
    (hM : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) M ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (jetAdd q F N (jetScale q F N p A0)
          (polyModMul q F R S N
            (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) f0 B0))) :
    let G := polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0
    Γ ⊢[PRAAx] polyTeichmullerLift q F R S N G (a * D) p a D k X ≐
      polyTeichmullerLift q F R S N G (a * D) p a D k Y := by
  intro G
  have haD : Γ ⊢[PRAAx] le D (a * D) :=
    le_congr (.eqRefl D) (mul_comm D a) (prtf_mul_le_self_left D a ha)
  have hDm : Γ ⊢[PRAAx] le D (pw p (a * D)) :=
    le_trans haD (prtf_le_pw_self p (a * D) hp.andE₁)
  have hkak : Γ ⊢[PRAAx] le k (succ (a * k)) :=
    le_trans (le_congr (.eqRefl k) (mul_comm k a) (prtf_mul_le_self_left k a ha)) (le_succ_self (a * k))
  have hexp : Γ ⊢[PRAAx] a * (D + k) ≐ a * D + a * k := by ipra_ring
  exact (poly_modPow_congr q F R S N G (a * D) (.eqRefl X) (congrPw (.eqRefl p) hexp)).eqTrans
    ((poly_ramified_pow_congr_of_ideal q F R S N f0 a D U0 p X Y M A0 B0 k (a * D) (a * k)
      hq hF hR hf0 ha hD hU0 hN hp hdvd hDm hkak hXY hM).eqTrans
      (poly_modPow_congr q F R S N G (a * D) (.eqRefl Y) (congrPw (.eqRefl p) hexp.eqSymm)))

/-- Any `A` invariant under `A ↦ A^(p^a)` mod `(p, f₀)` has `τ(A)^(p^a) = τ(A)` exactly in `𝒜`. -/
theorem poly_teichmuller_fix [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D U0 p A A0 B0 k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hp : Γ ⊢[PRAAx] prime p) (hdvd : Γ ⊢[PRAAx] dvd q (pw p k))
    (hfix : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (polySub q F N
          (polyModPow q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0)
            (a * D) A (pw p a)) A) ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (jetAdd q F N (jetScale q F N p A0)
          (polyModMul q F R S N
            (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) f0 B0))) :
    let G := polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0
    Γ ⊢[PRAAx] polyModPow q F R S N G (a * D)
        (polyTeichmullerLift q F R S N G (a * D) p a D k A) (pw p a) ≐
      polyTeichmullerLift q F R S N G (a * D) p a D k A := by
  intro G
  have hd : Γ ⊢[PRAAx] le one (a * D) := le_trans ha (prtf_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * (a * D)) N := prtf_le_two_mul_of_add_one (a * D) one N hN
  have hdeg : Γ ⊢[PRAAx] lt (a * D) N := prtf_lt_of_two_mul_add_one (a * D) N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D (coeffScale q F p (coeffUnit q F R S)) U0
    hq hF hR hf0 hD hdeg hU0
  exact (poly_teichmuller_pow q F R S N G (a * D) p a D k A (pw p a) hq hF hR hG hd h2d).eqTrans
    (poly_teichmuller_congr_eq q F R S N f0 a D U0 p
      (polyModPow q F R S N G (a * D) A (pw p a)) A _ A0 B0 k
      hq hF hR hf0 ha hD hU0 hN hp hdvd (.eqRefl _) hfix)

/-- Projection `𝒜 → 𝒜̄_I = k[X]/(X^I)` commutes with Teichmüller lifting. -/
theorem poly_teichmuller_resProj [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 p A I k : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hID : Γ ⊢[PRAAx] le I D) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    let G_I := jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x f0) I
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyTeichmullerLift q₁ F₁ R₁ S₁ N G (a * D) p a D k A) ≐
      polyModPow q₂ F₂ R₂ S₂ N G_I (a * I)
        (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I A) (pw p (a * (D + k))) :=
  poly_ramifiedResProj_pow φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 A I (pw p (a * (D + k)))
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID

private theorem prtf_modPow_pw_fix_iter [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d B p a u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hfix : Γ ⊢[PRAAx] polyModPow q F R S N G d B (pw p a) ≐ B) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d B (pw p (a * succ u)) ≐ B := by
  ipra_induct u using [subst_polyModPow, PTm.subst_mul, PTm.subst_succ, pw]
  · exact (poly_modPow_congr q F R S N G d (.eqRefl B)
      (congrPw (.eqRefl p) (by ipra_ring : Γ ⊢[PRAAx] a * succ zero ≐ a))).eqTrans hfix
  · ipra_step [ih] with [hq, hF, hR, hG, hd, h2d, hfix] using
      [subst_polyModPow, PTm.subst_mul, PTm.subst_succ, pw]
    ipra_scope u' sh Δ shifting [q, F, R, S, N, G, d, B, p, a]
    have hexp : Δ ⊢[PRAAx] pw p' (a' * succ (succ u')) ≐ pw p' (a' * succ u') * pw p' a' :=
      (congrPw (.eqRefl p') (mul_succ a' (succ u'))).eqTrans (pw_add p' (a' * succ u') a')
    exact (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl B') hexp).eqTrans
      ((prtf_modPow_mul_exp q' F' R' S' N' G' d' B' _ (pw p' a') hq hF hR hG hd h2d).eqTrans
        ((poly_modPow_congr q' F' R' S' N' G' d' ih (.eqRefl (pw p' a'))).eqTrans hfix))

/-- When the residue projection of `A` satisfies `π_I(A)^(p^a) = π_I(A)`, `π_I(τ(A)) = π_I(A)`. -/
theorem poly_teichmuller_resProj_fixed [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 p A I k : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a) (ha : Γ ⊢[PRAAx] le one a)
    (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hfix : Γ ⊢[PRAAx]
      polyModPow q₂ F₂ R₂ S₂ N (jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x f0) I) (a * I)
        (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I A) (pw p a) ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I A) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyTeichmullerLift q₁ F₁ R₁ S₁ N G (a * D) p a D k A) ≐
      polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I A := by
  intro G
  have hD := le_trans hI hID
  have hDk_pos := prtf_pred_add_one (D + k) (le_trans hD (le_add_right D k))
  have h2dD := prtf_le_two_mul_of_add_one (a * D) one N hN
  have h2dI := le_trans (prtf_mul_le_mul_left two (a * I) (a * D) (prtf_mul_le_mul_left a I D hID)) h2dD
  have hdeg := prtf_lt_of_two_mul_add_one (a * D) N hN
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI := lt_of_le_of_lt (prtf_mul_le_mul_left a I D hID) hdeg
  have haI_ge : Γ ⊢[PRAAx] le one (a * I) := le_trans ha (prtf_mul_le_self_left a I hI)
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  exact (poly_teichmuller_resProj φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 p A I k
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID).eqTrans
    ((poly_modPow_congr q₂ F₂ R₂ S₂ N _ (a * I) (.eqRefl _)
      (congrPw (.eqRefl p) (congrMul (.eqRefl a) hDk_pos.eqSymm))).eqTrans
      (prtf_modPow_pw_fix_iter q₂ F₂ R₂ S₂ N _ (a * I) _ p a (pred (D + k))
        hq₂ hF₂ hR₂ hGI haI_ge h2dI hfix))

/-- Uniqueness of the Teichmüller representative fixing `B^(p^a) = B` in `𝒜` with `B - A ∈ (p, f₀)`. -/
theorem poly_teichmuller_unique [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D U0 p B A A0 B0 k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hp : Γ ⊢[PRAAx] prime p) (hdvd : Γ ⊢[PRAAx] dvd q (pw p k))
    (hB_fix : Γ ⊢[PRAAx]
      polyModPow q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0)
        (a * D) B (pw p a) ≐ B)
    (hBA : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (polySub q F N B A) ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (jetAdd q F N (jetScale q F N p A0)
          (polyModMul q F R S N
            (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) f0 B0))) :
    let G := polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0
    Γ ⊢[PRAAx] B ≐ polyTeichmullerLift q F R S N G (a * D) p a D k A := by
  intro G
  have hd : Γ ⊢[PRAAx] le one (a * D) := le_trans ha (prtf_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * (a * D)) N := prtf_le_two_mul_of_add_one (a * D) one N hN
  have hdeg : Γ ⊢[PRAAx] lt (a * D) N := prtf_lt_of_two_mul_add_one (a * D) N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D (coeffScale q F p (coeffUnit q F R S)) U0
    hq hF hR hf0 hD hdeg hU0
  have hDk_pos := prtf_pred_add_one (D + k) (le_trans hD (le_add_right D k))
  have hτB : Γ ⊢[PRAAx] polyTeichmullerLift q F R S N G (a * D) p a D k B ≐ B :=
    (poly_modPow_congr q F R S N G (a * D) (.eqRefl B)
      (congrPw (.eqRefl p) (congrMul (.eqRefl a) hDk_pos.eqSymm))).eqTrans
      (prtf_modPow_pw_fix_iter q F R S N G (a * D) B p a (pred (D + k)) hq hF hR hG hd h2d hB_fix)
  exact hτB.eqSymm.eqTrans
    (poly_teichmuller_congr_eq q F R S N f0 a D U0 p B A _ A0 B0 k
      hq hF hR hf0 ha hD hU0 hN hp hdvd (.eqRefl _) hBA)

/-- Exact root of unity in `𝒜`: if `A^(p^a) ≡ A` and `A · U ≡ 1` modulo `(p, f₀)`, then
`τ(A)^(p^a - 1) = 1` in `𝒜`. -/
theorem poly_teichmuller_root_of_unity [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D U0 p A U A0 B0 A1 B1 k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hp : Γ ⊢[PRAAx] prime p) (hdvd : Γ ⊢[PRAAx] dvd q (pw p k))
    (hfix : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (polySub q F N
          (polyModPow q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0)
            (a * D) A (pw p a)) A) ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (jetAdd q F N (jetScale q F N p A0)
          (polyModMul q F R S N
            (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) f0 B0)))
    (hunit : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (polySub q F N (jetUnit q F R S N)
          (polyModMul q F R S N
            (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) A U)) ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (jetAdd q F N (jetScale q F N p A1)
          (polyModMul q F R S N
            (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) f0 B1))) :
    let G := polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0
    Γ ⊢[PRAAx] polyModPow q F R S N G (a * D)
        (polyTeichmullerLift q F R S N G (a * D) p a D k A) (pred (pw p a)) ≐
      jetUnit q F R S N := by
  intro G
  let d := a * D
  have pos := le_trans Common.one_le_two hq
  have hp1 := le_trans Common.one_le_two hp.andE₁
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prtf_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtf_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtf_lt_of_two_mul_add_one d N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D (coeffScale q F p (coeffUnit q F R S)) U0
    hq hF hR hf0 hD hdeg hU0
  let ζ := polyTeichmullerLift q F R S N G d p a D k A
  let V := polyTeichmullerLift q F R S N G d p a D k U
  have hfix_ζ := poly_teichmuller_fix q F R S N f0 a D U0 p A A0 B0 k
    hq hF hR hf0 ha hD hU0 hN hp hdvd hfix
  have hζV : Γ ⊢[PRAAx] polyModMul q F R S N G d ζ V ≐ jetUnit q F R S N :=
    (poly_teichmuller_mul q F R S N G d p a D k A U hq hF hR hG hd h2d).eqSymm.eqTrans
      ((poly_teichmuller_congr_eq q F R S N f0 a D U0 p (jetUnit q F R S N)
        (polyModMul q F R S N G d A U) _ A1 B1 k
        hq hF hR hf0 ha hD hU0 hN hp hdvd (.eqRefl _) hunit).eqSymm.eqTrans
        (poly_teichmuller_unit q F R S N G d p a D k hq hF hR hG hd))
  have hpa_eq : Γ ⊢[PRAAx] succ (pred (pw p a)) ≐ pw p a := prtf_pred_add_one (pw p a) (pw_one_le hp1 a)
  have hζ_pow_succ : Γ ⊢[PRAAx] polyModMul q F R S N G d (polyModPow q F R S N G d ζ (pred (pw p a))) ζ ≐ ζ :=
    (poly_modPow_succ q F R S N G d ζ (pred (pw p a))).eqSymm.eqTrans
      ((poly_modPow_congr q F R S N G d (.eqRefl ζ) hpa_eq).eqTrans hfix_ζ)
  let Z0 := polyModPow q F R S N G d ζ (pred (pw p a))
  refine (poly_modPow_mod q F R S N G d ζ (pred (pw p a)) hq hF hR hG).eqSymm.eqTrans ?_
  refine (poly_modMul_unit_right q F R S N G d Z0 hq hF hR hG hd).eqSymm.eqTrans ?_
  refine (poly_modMul_congr q F R S N G d (.eqRefl Z0) hζV.eqSymm).eqTrans ?_
  exact (poly_modMul_assoc q F R S N G d Z0 ζ V hq hF hR hG h2d).eqSymm.eqTrans
    ((poly_modMul_congr q F R S N G d hζ_pow_succ (.eqRefl V)).eqTrans hζV)

/-- Exact unit separation of distinct Teichmüller representatives in `𝒜` via `polyRamifiedUnitInv`. -/
theorem poly_teichmuller_separated_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D U0 p X Y U A0 B0 k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hdvd : Γ ⊢[PRAAx] dvd q (pw p k))
    (hinv : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (polySub q F N (jetUnit q F R S N)
          (polyModMul q F R S N
            (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
            (polySub q F N
              (polyTeichmullerLift q F R S N
                (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) p a D k X)
              (polyTeichmullerLift q F R S N
                (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) p a D k Y)) U)) ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (jetAdd q F N (jetScale q F N p A0)
          (polyModMul q F R S N
            (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) f0 B0))) :
    let z_p := coeffScale q F p (coeffUnit q F R S)
    let G := polyRamifiedMod q F R S N f0 D z_p U0
    let Δ := polySub q F N
      (polyTeichmullerLift q F R S N G (a * D) p a D k X)
      (polyTeichmullerLift q F R S N G (a * D) p a D k Y)
    Γ ⊢[PRAAx] polyModMul q F R S N G (a * D) Δ (polyRamifiedUnitInv q F R S N G (a * D) Δ U D k) ≐
      jetUnit q F R S N := by
  intro z_p G Δ
  have hz := prtf_coeffPower_scale_unit_zero q F R S p k hq hF hR hdvd
  have hinv' : Γ ⊢[PRAAx] polyMod q F R S N G (a * D)
      (polySub q F N (jetUnit q F R S N) (polyModMul q F R S N G (a * D) Δ U)) ≐
      polyMod q F R S N G (a * D) (jetAdd q F N (jetAct q F R S N z_p A0)
        (polyModMul q F R S N G (a * D) f0 B0)) :=
    hinv.eqTrans (poly_mod_congr q F R S N G (a * D)
      (jet_add_congr q F N (poly_act_scale_unit q F R S N p A0 hq hF hR).eqSymm (.eqRefl _)))
  exact poly_ramified_unit_lift q F R S N f0 a D z_p k U0 Δ U A0 B0
    hq hF hR hf0 ha hD hU0 hN hz hinv'

/-- Exact geometric sum orthogonality over any monic `R[T]/(G)`:
if `B^t = 1` and `1 - B` is a unit, then `∑_{k < t} B^k = 0 (mod G, T^N)`. -/
theorem poly_modGeoSum_zero_of_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d B U t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hBt : Γ ⊢[PRAAx] polyModPow q F R S N G d B t ≐ jetUnit q F R S N)
    (hU : Γ ⊢[PRAAx] polyModMul q F R S N G d (polySub q F N (jetUnit q F R S N) B) U ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyModGeoSum q F R S N G d B t ≐ jetZero q F N := by
  have pos := le_trans Common.one_le_two hq
  let Ssum := polyModGeoSum q F R S N G d B t
  have hS_eq : Γ ⊢[PRAAx] polyMod q F R S N G d Ssum ≐
      polyModMul q F R S N G d U (polyModMul q F R S N G d (polySub q F N (jetUnit q F R S N) B) Ssum) :=
    (poly_modMul_unit_left q F R S N G d Ssum hq hF hR hG hd).eqSymm.eqTrans
      ((poly_modMul_congr q F R S N G d
        (hU.eqSymm.eqTrans (poly_modMul_comm q F R S N G d _ U hq hF)) (.eqRefl Ssum)).eqTrans
        (poly_modMul_assoc q F R S N G d U _ Ssum hq hF hR hG h2d))
  have hsub0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N) (polyModPow q F R S N G d B t) ≐
      jetZero q F N :=
    (poly_sub_congr q F N (.eqRefl _) hBt).eqTrans
      (poly_sub_self q F N (jetUnit q F R S N) pos (jet_unit_one q F R S N hq hF hR))
  exact ((poly_mod_eq_self_of_trunc q F R S N G d Ssum hq hF hR hG
    (poly_modGeoSum_trunc q F R S N G d B t hq hF hR hG)).eqSymm.eqTrans
    hS_eq).eqTrans
    ((poly_modMul_congr q F R S N G d (.eqRefl U)
      ((poly_modGeoSum_telescope q F R S N G d B t hq hF hR hG hd h2d hB).eqTrans hsub0)).eqTrans
      (poly_modMul_zero_right q F R S N G d U hq hF hR hG))

/-- Orthogonality for any multiple `c` of the root order `L ≥ 1`:
`B^L = 1`, `1 - B` a unit, `L ∣ c` implies `∑_{k < c} B^k = 0 (mod G, T^N)`. -/
theorem poly_modGeoSum_dvd_of_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d B U L c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hL : Γ ⊢[PRAAx] le one L) (hdvd : Γ ⊢[PRAAx] dvd L c)
    (hBL : Γ ⊢[PRAAx] polyModPow q F R S N G d B L ≐ jetUnit q F R S N)
    (hU : Γ ⊢[PRAAx] polyModMul q F R S N G d (polySub q F N (jetUnit q F R S N) B) U ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyModGeoSum q F R S N G d B c ≐ jetZero q F N := by
  have hc_eq : Γ ⊢[PRAAx] c ≐ L * quo c L := eq_of_dvd' (Common.pos_of_one_le hL) hdvd
  have hBc : Γ ⊢[PRAAx] polyModPow q F R S N G d B c ≐ jetUnit q F R S N :=
    (poly_modPow_congr q F R S N G d (.eqRefl B) hc_eq).eqTrans
      ((prtf_modPow_mul_exp q F R S N G d B L (quo c L) hq hF hR hG hd h2d).eqTrans
        ((poly_modPow_congr q F R S N G d hBL (.eqRefl _)).eqTrans
          (poly_modPow_unit q F R S N G d (quo c L) hq hF hR hG hd)))
  exact poly_modGeoSum_zero_of_root q F R S N G d B U c hq hF hR hG hd h2d hB hBc hU

/-! ## Section 3: Primitive Element `γ = w + X` & Power-Basis Recovery (`fr:prop:monic`) -/

private theorem prtf_sub_add_right [ModularCoefficients] (q F N U A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] polySub q F N U (jetAdd q F N A B) ≐
      polySub q F N (polySub q F N U A) B := by
  unfold polySub polyNeg
  exact (jet_add_congr q F N (.eqRefl U) (prtf_jet_scale_add_poly q F N (pred q) A B hq)).eqTrans
    (jet_add_assoc q F N U (jetScale q F N (pred q) A) (jetScale q F N (pred q) B) hq).eqSymm

private theorem prtf_add_sub_cancel [ModularCoefficients] (q F N W X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hW : Γ ⊢[PRAAx] jetScale q F N one W ≐ W)
    (hX : Γ ⊢[PRAAx] jetScale q F N one X ≐ X) :
    Γ ⊢[PRAAx] polySub q F N (jetAdd q F N W X) W ≐ X :=
  (jet_add_congr q F N (jet_add_comm q F N W X) (.eqRefl (polyNeg q F N W))).eqTrans
    ((jet_add_assoc q F N X W (polyNeg q F N W) hq).eqTrans
      ((jet_add_congr q F N (.eqRefl X) (poly_add_neg q F N W hq hW)).eqTrans
        (poly_add_zero q F N X hq hX)))

private theorem prtf_mod_sub_any [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (polySub q F N A B) ≐
      polySub q F N (polyMod q F R S N G d A) (polyMod q F R S N G d B) :=
  (poly_mod_add q F R S N G d A (polyNeg q F N B) hq hF hR hG).eqTrans
    (jet_add_congr q F N (.eqRefl _) (poly_mod_scale q F R S N G d (pred q) B hq hF hR hG))

private theorem prtf_mod_add_sub_self [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (polySub q F N (jetAdd q F N W X) W) ≐
      polyMod q F R S N G d X := by
  have pos := le_trans Common.one_le_two hq
  refine (prtf_mod_sub_any q F R S N G d (jetAdd q F N W X) W hq hF hR hG).eqTrans ?_
  refine (poly_sub_congr q F N (poly_mod_add q F R S N G d W X hq hF hR hG) (.eqRefl _)).eqTrans ?_
  exact prtf_add_sub_cancel q F N (polyMod q F R S N G d W) (polyMod q F R S N G d X)
    pos (poly_mod_red q F R S N G d W hq hF hR hG) (poly_mod_red q F R S N G d X hq hF hR hG)

/-- Compatibility of `ι_E : R[T]/(f₀) → (R[T]/(T^N))/(G)` with modular powers. -/
theorem poly_towerEmbed_pow [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 W a P m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (ha : Γ ⊢[PRAAx] le one a)
    (hf0W : Γ ⊢[PRAAx] polyCompMod q F R S N G d f0 W (succ a) ≐ jetZero q F N)
    (h2a_N : Γ ⊢[PRAAx] le (succ (two * a)) N)
    (hP : Γ ⊢[PRAAx] polyTrunc q F N P a ≐ P) :
    Γ ⊢[PRAAx] polyTowerEmbed q F R S N G d W a (polyModPow q F R S N f0 a P m) ≐
      polyModPow q F R S N G d (polyTowerEmbed q F R S N G d W a P) m := by
  have haN : Γ ⊢[PRAAx] le a N :=
    le_trans (le_trans (le_congr (.eqRefl a) (by ipra_ring : Γ ⊢[PRAAx] a + a ≐ two * a) (le_add_right a a))
      (le_succ_self (two * a))) h2a_N
  ipra_induct m using [subst_polyTowerEmbed, subst_polyModPow]
  · refine (poly_towerEmbed_congr q F R S N G d a (.eqRefl W)
      (poly_modPow_zero_of_one q F R S N f0 a P hq hF hR hf0 ha)).eqTrans ?_
    exact (poly_towerEmbed_unit q F R S N G d W a hq hF hR hG hd ha haN).eqTrans
      (poly_modPow_zero_of_one q F R S N G d _ hq hF hR hG hd).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hG, hd, h2d, hf0, ha, hf0W, h2a_N, hP] using
      [subst_polyTowerEmbed, subst_polyModPow]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, W, a, P]
    refine (poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W')
      (poly_modPow_succ q' F' R' S' N' f0' a' P' m')).eqTrans ?_
    refine (poly_towerEmbed_mul q' F' R' S' N' G' d' f0' W' a' _ P'
      hq hF hR hG hd h2d hf0 hf0W h2a_N
      (poly_modPow_trunc q' F' R' S' N' f0' a' P' m' hq hF hR hf0) hP).eqTrans ?_
    exact (poly_modMul_congr q' F' R' S' N' G' d' ih (.eqRefl _)).eqTrans
      (poly_modPow_succ q' F' R' S' N' G' d' _ m').eqSymm

/-- Primitive element candidate `γ = w + X` in `(R[T]/(T^N)) / (G)`. -/
def polyRamifiedPrimElem (q F R S N G d W X : PTm n) : PTm n :=
  polyMod q F R S N G d (jetAdd q F N W X)
omit [Coefficients] in
ipra_subst polyRamifiedPrimElem [subst_polyMod, subst_jetAdd]

theorem poly_primElem_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d W X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyRamifiedPrimElem q F R S N G d W X) d ≐
      polyRamifiedPrimElem q F R S N G d W X :=
  poly_mod_trunc q F R S N G d (jetAdd q F N W X) hq hF hR hG

/-- Exact characteristic-`p` recovery of `w` from `γ = w + X`: `γ^(p^e) = w` whenever `w^(p^e) = w` and `X^(p^e) = 0`. -/
theorem poly_primElem_char_p_recover [ModularCoefficients] [UnitalCoefficients]
    (p F R S N G d W X e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hG : Γ ⊢[PRAAx] polyMonic p F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hW : Γ ⊢[PRAAx] polyModPow p F R S N G d W (pw p e) ≐ W)
    (hX : Γ ⊢[PRAAx] polyModPow p F R S N G d X (pw p e) ≐ jetZero p F N) :
    Γ ⊢[PRAAx] polyModPow p F R S N G d (polyRamifiedPrimElem p F R S N G d W X) (pw p e) ≐ W := by
  have hp2 := hp.andE₁
  have pos := le_trans Common.one_le_two hp2
  have hW_tr : Γ ⊢[PRAAx] polyTrunc p F N W d ≐ W :=
    (poly_trunc_congr p F N hW.eqSymm (.eqRefl d)).eqTrans
      ((poly_modPow_trunc p F R S N G d W (pw p e) hp2 hF hR hG).eqTrans hW)
  have hW_red := poly_red_of_trunc p F N W d pos hW_tr
  exact (poly_modPow_mod_arg p F R S N G d (jetAdd p F N W X) (pw p e) hp2 hF hR hG).eqTrans
    ((poly_modPow_frobenius_iter_add p F R S N G d W X e hp hF hR hG hd h2d).eqTrans
      ((jet_add_congr p F N hW hX).eqTrans (poly_add_zero p F N W pos hW_red)))

/-- Exact Teichmüller recovery of `w` from `γ = w + X` in `𝒜 = (R[T]/(T^N)) / (f₀^D - p·U₀)`:
`τ(w + X) = w` whenever `w^(p^a) = w` and `X ∈ (p, f₀)`. -/
theorem poly_primElem_teichmuller_recover [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a D U0 p W X A0 B0 k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hp : Γ ⊢[PRAAx] prime p) (hdvd : Γ ⊢[PRAAx] dvd q (pw p k))
    (hW : Γ ⊢[PRAAx] polyModPow q F R S N
      (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) W (pw p a) ≐ W)
    (hX : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) X ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D)
        (jetAdd q F N (jetScale q F N p A0)
          (polyModMul q F R S N
            (polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0) (a * D) f0 B0))) :
    let G := polyRamifiedMod q F R S N f0 D (coeffScale q F p (coeffUnit q F R S)) U0
    Γ ⊢[PRAAx] polyTeichmullerLift q F R S N G (a * D) p a D k
        (polyRamifiedPrimElem q F R S N G (a * D) W X) ≐ W := by
  intro G
  let d := a * D
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prtf_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prtf_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prtf_lt_of_two_mul_add_one d N hN
  have hG := poly_ramifiedMod_monic q F R S N f0 a D (coeffScale q F p (coeffUnit q F R S)) U0
    hq hF hR hf0 hD hdeg hU0
  let γ := polyRamifiedPrimElem q F R S N G d W X
  have hγW_sub : Γ ⊢[PRAAx] polyMod q F R S N G d (polySub q F N γ W) ≐
      polyMod q F R S N G d (jetAdd q F N (jetScale q F N p A0) (polyModMul q F R S N G d f0 B0)) :=
    (prtf_mod_sub_any q F R S N G d γ W hq hF hR hG).eqTrans
      ((poly_sub_congr q F N (poly_mod_idemp q F R S N G d (jetAdd q F N W X) hq hF hR hG) (.eqRefl _)).eqTrans
        ((prtf_mod_sub_any q F R S N G d (jetAdd q F N W X) W hq hF hR hG).eqSymm.eqTrans
          ((prtf_mod_add_sub_self q F R S N G d W X hq hF hR hG).eqTrans hX)))
  have hDk_pos := prtf_pred_add_one (D + k) (le_trans hD (le_add_right D k))
  have hτW : Γ ⊢[PRAAx] polyTeichmullerLift q F R S N G d p a D k W ≐ W :=
    (poly_modPow_congr q F R S N G d (.eqRefl W)
      (congrPw (.eqRefl p) (congrMul (.eqRefl a) hDk_pos.eqSymm))).eqTrans
      (prtf_modPow_pw_fix_iter q F R S N G d W p a (pred (D + k)) hq hF hR hG hd h2d hW)
  exact (poly_teichmuller_congr_eq q F R S N f0 a D U0 p γ W (polySub q F N γ W) A0 B0 k
    hq hF hR hf0 ha hD hU0 hN hp hdvd (.eqRefl _) hγW_sub).eqTrans hτW

/-- Modulo `p`, raising `γ = w + X` to `p^e` keeps `w` up to an explicit `p`-multiple:
`(w + X)^(p^e) = w + p · (C0 + V + polyModPrimeBaseWit(p, w, X, e))`. -/
theorem poly_primElem_pow_mod_p [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d p W X C0 V e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] polyModPow q F R S N G d W (pw p e) ≐ jetAdd q F N W (jetScale q F N p C0))
    (hX : Γ ⊢[PRAAx] polyModPow q F R S N G d X (pw p e) ≐ jetScale q F N p V) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d (polyRamifiedPrimElem q F R S N G d W X) (pw p e) ≐
      jetAdd q F N W (jetScale q F N p
        (jetAdd q F N C0 (jetAdd q F N V (polyModPrimeBaseWit q F R S N G d p W X e)))) := by
  have pos := le_trans Common.one_le_two hq
  refine (poly_modPow_mod_arg q F R S N G d (jetAdd q F N W X) (pw p e) hq hF hR hG).eqTrans ?_
  refine (poly_modPow_add_prime_base q F R S N G d p W X e hq hF hR hG hd h2d hp).eqTrans ?_
  refine (jet_add_congr q F N (jet_add_congr q F N hW hX) (.eqRefl _)).eqTrans ?_
  refine (jet_add_assoc q F N (jetAdd q F N W (jetScale q F N p C0))
    (jetScale q F N p V) _ pos).eqTrans ?_
  refine (jet_add_assoc q F N W (jetScale q F N p C0) _ pos).eqTrans ?_
  exact jet_add_congr q F N (.eqRefl W)
    ((jet_add_congr q F N (.eqRefl _) (prtf_jet_scale_add_poly q F N p V _ pos).eqSymm).eqTrans
      (prtf_jet_scale_add_poly q F N p C0 _ pos).eqSymm)

/-- Hensel recovery program reconstructing `w` from `γ^(p^e)` and an inverse `u₀` of `f₀'(γ^(p^e)) mod p`. -/
def polyPrimRecoverW (q F R S N G d f0 a p u0 γ e k : PTm n) : PTm n :=
  polyNewtonRoot q F R S N G d f0 (succ a) (polyModPow q F R S N G d γ (pw p e)) u0 k
omit [Coefficients] in
ipra_subst polyPrimRecoverW [subst_polyNewtonRoot, subst_polyModPow, PTm.subst_succ, pw]

/-- Companion recovery program reconstructing the ramification parameter `X = γ - w`. -/
def polyPrimRecoverX (q F R S N G d f0 a p u0 γ e k : PTm n) : PTm n :=
  polyMod q F R S N G d (polySub q F N γ (polyPrimRecoverW q F R S N G d f0 a p u0 γ e k))
omit [Coefficients] in
ipra_subst polyPrimRecoverX [subst_polyMod, subst_polySub, subst_polyPrimRecoverW]

theorem poly_primRecoverW_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a p u0 γ e k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyPrimRecoverW q F R S N G d f0 a p u0 γ e k) d ≐
      polyPrimRecoverW q F R S N G d f0 a p u0 γ e k :=
  poly_newtonRoot_trunc q F R S N G d f0 (succ a) _ u0 k
    hq hF hR hG (poly_modPow_trunc q F R S N G d γ (pw p e) hq hF hR hG)

theorem poly_primRecoverX_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a p u0 γ e k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyPrimRecoverX q F R S N G d f0 a p u0 γ e k) d ≐
      polyPrimRecoverX q F R S N G d f0 a p u0 γ e k :=
  poly_mod_trunc q F R S N G d _ hq hF hR hG

/-- Power-basis recovery of `w` from `γ = w + X` (`fr:prop:monic`) over any monic `R[T]/(G)`:
whenever `p^k = 0` in `R`, `f₀(w) = 0`, `f₀'(w) · u₀ ≡ 1 (mod p)`, `w^(p^e) ≡ w (mod p)`, and
`X^(p^e) ≡ 0 (mod p)`, Hensel iteration from `γ^(p^e)` reconstructs `w` with exact equality. -/
theorem poly_primElem_recover_W [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a p W X u0 b0 C0 V e k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hsa : Γ ⊢[PRAAx] le (succ a) N)
    (hp : Γ ⊢[PRAAx] prime p) (hdvd : Γ ⊢[PRAAx] dvd q (pw p k))
    (hW_tr : Γ ⊢[PRAAx] polyTrunc q F N W d ≐ W)
    (hu0_tr : Γ ⊢[PRAAx] polyTrunc q F N u0 d ≐ u0)
    (hfW : Γ ⊢[PRAAx] polyCompMod q F R S N G d f0 W (succ a) ≐ jetZero q F N)
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N f0) W a) u0) ≐
      jetScale q F N p b0)
    (hW_pow : Γ ⊢[PRAAx] polyModPow q F R S N G d W (pw p e) ≐ jetAdd q F N W (jetScale q F N p C0))
    (hX_pow : Γ ⊢[PRAAx] polyModPow q F R S N G d X (pw p e) ≐ jetScale q F N p V) :
    Γ ⊢[PRAAx] polyPrimRecoverW q F R S N G d f0 a p u0
        (polyRamifiedPrimElem q F R S N G d W X) e k ≐ W := by
  have pos := le_trans Common.one_le_two hq
  let γ := polyRamifiedPrimElem q F R S N G d W X
  let w0 := polyModPow q F R S N G d γ (pw p e)
  let zp := polyMod q F R S N G d (jetScale q F N p (jetUnit q F R S N))
  let C1 := jetAdd q F N C0 (jetAdd q F N V (polyModPrimeBaseWit q F R S N G d p W X e))
  have haN : Γ ⊢[PRAAx] le a N := le_trans (le_succ_self a) hsa
  have hma : Γ ⊢[PRAAx] monus (succ a) one ≐ a := (succ_monus_succ a zero).eqTrans (monus_zero a)
  have hzp_k : Γ ⊢[PRAAx] polyModPow q F R S N G d zp k ≐ jetZero q F N :=
    (poly_modPow_mod_arg q F R S N G d _ k hq hF hR hG).eqTrans
      ((poly_modPow_scale q F R S N G d p (jetUnit q F R S N) k hq hF hR hG hd).eqTrans
        ((jet_scale_congr q F N (.eqRefl _) (poly_modPow_unit q F R S N G d k hq hF hR hG hd)).eqTrans
          (jet_scale_dvd q F N (pw p k) _ pos hdvd)))
  have hzp_mul : ∀ M : PTm n,
      Γ ⊢[PRAAx] polyModMul q F R S N G d zp M ≐ polyMod q F R S N G d (jetScale q F N p M) :=
    fun M =>
      (poly_modMul_mod_left q F R S N G d (jetScale q F N p (jetUnit q F R S N)) M hq hF hR hG).eqTrans
        ((poly_modMul_scale_left q F R S N G d p (jetUnit q F R S N) M hq hF hR hG).eqTrans
          ((jet_scale_congr q F N (.eqRefl p) (poly_modMul_unit_left q F R S N G d M hq hF hR hG hd)).eqTrans
            (poly_mod_scale q F R S N G d p M hq hF hR hG).eqSymm))
  have hw0_eq : Γ ⊢[PRAAx] w0 ≐ jetAdd q F N W (jetScale q F N p C1) :=
    poly_primElem_pow_mod_p q F R S N G d p W X C0 V e hq hF hR hG hd h2d hp hW_pow hX_pow
  have hw0_tr : Γ ⊢[PRAAx] polyTrunc q F N w0 d ≐ w0 :=
    poly_modPow_trunc q F R S N G d γ (pw p e) hq hF hR hG
  have hp2_sq : Γ ⊢[PRAAx] polyModPow q F R S N G d (jetScale q F N p C1) two ≐
      jetScale q F N p (jetScale q F N p (polyModPow q F R S N G d C1 two)) :=
    (poly_modPow_scale q F R S N G d p C1 two hq hF hR hG hd).eqTrans
      ((jet_scale_congr q F N (Common.pw_two p) (.eqRefl _)).eqTrans
        (prtf_jet_scale_mul_scale q F N p p _ pos).eqSymm)
  let Q1 := polyCompModTaylorQuot q F R S N G d f0 W (jetScale q F N p C1) (succ a)
  let A1 := jetAdd q F N
    (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N f0) W a) C1)
    (jetScale q F N p (polyModMul q F R S N G d (polyModPow q F R S N G d C1 two) Q1))
  have hf_w0_taylor : Γ ⊢[PRAAx] polyCompMod q F R S N G d f0 w0 (succ a) ≐
      polyMod q F R S N G d (jetScale q F N p A1) := by
    have hlin : Γ ⊢[PRAAx]
        polyModMul q F R S N G d
          (polyCompMod q F R S N G d (polyDeriv q F N f0) W (monus (succ a) one))
          (jetScale q F N p C1) ≐
        jetScale q F N p (polyModMul q F R S N G d
          (polyCompMod q F R S N G d (polyDeriv q F N f0) W a) C1) :=
      (poly_modMul_congr q F R S N G d
        (poly_compMod_congr q F R S N G d (.eqRefl _) (.eqRefl W) hma) (.eqRefl _)).eqTrans
        (prtf_modMul_scale_right q F R S N G d p _ C1 hq hF hR hG)
    have hquad : Γ ⊢[PRAAx]
        polyModMul q F R S N G d (polyModPow q F R S N G d (jetScale q F N p C1) two) Q1 ≐
        jetScale q F N p (jetScale q F N p (polyModMul q F R S N G d (polyModPow q F R S N G d C1 two) Q1)) :=
      (poly_modMul_congr q F R S N G d hp2_sq (.eqRefl Q1)).eqTrans
        ((poly_modMul_scale_left q F R S N G d p _ Q1 hq hF hR hG).eqTrans
          (jet_scale_congr q F N (.eqRefl p) (poly_modMul_scale_left q F R S N G d p _ Q1 hq hF hR hG)))
    have htail_red : Γ ⊢[PRAAx] jetScale q F N one (jetScale q F N p A1) ≐ jetScale q F N p A1 :=
      poly_scale_red q F N p A1 pos
    exact (poly_compMod_congr q F R S N G d (.eqRefl f0) hw0_eq (.eqRefl (succ a))).eqTrans
      ((poly_compMod_taylor q F R S N G d f0 W (jetScale q F N p C1) (succ a) hq hF hR hG h2d hsa).eqTrans
        (poly_mod_congr q F R S N G d
          ((jet_add_congr q F N hfW
            ((jet_add_congr q F N hlin hquad).eqTrans
              (prtf_jet_scale_add_poly q F N p _ _ pos).eqSymm)).eqTrans
            (poly_zero_add q F N _ pos htail_red))))
  have hf_w0 : Γ ⊢[PRAAx] polyCompMod q F R S N G d f0 w0 (succ a) ≐ polyModMul q F R S N G d zp A1 :=
    hf_w0_taylor.eqTrans (hzp_mul A1).eqSymm
  let Q2 := polyCompModTaylorQuot q F R S N G d (polyDeriv q F N f0) W (jetScale q F N p C1) a
  let D1 := jetAdd q F N
    (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N (polyDeriv q F N f0)) W (monus a one)) C1)
    (jetScale q F N p (polyModMul q F R S N G d (polyModPow q F R S N G d C1 two) Q2))
  have hdf_w0 : Γ ⊢[PRAAx]
      polyCompMod q F R S N G d (polyDeriv q F N f0) w0 (monus (succ a) one) ≐
      polyMod q F R S N G d (jetAdd q F N
        (polyCompMod q F R S N G d (polyDeriv q F N f0) W a) (jetScale q F N p D1)) := by
    have hlin2 := prtf_modMul_scale_right q F R S N G d p
      (polyCompMod q F R S N G d (polyDeriv q F N (polyDeriv q F N f0)) W (monus a one)) C1 hq hF hR hG
    have hquad2 : Γ ⊢[PRAAx]
        polyModMul q F R S N G d (polyModPow q F R S N G d (jetScale q F N p C1) two) Q2 ≐
        jetScale q F N p (jetScale q F N p (polyModMul q F R S N G d (polyModPow q F R S N G d C1 two) Q2)) :=
      (poly_modMul_congr q F R S N G d hp2_sq (.eqRefl Q2)).eqTrans
        ((poly_modMul_scale_left q F R S N G d p _ Q2 hq hF hR hG).eqTrans
          (jet_scale_congr q F N (.eqRefl p) (poly_modMul_scale_left q F R S N G d p _ Q2 hq hF hR hG)))
    exact (poly_compMod_congr q F R S N G d (.eqRefl _) hw0_eq hma).eqTrans
      ((poly_compMod_taylor q F R S N G d (polyDeriv q F N f0) W (jetScale q F N p C1) a hq hF hR hG h2d haN).eqTrans
        (poly_mod_congr q F R S N G d
          (jet_add_congr q F N (.eqRefl _)
            ((jet_add_congr q F N hlin2 hquad2).eqTrans
              (prtf_jet_scale_add_poly q F N p _ _ pos).eqSymm))))
  let dfw0 := polyCompMod q F R S N G d (polyDeriv q F N f0) w0 (monus (succ a) one)
  let B2 := jetAdd q F N b0 (polyNeg q F N (polyModMul q F R S N G d D1 u0))
  have hinv_sub_tr : Γ ⊢[PRAAx]
      polyTrunc q F N (polySub q F N (jetUnit q F R S N) (polyModMul q F R S N G d dfw0 u0)) d ≐
      polySub q F N (jetUnit q F R S N) (polyModMul q F R S N G d dfw0 u0) :=
    poly_trunc_sub q F N _ _ d pos
      (poly_trunc_unit q F R S N d hq hF hR hd)
      (poly_modMul_trunc q F R S N G d dfw0 u0 hq hF hR hG)
  have hneg_scale : Γ ⊢[PRAAx]
      polyNeg q F N (jetScale q F N p (polyModMul q F R S N G d D1 u0)) ≐
      jetScale q F N p (polyNeg q F N (polyModMul q F R S N G d D1 u0)) := by
    unfold polyNeg
    exact (prtf_jet_scale_mul_scale q F N (pred q) p _ pos).eqTrans
      ((jet_scale_congr q F N (mul_comm (pred q) p) (.eqRefl _)).eqTrans
        (prtf_jet_scale_mul_scale q F N p (pred q) _ pos).eqSymm)
  have hinv_w0 : Γ ⊢[PRAAx]
      polySub q F N (jetUnit q F R S N) (polyModMul q F R S N G d dfw0 u0) ≐
      polyModMul q F R S N G d zp B2 := by
    have hmul_eq : Γ ⊢[PRAAx] polyModMul q F R S N G d dfw0 u0 ≐
        jetAdd q F N
          (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N f0) W a) u0)
          (jetScale q F N p (polyModMul q F R S N G d D1 u0)) :=
      (poly_modMul_congr q F R S N G d hdf_w0 (.eqRefl u0)).eqTrans
        ((poly_modMul_mod_left q F R S N G d _ u0 hq hF hR hG).eqTrans
          ((poly_modMul_add_left q F R S N G d _ _ u0 hq hF hR hG).eqTrans
            (jet_add_congr q F N (.eqRefl _) (poly_modMul_scale_left q F R S N G d p D1 u0 hq hF hR hG))))
    have hscale_sub : Γ ⊢[PRAAx]
        polySub q F N (jetUnit q F R S N) (polyModMul q F R S N G d dfw0 u0) ≐
        jetScale q F N p B2 :=
      (poly_sub_congr q F N (.eqRefl _) hmul_eq).eqTrans
        ((prtf_sub_add_right q F N (jetUnit q F R S N) _ _ pos).eqTrans
          ((jet_add_congr q F N hinv0 hneg_scale).eqTrans
            (prtf_jet_scale_add_poly q F N p b0 _ pos).eqSymm))
    exact (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG hinv_sub_tr).eqSymm.eqTrans
      ((poly_mod_congr q F R S N G d hscale_sub).eqTrans (hzp_mul B2).eqSymm)
  have he := poly_hensel_exact_root q F R S N G d f0 (succ a) zp k w0 u0 A1 B2
    hq hF hR hG hd h2d hsa hzp_k hw0_tr hu0_tr hf_w0 hinv_w0
  let Wr := polyNewtonRoot q F R S N G d f0 (succ a) w0 u0 k
  let Ur := polyNewtonInv q F R S N G d f0 (succ a) w0 u0 k
  let Cr := polyNewtonWitC q F R S N G d f0 (succ a) zp w0 u0 A1 B2 k
  have hWr_tr := he.andE₁
  have hfWr := he.andE₂.andE₂.andE₂.andE₁
  have hunitWr := he.andE₂.andE₂.andE₂.andE₂.andE₁
  have hWr_eq := he.andE₂.andE₂.andE₂.andE₂.andE₂
  have hw0_mod_W : Γ ⊢[PRAAx] w0 ≐ jetAdd q F N W (polyModMul q F R S N G d zp C1) :=
    (poly_mod_eq_self_of_trunc q F R S N G d w0 hq hF hR hG hw0_tr).eqSymm.eqTrans
      ((poly_mod_congr q F R S N G d hw0_eq).eqTrans
        ((poly_mod_add q F R S N G d W (jetScale q F N p C1) hq hF hR hG).eqTrans
          (jet_add_congr q F N
            (poly_mod_eq_self_of_trunc q F R S N G d W hq hF hR hG hW_tr)
            (hzp_mul C1).eqSymm)))
  let Zdiff := polyModMul q F R S N G d zp (jetAdd q F N C1 Cr)
  have hWr_W : Γ ⊢[PRAAx] Wr ≐ jetAdd q F N W Zdiff :=
    hWr_eq.eqTrans
      ((jet_add_congr q F N hw0_mod_W (.eqRefl _)).eqTrans
        ((jet_add_assoc q F N W (polyModMul q F R S N G d zp C1) (polyModMul q F R S N G d zp Cr) pos).eqTrans
          (jet_add_congr q F N (.eqRefl W)
            (poly_modMul_add_right q F R S N G d zp C1 Cr hq hF hR hG).eqSymm)))
  have hW_red : Γ ⊢[PRAAx] jetScale q F N one W ≐ W := poly_red_of_trunc q F N W d pos hW_tr
  have hZdiff_neg : Γ ⊢[PRAAx] polyNeg q F N Zdiff ≐
      polyModMul q F R S N G d zp (polyNeg q F N (jetAdd q F N C1 Cr)) := by
    unfold polyNeg
    exact (prtf_modMul_scale_right q F R S N G d (pred q) zp (jetAdd q F N C1 Cr) hq hF hR hG).eqSymm
  have hsub_diff : Γ ⊢[PRAAx] polySub q F N W Wr ≐
      polyModMul q F R S N G d zp (polyNeg q F N (jetAdd q F N C1 Cr)) :=
    (poly_sub_congr q F N (.eqRefl W) hWr_W).eqTrans
      ((prtf_sub_add_right q F N W W Zdiff pos).eqTrans
        ((jet_add_congr q F N (poly_sub_self q F N W pos hW_red) (.eqRefl (polyNeg q F N Zdiff))).eqTrans
          ((poly_zero_add q F N (polyNeg q F N Zdiff) pos
            (poly_scale_red q F N (pred q) Zdiff pos)).eqTrans hZdiff_neg)))
  exact (poly_hensel_root_unique_of_unit q F R S N G d f0 (succ a) zp k Wr W Ur
    (polyNeg q F N (jetAdd q F N C1 Cr)) hq hF hR hG hd h2d hsa hzp_k hWr_tr hW_tr hfWr hfW hunitWr hsub_diff).eqSymm

theorem poly_primElem_recover_X [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a p W X u0 b0 C0 V e k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (hsa : Γ ⊢[PRAAx] le (succ a) N)
    (hp : Γ ⊢[PRAAx] prime p) (hdvd : Γ ⊢[PRAAx] dvd q (pw p k))
    (hW_tr : Γ ⊢[PRAAx] polyTrunc q F N W d ≐ W)
    (hX_tr : Γ ⊢[PRAAx] polyTrunc q F N X d ≐ X)
    (hu0_tr : Γ ⊢[PRAAx] polyTrunc q F N u0 d ≐ u0)
    (hfW : Γ ⊢[PRAAx] polyCompMod q F R S N G d f0 W (succ a) ≐ jetZero q F N)
    (hinv0 : Γ ⊢[PRAAx] polySub q F N (jetUnit q F R S N)
      (polyModMul q F R S N G d (polyCompMod q F R S N G d (polyDeriv q F N f0) W a) u0) ≐
      jetScale q F N p b0)
    (hW_pow : Γ ⊢[PRAAx] polyModPow q F R S N G d W (pw p e) ≐ jetAdd q F N W (jetScale q F N p C0))
    (hX_pow : Γ ⊢[PRAAx] polyModPow q F R S N G d X (pw p e) ≐ jetScale q F N p V) :
    Γ ⊢[PRAAx] polyPrimRecoverX q F R S N G d f0 a p u0
        (polyRamifiedPrimElem q F R S N G d W X) e k ≐ X := by
  have hWr := poly_primElem_recover_W q F R S N G d f0 a p W X u0 b0 C0 V e k
    hq hF hR hG hd h2d hsa hp hdvd hW_tr hu0_tr hfW hinv0 hW_pow hX_pow
  exact (poly_mod_congr q F R S N G d (poly_sub_congr q F N (.eqRefl _) hWr)).eqTrans
    ((prtf_mod_sub_any q F R S N G d (polyRamifiedPrimElem q F R S N G d W X) W hq hF hR hG).eqTrans
      ((poly_sub_congr q F N (poly_mod_idemp q F R S N G d (jetAdd q F N W X) hq hF hR hG)
        (.eqRefl (polyMod q F R S N G d W))).eqTrans
        ((prtf_mod_sub_any q F R S N G d (jetAdd q F N W X) W hq hF hR hG).eqSymm.eqTrans
          ((prtf_mod_add_sub_self q F R S N G d W X hq hF hR hG).eqTrans
            (poly_mod_eq_self_of_trunc q F R S N G d X hq hF hR hG hX_tr)))))

/-! ## Section 4: Exact Fourier Gram Orthogonality & Form Contraction -/

private theorem prtf_jetSum_zero_terms [ModularCoefficients]
    (f : PTm 2) (q F N t x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetSum f q F N t x ≐ jetZero q F N := by
  ipra_induct_upto t using [subst_jetSum, subst_jetZero]
  · exact jet_sum_zero f q F N x
  · ipra_step [ih, hi] with [hq] using [subst_jetSum, subst_jetZero]
    exact (jet_sum_succ f _ _ _ _ _).eqTrans
      ((jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi)).eqTrans
        (poly_zero_add _ _ _ (jetZero _ _ _) hq (poly_zero_red _ _ _)))

private theorem prtf_jetSum_single_hit [ModularCoefficients]
    (f : PTm 2) (q F N t x j V : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] lt j t)
    (hhit : Γ ⊢[PRAAx] inst2 f j x ≐ V)
    (hV : Γ ⊢[PRAAx] jetScale q F N one V ≐ V)
    (hoff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetSum f q F N t x ≐ V := by
  have hext : Γ ⊢[PRAAx] jetSum f q F N t x ≐ jetSum f q F N (succ j) x := by
    refine jet_sum_extend f q F N (succ j) t x hq hj ?_
    ipra_enter [hit, hge] with [hq] using [subst_inst2, subst_jetZero, PTm.subst_succ]
    have hlt_ji : _ ⊢[PRAAx] lt (Syn.shift j) (var 0) := hge
    have hne : _ ⊢[PRAAx] neg (var 0 ≐ Syn.shift j) :=
      .impI (lt_irrefl (Syn.shift j) Fm.bot (le_congr (.eqRefl _) Prf.hyp0 hlt_ji.wk))
    exact (hoff.allOpen.wk2.impE hit).impE hne
  have hprefix : Γ ⊢[PRAAx] jetSum f q F N j x ≐ jetZero q F N := by
    refine prtf_jetSum_zero_terms f q F N j x hq ?_
    ipra_enter [hij] with [hj] using [subst_inst2, subst_jetZero]
    have hit : _ ⊢[PRAAx] lt (var 0) (Syn.shift t) :=
      le_trans hij (le_trans (le_succ_self _) hj)
    have hne : _ ⊢[PRAAx] neg (var 0 ≐ Syn.shift j) :=
      .impI (lt_irrefl (Syn.shift j) Fm.bot (le_congr (congrSucc Prf.hyp0) (.eqRefl _) hij.wk))
    exact (hoff.allOpen.wk.impE hit).impE hne
  exact hext.eqTrans
    ((jet_sum_succ f q F N j x).eqTrans
      ((jet_add_congr q F N hprefix hhit).eqTrans (poly_zero_add q F N V hq hV)))

private theorem prtf_mod_jetSum [ModularCoefficients] [UnitalCoefficients]
    (f g : PTm 2) (q F R S N G d t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      polyMod (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift G) (Syn.shift d) (inst2 f (var 0) (Syn.shift x)) ≐
      inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] polyMod q F R S N G d (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_polyMod, subst_jetSum]
  · exact (poly_mod_congr q F R S N G d (jet_sum_zero f q F N x)).eqTrans
      ((poly_mod_zero q F R S N G d hq hF hR hG).eqTrans (jet_sum_zero g q F N y).eqSymm)
  · ipra_step [ih, hi] with [hq, hF, hR, hG] using [subst_polyMod, subst_jetSum]
    exact (poly_mod_congr _ _ _ _ _ _ _ (jet_sum_succ f _ _ _ _ _)).eqTrans
      ((poly_mod_add _ _ _ _ _ _ _ _ _ hq hF hR hG).eqTrans
        ((jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi)).eqTrans
          (jet_sum_succ g _ _ _ _ _).eqSymm))

private theorem prtf_modMul_jetSum_left [ModularCoefficients] [UnitalCoefficients]
    (f g : PTm 2) (q F R S N G d B t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      polyModMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift G) (Syn.shift d) (inst2 f (var 0) (Syn.shift x)) (Syn.shift B) ≐
      inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d (jetSum f q F N t x) B ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_polyModMul, subst_jetSum]
  · exact (poly_modMul_congr q F R S N G d (jet_sum_zero f q F N x) (.eqRefl B)).eqTrans
      ((poly_modMul_zero_left q F R S N G d B hq hF hR hG).eqTrans (jet_sum_zero g q F N y).eqSymm)
  · ipra_step [ih, hi] with [hq, hF, hR, hG] using [subst_polyModMul, subst_jetSum]
    exact (poly_modMul_congr _ _ _ _ _ _ _ (jet_sum_succ f _ _ _ _ _) (.eqRefl _)).eqTrans
      ((poly_modMul_add_left _ _ _ _ _ _ _ _ _ _ hq hF hR hG).eqTrans
        ((jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi)).eqTrans
          (jet_sum_succ g _ _ _ _ _).eqSymm))

private theorem prtf_modMul_jetSum_right [ModularCoefficients] [UnitalCoefficients]
    (f g : PTm 2) (q F R S N G d A t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      polyModMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift G) (Syn.shift d) (Syn.shift A) (inst2 f (var 0) (Syn.shift x)) ≐
      inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_polyModMul, subst_jetSum]
  · exact (poly_modMul_congr q F R S N G d (.eqRefl A) (jet_sum_zero f q F N x)).eqTrans
      ((poly_modMul_zero_right q F R S N G d A hq hF hR hG).eqTrans (jet_sum_zero g q F N y).eqSymm)
  · ipra_step [ih, hi] with [hq, hF, hR, hG] using [subst_polyModMul, subst_jetSum]
    exact (poly_modMul_congr _ _ _ _ _ _ _ (.eqRefl _) (jet_sum_succ f _ _ _ _ _)).eqTrans
      ((poly_modMul_add_right _ _ _ _ _ _ _ _ _ _ hq hF hR hG).eqTrans
        ((jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi)).eqTrans
          (jet_sum_succ g _ _ _ _ _).eqSymm))

private theorem prtf_ramifiedResProj_jetSum [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I t : PTm n)
    (f g : PTm 2) (y1 y2 : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a) (haI : Γ ⊢[PRAAx] lt (a * I) N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      polyRamifiedResProj φ (Syn.shift q₂) (Syn.shift F₂) (Syn.shift R₂) (Syn.shift S₂)
        (Syn.shift x) (Syn.shift N) (Syn.shift f0) (Syn.shift a) (Syn.shift I)
        (inst2 f (var 0) (Syn.shift y1)) ≐
      inst2 g (var 0) (Syn.shift y2))) :
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I (jetSum f q₁ F₁ N t y1) ≐
      jetSum g q₂ F₂ N t y2 := by
  ipra_induct_upto t using [subst_polyRamifiedResProj, subst_jetSum]
  · exact (poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N f0 a I (jet_sum_zero f q₁ F₁ N y1)).eqTrans
      ((poly_ramifiedResProj_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI).eqTrans (jet_sum_zero g q₂ F₂ N y2).eqSymm)
  · ipra_step [ih, hi] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hf0, haI] using
      [subst_polyRamifiedResProj, subst_jetSum]
    exact (poly_ramifiedResProj_congr φ _ _ _ _ _ _ _ _ _ (jet_sum_succ f _ _ _ _ _)).eqTrans
      ((poly_ramifiedResProj_add φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI).eqTrans
        ((jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi)).eqTrans
          (jet_sum_succ g _ _ _ _ _).eqSymm))

private def jetSwapInnerR (H : PTm 3) : PTm 2 :=
  inst3 H (fstT (var 1)) (var 0) (sndT (var 1))

private def jetSwapOuterL (H : PTm 3) : PTm 2 :=
  let hdr := fstT (var 1)
  let qF := fstT hdr
  let Nr := sndT hdr
  jetSum (jetSwapInnerR H) (fstT qF) (sndT qF) (fstT Nr) (sndT Nr) (pairT (var 0) (sndT (var 1)))

private def jetSwapInnerC (H : PTm 3) : PTm 2 :=
  inst3 H (var 0) (fstT (var 1)) (sndT (var 1))

private def jetSwapOuterR (H : PTm 3) : PTm 2 :=
  let hdr := fstT (var 1)
  let qF := fstT hdr
  let Nm := sndT hdr
  jetSum (jetSwapInnerC H) (fstT qF) (sndT qF) (fstT Nm) (sndT Nm) (pairT (var 0) (sndT (var 1)))

omit [Coefficients] in
private theorem prtf_jetSwapInnerR_at (H : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetSwapInnerR H) j (pairT i x) ≐ inst3 H i j x := by
  ipra_eval [jetSwapInnerR, subst_inst3, subst_pairT]
  exact congrInst3 H (fst_pair i x) (.eqRefl j) (snd_pair i x)

omit [Coefficients] in
private theorem prtf_jetSwapInnerC_at (H : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetSwapInnerC H) i (pairT j x) ≐ inst3 H i j x := by
  ipra_eval [jetSwapInnerC, subst_inst3, subst_pairT]
  exact congrInst3 H (.eqRefl i) (fst_pair j x) (snd_pair j x)

private theorem prtf_jetSwapOuterL_at (H : PTm 3) (q F N r x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetSwapOuterL H) i (pairT (pairT (pairT q F) (pairT N r)) x) ≐
      jetSum (jetSwapInnerR H) q F N r (pairT i x) := by
  ipra_eval [jetSwapOuterL, subst_jetSum, subst_pairT]

private theorem prtf_jetSwapOuterR_at (H : PTm 3) (q F N m x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetSwapOuterR H) j (pairT (pairT (pairT q F) (pairT N m)) x) ≐
      jetSum (jetSwapInnerC H) q F N m (pairT j x) := by
  ipra_eval [jetSwapOuterR, subst_jetSum, subst_pairT]

private theorem prtf_jetSum_add [ModularCoefficients]
    (f g u : PTm 2) (q F N t x y z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ inst2 u (var 0) (Syn.shift z) ≐
      jetAdd (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 f (var 0) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetSum u q F N t z ≐ jetAdd q F N (jetSum f q F N t x) (jetSum g q F N t y) := by
  ipra_induct_upto t using [subst_jetSum, subst_jetAdd]
  · exact (jet_sum_zero u q F N z).eqTrans
      ((poly_zero_add q F N (jetZero q F N) hq (poly_zero_red q F N)).eqSymm.eqTrans
        (jet_add_congr q F N (jet_sum_zero f q F N x).eqSymm (jet_sum_zero g q F N y).eqSymm))
  · ipra_step [ih, hi] with [hq] using [subst_jetSum, subst_jetAdd]
    ipra_scope k sh Δ shifting [q, F, N, x, y, z]
    let Sf := jetSum f q' F' N' k x'
    let Sg := jetSum g q' F' N' k y'
    let tf := inst2 f k x'
    let tg := inst2 g k y'
    have hstep : Δ ⊢[PRAAx] jetAdd q' F' N' (jetAdd q' F' N' Sf Sg) (jetAdd q' F' N' tf tg) ≐
        jetAdd q' F' N' (jetAdd q' F' N' Sf tf) (jetAdd q' F' N' Sg tg) :=
      (jet_add_assoc q' F' N' Sf Sg (jetAdd q' F' N' tf tg) hq).eqTrans
        ((jet_add_congr q' F' N' (.eqRefl Sf)
          ((jet_add_assoc q' F' N' Sg tf tg hq).eqSymm.eqTrans
            ((jet_add_congr q' F' N' (jet_add_comm q' F' N' Sg tf) (.eqRefl tg)).eqTrans
              (jet_add_assoc q' F' N' tf Sg tg hq)))).eqTrans
          (jet_add_assoc q' F' N' Sf tf (jetAdd q' F' N' Sg tg) hq).eqSymm)
    exact (jet_sum_succ u q' F' N' k z').eqTrans
      ((jet_add_congr q' F' N' ih (h.allOpen.wk2.impE hi)).eqTrans
        (hstep.eqTrans (jet_add_congr q' F' N' (jet_sum_succ f q' F' N' k x').eqSymm
          (jet_sum_succ g q' F' N' k y').eqSymm)))

private theorem prtf_jetSum_swap [ModularCoefficients]
    (H : PTm 3) (q F N m r x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx]
      jetSum (jetSwapOuterL H) q F N m (pairT (pairT (pairT q F) (pairT N r)) x) ≐
      jetSum (jetSwapOuterR H) q F N r (pairT (pairT (pairT q F) (pairT N m)) x) := by
  ipra_induct m using [subst_jetSum, subst_pairT]
  · refine (jet_sum_zero (jetSwapOuterL H) q F N _).eqTrans ?_
    refine (prtf_jetSum_zero_terms (jetSwapOuterR H) q F N r _ hq ?_).eqSymm
    ipra_enter [_hj] using [subst_inst2, subst_pairT, subst_jetZero]
    ipra_scope j sh Δ shifting [q, F, N, r, x]
    exact (prtf_jetSwapOuterR_at H q' F' N' zero x' j).eqTrans
      (jet_sum_zero (jetSwapInnerC H) q' F' N' (pairT j x'))
  · ipra_step [ih] with [hq] using [subst_jetSum, subst_pairT]
    ipra_scope k sh Δ shifting [q, F, N, r, x]
    refine (jet_sum_succ (jetSwapOuterL H) q' F' N' k _).eqTrans ?_
    refine (jet_add_congr q' F' N' ih (prtf_jetSwapOuterL_at H q' F' N' r' x' k)).eqTrans ?_
    refine (prtf_jetSum_add (jetSwapOuterR H) (jetSwapInnerR H) (jetSwapOuterR H)
      q' F' N' r'
      (pairT (pairT (pairT q' F') (pairT N' k)) x')
      (pairT k x')
      (pairT (pairT (pairT q' F') (pairT N' (succ k))) x') hq ?_).eqSymm
    ipra_enter [_hj] using [subst_inst2, subst_pairT, subst_jetAdd]
    ipra_scope j sh2 Δ2 shifting [q', F', N', k, r', x']
    exact (prtf_jetSwapOuterR_at H q'' F'' N'' (succ k') x'' j).eqTrans
      ((jet_sum_succ (jetSwapInnerC H) q'' F'' N'' k' (pairT j x'')).eqTrans
        (jet_add_congr q'' F'' N''
          (prtf_jetSwapOuterR_at H q'' F'' N'' k' x'' j).eqSymm
          ((prtf_jetSwapInnerC_at H k' j x'').eqTrans
            (prtf_jetSwapInnerR_at H k' j x'').eqSymm)))

private theorem prtf_jetSum_const_unit [ModularCoefficients] [UnitalCoefficients]
    (f : PTm 2) (q F R S N t x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        jetUnit (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetSum f q F N t x ≐ jetScale q F N t (jetUnit q F R S N) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct_upto t using [subst_jetSum, subst_jetScale, subst_jetUnit]
  · exact (jet_sum_zero f q F N x).eqTrans (prtf_jet_scale_zero q F N (jetUnit q F R S N) pos).eqSymm
  · ipra_step [ih, hi] with [pos, hq, hF, hR] using [subst_jetSum, subst_jetScale, subst_jetUnit]
    ipra_scope k sh Δ shifting [q, F, R, S, N, x]
    have hunit1 := jet_unit_one q' F' R' S' N' hq hF hR
    refine (jet_sum_succ f q' F' N' k x').eqTrans ?_
    refine (jet_add_congr q' F' N' ih ((h.allOpen.wk2.impE hi).eqTrans hunit1.eqSymm)).eqTrans ?_
    exact (jet_scale_add q' F' N' k one (jetUnit q' F' R' S' N') pos).eqSymm.eqTrans
      (jet_scale_congr q' F' N' (by ipra_ring : Δ ⊢[PRAAx] k + one ≐ succ k) (.eqRefl _))

private def jetModPowSeqBody : PTm 2 :=
  let L := fstT (var 1)
  let R1 := sndT (var 1)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let dB := sndT R1
  polyModPow (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT nG) (sndT nG) (fstT dB) (sndT dB) (var 0)

private theorem prtf_jetSum_pow_eq_geoSum [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d B t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx]
      jetSum jetModPowSeqBody q F N t
        (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d B))) ≐
      polyModGeoSum q F R S N G d B t := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct t using [subst_jetSum, subst_polyModGeoSum, subst_pairT]
  · exact (jet_sum_zero jetModPowSeqBody q F N _).eqTrans
      (poly_modGeoSum_zero q F R S N G d B).eqSymm
  · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_jetSum, subst_polyModGeoSum, subst_pairT]
    ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, B]
    have hbody : Δ ⊢[PRAAx]
        inst2 jetModPowSeqBody k (pairT (pairT (pairT q' F') (pairT R' S')) (pairT (pairT N' G') (pairT d' B'))) ≐
        polyModPow q' F' R' S' N' G' d' B' k := by
      ipra_eval [jetModPowSeqBody, subst_polyModPow, subst_pairT]
    refine (jet_sum_succ jetModPowSeqBody q' F' N' k _).eqTrans ?_
    refine (jet_add_congr q' F' N' ih hbody).eqTrans ?_
    exact (poly_mod_eq_self_of_trunc q' F' R' S' N' G' d' _ hq hF hR hG
      (poly_trunc_add q' F' N' _ _ d' pos
        (poly_modGeoSum_trunc q' F' R' S' N' G' d' B' k hq hF hR hG)
        (poly_modPow_trunc q' F' R' S' N' G' d' B' k hq hF hR hG))).eqSymm.eqTrans
      (poly_modGeoSum_succ q' F' R' S' N' G' d' B' k).eqSymm

/-- Fourier kernel entry `ζ^(j · k) (mod G, T^N)`. -/
def polyFourierEntry (q F R S N G d ζ j k : PTm n) : PTm n :=
  polyModPow q F R S N G d ζ (j * k)
omit [Coefficients] in
ipra_subst polyFourierEntry [subst_polyModPow, PTm.subst_mul]

theorem poly_fourierEntry_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ j k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyFourierEntry q F R S N G d ζ j k) d ≐
      polyFourierEntry q F R S N G d ζ j k :=
  poly_modPow_trunc q F R S N G d ζ (j * k) hq hF hR hG

private def polyFourierGramData (q F R S N G d ζ ζinv j1 j2 : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S))
    (pairT (pairT N G) (pairT d (pairT (pairT ζ ζinv) (pairT j1 j2))))
omit [Coefficients] in
ipra_subst polyFourierGramData

private def polyFourierGramBody : PTm 2 :=
  let L := fstT (var 1)
  let R1 := sndT (var 1)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let tail := sndT R1
  let pjj := sndT tail
  let zz := fstT pjj
  let jj := sndT pjj
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT tail
  polyModMul q F R S N G d
    (polyFourierEntry q F R S N G d (fstT zz) (fstT jj) (var 0))
    (polyFourierEntry q F R S N G d (sndT zz) (sndT jj) (var 0))

private theorem poly_fourierGram_body (q F R S N G d ζ ζinv j1 j2 k : PTm n) :
    Γ ⊢[PRAAx] inst2 polyFourierGramBody k (polyFourierGramData q F R S N G d ζ ζinv j1 j2) ≐
      polyModMul q F R S N G d
        (polyFourierEntry q F R S N G d ζ j1 k) (polyFourierEntry q F R S N G d ζinv j2 k) := by
  ipra_eval [polyFourierGramBody, polyFourierGramData, subst_polyModMul, subst_polyFourierEntry]

/-- Fourier Gram entry `G(j₁, j₂) = ∑_{k < L} ζ^(j₁ k) · ζ⁻¹^(j₂ k) (mod G, T^N)`. -/
def polyFourierGram (q F R S N G d ζ ζinv L j1 j2 : PTm n) : PTm n :=
  jetSum polyFourierGramBody q F N L (polyFourierGramData q F R S N G d ζ ζinv j1 j2)
omit [Coefficients] in
ipra_subst polyFourierGram [subst_jetSum, subst_polyFourierGramData]

theorem poly_fourierGram_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ ζinv L j1 j2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyFourierGram q F R S N G d ζ ζinv L j1 j2) d ≐
      polyFourierGram q F R S N G d ζ ζinv L j1 j2 := by
  have pos := le_trans Common.one_le_two hq
  refine prtf_jetSum_trunc polyFourierGramBody q F N d L _ pos ?_
  ipra_enter [_hk] with [pos, hq, hF, hR, hG] using [subst_polyFourierGramData, subst_polyTrunc]
  ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, ζ, ζinv, j1, j2]
  exact (poly_trunc_congr q' F' N' (poly_fourierGram_body q' F' R' S' N' G' d' ζ' ζinv' j1' j2' k) (.eqRefl d')).eqTrans
    ((poly_modMul_trunc q' F' R' S' N' G' d' _ _ hq hF hR hG).eqTrans
      (poly_fourierGram_body q' F' R' S' N' G' d' ζ' ζinv' j1' j2' k).eqSymm)

/-- Diagonal Fourier Gram value: `G(j, j) = L · 1` whenever `ζ · ζ⁻¹ = 1`. -/
theorem poly_ramified_fourier_gram_diag [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ ζinv L j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hinv : Γ ⊢[PRAAx] polyModMul q F R S N G d ζ ζinv ≐ jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyFourierGram q F R S N G d ζ ζinv L j j ≐
      jetScale q F N L (jetUnit q F R S N) := by
  refine prtf_jetSum_const_unit polyFourierGramBody q F R S N L _ hq hF hR ?_
  ipra_enter [_hk] with [hq, hF, hR, hG, hd, h2d, hinv] using
    [subst_polyFourierGramData, subst_jetUnit]
  ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, ζ, ζinv, j]
  exact (poly_fourierGram_body q' F' R' S' N' G' d' ζ' ζinv' j' j' k).eqTrans
    ((poly_modPow_mul q' F' R' S' N' G' d' ζ' ζinv' (j' * k) hq hF hR hG hd h2d).eqSymm.eqTrans
      ((poly_modPow_congr q' F' R' S' N' G' d' hinv (.eqRefl (j' * k))).eqTrans
        (poly_modPow_unit q' F' R' S' N' G' d' (j' * k) hq hF hR hG hd)))

/-- Scaled unit diagonal value: if `u · L ≡ 1 (mod q)`, then `u · G(j, j) = 1`. -/
theorem poly_ramified_fourier_gram_diag_unit [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ ζinv L u j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hinv : Γ ⊢[PRAAx] polyModMul q F R S N G d ζ ζinv ≐ jetUnit q F R S N)
    (huL : Γ ⊢[PRAAx] rem (u * L) q ≐ one) :
    Γ ⊢[PRAAx] jetScale q F N u (polyFourierGram q F R S N G d ζ ζinv L j j) ≐
      jetUnit q F R S N := by
  have pos := le_trans Common.one_le_two hq
  exact (jet_scale_congr q F N (.eqRefl u)
      (poly_ramified_fourier_gram_diag q F R S N G d ζ ζinv L j hq hF hR hG hd h2d hinv)).eqTrans
    ((prtf_jet_scale_mul_scale q F N u L (jetUnit q F R S N) pos).eqTrans
      ((prtf_jet_scale_rem q F N (u * L) (jetUnit q F R S N) pos).eqTrans
        ((jet_scale_congr q F N huL (.eqRefl _)).eqTrans
          (jet_unit_one q F R S N hq hF hR))))

private theorem prtf_neg_scale_pred_pw_self [ModularCoefficients]
    (p F N a V : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one a)
    (hV : Γ ⊢[PRAAx] jetScale p F N one V ≐ V) :
    Γ ⊢[PRAAx] polyNeg p F N (jetScale p F N (pred (pw p a)) V) ≐ V := by
  have hp2 := hp.andE₁
  have pos := le_trans Common.one_le_two hp2
  have hp1 := pos
  have hppred : Γ ⊢[PRAAx] succ (pred p) ≐ p := prtf_pred_add_one p hp1
  have ha_pos : Γ ⊢[PRAAx] succ (pred a) ≐ a := prtf_pred_add_one a ha
  have hP_pos : Γ ⊢[PRAAx] succ (pred (pw p a)) ≐ pw p a := prtf_pred_add_one (pw p a) (pw_one_le hp1 a)
  have hP_mul : Γ ⊢[PRAAx] pw p a ≐ pw p (pred a) * p :=
    (congrPw (.eqRefl p) ha_pos.eqSymm).eqTrans (pw_succ p (pred a))
  have harith : Γ ⊢[PRAAx] pred p * pred (pw p a) + pw p (pred a) * p ≐ p * pred (pw p a) + one := by
    have hp_step : Γ ⊢[PRAAx] pred p * pred (pw p a) + pw p (pred a) * p ≐
        pred p * pred (pw p a) + succ (pred (pw p a)) :=
      congrAdd (.eqRefl _) (hP_mul.eqSymm.eqTrans hP_pos.eqSymm)
    refine hp_step.eqTrans ?_
    exact (by ipra_ring : Γ ⊢[PRAAx] pred p * pred (pw p a) + succ (pred (pw p a)) ≐
        succ (pred p) * pred (pw p a) + one).eqTrans
      (congrAdd (congrMul hppred (.eqRefl _)) (.eqRefl one))
  have hdvd1 : Γ ⊢[PRAAx] dvd p (pw p (pred a) * p) :=
    dvd_of_eq' (Common.pos_of_one_le hp1) (mul_comm (pw p (pred a)) p)
  have hdvd2 : Γ ⊢[PRAAx] dvd p (p * pred (pw p a)) :=
    dvd_of_eq' (Common.pos_of_one_le hp1) (.eqRefl _)
  have hadd0 : Γ ⊢[PRAAx]
      jetScale p F N (pred p * pred (pw p a) + pw p (pred a) * p) V ≐
      jetScale p F N (pred p * pred (pw p a)) V :=
    (jet_scale_add p F N (pred p * pred (pw p a)) (pw p (pred a) * p) V pos).eqTrans
      ((jet_add_congr p F N (.eqRefl _) (jet_scale_dvd p F N (pw p (pred a) * p) V pos hdvd1)).eqTrans
        (poly_add_zero p F N _ pos (poly_scale_red p F N _ V pos)))
  have hrhs : Γ ⊢[PRAAx] jetScale p F N (p * pred (pw p a) + one) V ≐ V :=
    (jet_scale_add p F N (p * pred (pw p a)) one V pos).eqTrans
      ((jet_add_congr p F N (jet_scale_dvd p F N (p * pred (pw p a)) V pos hdvd2) hV).eqTrans
        (poly_zero_add p F N V pos hV))
  unfold polyNeg
  exact (prtf_jet_scale_mul_scale p F N (pred p) (pred (pw p a)) V pos).eqTrans
    (hadd0.eqSymm.eqTrans ((jet_scale_congr p F N harith (.eqRefl V)).eqTrans hrhs))

/-- Characteristic-`p` diagonal normalization: at `L = p^a - 1`, `-G(j, j) = 1`. -/
theorem poly_ramified_fourier_gram_diag_char_p [ModularCoefficients] [UnitalCoefficients]
    (p F R S N G d ζ ζinv a j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hG : Γ ⊢[PRAAx] polyMonic p F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N) (ha : Γ ⊢[PRAAx] le one a)
    (hinv : Γ ⊢[PRAAx] polyModMul p F R S N G d ζ ζinv ≐ jetUnit p F R S N) :
    Γ ⊢[PRAAx] polyNeg p F N (polyFourierGram p F R S N G d ζ ζinv (pred (pw p a)) j j) ≐
      jetUnit p F R S N :=
  have hp2 := hp.andE₁
  (jet_scale_congr p F N (.eqRefl (pred p))
    (poly_ramified_fourier_gram_diag p F R S N G d ζ ζinv (pred (pw p a)) j hp2 hF hR hG hd h2d hinv)).eqTrans
    (prtf_neg_scale_pred_pw_self p F N a (jetUnit p F R S N) hp ha (jet_unit_one p F R S N hp2 hF hR))

private theorem prtf_modPow_inv_pow [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ ζinv L : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hζL : Γ ⊢[PRAAx] polyModPow q F R S N G d ζ L ≐ jetUnit q F R S N)
    (hinv : Γ ⊢[PRAAx] polyModMul q F R S N G d ζ ζinv ≐ jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyModPow q F R S N G d ζinv L ≐ jetUnit q F R S N :=
  (poly_modPow_mod q F R S N G d ζinv L hq hF hR hG).eqSymm.eqTrans
    ((poly_modMul_unit_right q F R S N G d _ hq hF hR hG hd).eqSymm.eqTrans
      ((poly_modMul_congr q F R S N G d (.eqRefl _) hζL.eqSymm).eqTrans
        ((poly_modPow_mul q F R S N G d ζinv ζ L hq hF hR hG hd h2d).eqSymm.eqTrans
          ((poly_modPow_congr q F R S N G d ((poly_modMul_comm q F R S N G d ζinv ζ hq hF).eqTrans hinv)
            (.eqRefl L)).eqTrans
            (poly_modPow_unit q F R S N G d L hq hF hR hG hd)))))

/-- Off-diagonal Fourier Gram orthogonality: `G(j₁, j₂) = 0` whenever `ζ^L = 1`, `ζ · ζ⁻¹ = 1`,
and `1 - ζ^(j₁) · ζ⁻¹^(j₂)` is a unit modulo `(G, T^N)`. -/
theorem poly_ramified_fourier_gram_off [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ ζinv L U j1 j2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hζL : Γ ⊢[PRAAx] polyModPow q F R S N G d ζ L ≐ jetUnit q F R S N)
    (hinv : Γ ⊢[PRAAx] polyModMul q F R S N G d ζ ζinv ≐ jetUnit q F R S N)
    (hU : Γ ⊢[PRAAx] polyModMul q F R S N G d
      (polySub q F N (jetUnit q F R S N)
        (polyModMul q F R S N G d (polyModPow q F R S N G d ζ j1) (polyModPow q F R S N G d ζinv j2))) U ≐
      jetUnit q F R S N) :
    Γ ⊢[PRAAx] polyFourierGram q F R S N G d ζ ζinv L j1 j2 ≐ jetZero q F N := by
  let B1 := polyModPow q F R S N G d ζ j1
  let B2 := polyModPow q F R S N G d ζinv j2
  let ratio := polyModMul q F R S N G d B1 B2
  have hB1L : Γ ⊢[PRAAx] polyModPow q F R S N G d B1 L ≐ jetUnit q F R S N :=
    (prtf_modPow_mul_exp q F R S N G d ζ j1 L hq hF hR hG hd h2d).eqSymm.eqTrans
      ((poly_modPow_congr q F R S N G d (.eqRefl ζ) (mul_comm j1 L)).eqTrans
        ((prtf_modPow_mul_exp q F R S N G d ζ L j1 hq hF hR hG hd h2d).eqTrans
          ((poly_modPow_congr q F R S N G d hζL (.eqRefl j1)).eqTrans
            (poly_modPow_unit q F R S N G d j1 hq hF hR hG hd))))
  have hζinvL := prtf_modPow_inv_pow q F R S N G d ζ ζinv L hq hF hR hG hd h2d hζL hinv
  have hB2L : Γ ⊢[PRAAx] polyModPow q F R S N G d B2 L ≐ jetUnit q F R S N :=
    (prtf_modPow_mul_exp q F R S N G d ζinv j2 L hq hF hR hG hd h2d).eqSymm.eqTrans
      ((poly_modPow_congr q F R S N G d (.eqRefl ζinv) (mul_comm j2 L)).eqTrans
        ((prtf_modPow_mul_exp q F R S N G d ζinv L j2 hq hF hR hG hd h2d).eqTrans
          ((poly_modPow_congr q F R S N G d hζinvL (.eqRefl j2)).eqTrans
            (poly_modPow_unit q F R S N G d j2 hq hF hR hG hd))))
  have hratioL : Γ ⊢[PRAAx] polyModPow q F R S N G d ratio L ≐ jetUnit q F R S N :=
    (poly_modPow_mul q F R S N G d B1 B2 L hq hF hR hG hd h2d).eqTrans
      ((poly_modMul_congr q F R S N G d hB1L hB2L).eqTrans
        ((poly_modMul_unit_left q F R S N G d (jetUnit q F R S N) hq hF hR hG hd).eqTrans
          (poly_mod_unit q F R S N G d hq hF hR hG hd)))
  have hratio_red : Γ ⊢[PRAAx] jetScale q F N one ratio ≐ ratio :=
    poly_modMul_red q F R S N G d B1 B2 hq hF hR hG
  have hsum_geo : Γ ⊢[PRAAx] polyFourierGram q F R S N G d ζ ζinv L j1 j2 ≐
      jetSum jetModPowSeqBody q F N L
        (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d ratio))) := by
    dsimp only [ratio, B1, B2]
    refine jet_sum_congr polyFourierGramBody jetModPowSeqBody q F N L _ _ ?_
    ipra_enter [_hk] with [hq, hF, hR, hG, hd, h2d] using
      [subst_polyFourierGramData, subst_inst2, subst_pairT, subst_polyModMul, subst_polyModPow]
    ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, ζ, ζinv, j1, j2]
    have hjB1k : Δ ⊢[PRAAx] polyFourierEntry q' F' R' S' N' G' d' ζ' j1' k ≐
        polyModPow q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' ζ' j1') k :=
      prtf_modPow_mul_exp q' F' R' S' N' G' d' ζ' j1' k hq hF hR hG hd h2d
    have hjB2k : Δ ⊢[PRAAx] polyFourierEntry q' F' R' S' N' G' d' ζinv' j2' k ≐
        polyModPow q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' ζinv' j2') k :=
      prtf_modPow_mul_exp q' F' R' S' N' G' d' ζinv' j2' k hq hF hR hG hd h2d
    have hpow_at : Δ ⊢[PRAAx]
        inst2 jetModPowSeqBody k
          (pairT (pairT (pairT q' F') (pairT R' S')) (pairT (pairT N' G')
            (pairT d' (polyModMul q' F' R' S' N' G' d'
              (polyModPow q' F' R' S' N' G' d' ζ' j1')
              (polyModPow q' F' R' S' N' G' d' ζinv' j2'))))) ≐
        polyModPow q' F' R' S' N' G' d'
          (polyModMul q' F' R' S' N' G' d'
            (polyModPow q' F' R' S' N' G' d' ζ' j1')
            (polyModPow q' F' R' S' N' G' d' ζinv' j2')) k := by
      ipra_eval [jetModPowSeqBody, subst_polyModPow, subst_polyModMul, subst_pairT]
    exact (poly_fourierGram_body q' F' R' S' N' G' d' ζ' ζinv' j1' j2' k).eqTrans
      ((poly_modMul_congr q' F' R' S' N' G' d' hjB1k hjB2k).eqTrans
        ((poly_modPow_mul q' F' R' S' N' G' d' _ _ k hq hF hR hG hd h2d).eqSymm.eqTrans
          hpow_at.eqSymm))
  exact hsum_geo.eqTrans
    ((prtf_jetSum_pow_eq_geoSum q F R S N G d ratio L hq hF hR hG).eqTrans
      (poly_modGeoSum_zero_of_root q F R S N G d ratio U L hq hF hR hG hd h2d hratio_red hratioL hU))

private def polyFourierFormData (q F R S N G d ζ c k : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d (pairT ζ (pairT c k))))
omit [Coefficients] in
ipra_subst polyFourierFormData

private def polyFourierFormBody : PTm 2 :=
  let L := fstT (var 1)
  let R1 := sndT (var 1)
  let qF := fstT L
  let rs := sndT L
  let nG := fstT R1
  let tail := sndT R1
  let zck := sndT tail
  let ck := sndT zck
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT tail
  polyModMul q F R S N G d
    (entry (fstT ck) (var 0))
    (polyFourierEntry q F R S N G d (fstT zck) (var 0) (sndT ck))

private theorem poly_fourierForm_body (q F R S N G d ζ c k j : PTm n) :
    Γ ⊢[PRAAx] inst2 polyFourierFormBody j (polyFourierFormData q F R S N G d ζ c k) ≐
      polyModMul q F R S N G d (entry c j) (polyFourierEntry q F R S N G d ζ j k) := by
  ipra_eval [polyFourierFormBody, polyFourierFormData, subst_polyModMul, subst_entry, subst_polyFourierEntry]

/-- Forward Fourier form `Φ(c, k) = ∑_{j < L} c_j · ζ^(j · k) (mod G, T^N)`. -/
def polyFourierForm (q F R S N G d ζ L c k : PTm n) : PTm n :=
  jetSum polyFourierFormBody q F N L (polyFourierFormData q F R S N G d ζ c k)
omit [Coefficients] in
ipra_subst polyFourierForm [subst_jetSum, subst_polyFourierFormData]

theorem poly_fourierForm_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ L c k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyFourierForm q F R S N G d ζ L c k) d ≐
      polyFourierForm q F R S N G d ζ L c k := by
  have pos := le_trans Common.one_le_two hq
  refine prtf_jetSum_trunc polyFourierFormBody q F N d L _ pos ?_
  ipra_enter [_hj] with [pos, hq, hF, hR, hG] using [subst_polyFourierFormData, subst_polyTrunc]
  ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, ζ, c, k]
  exact (poly_trunc_congr q' F' N' (poly_fourierForm_body q' F' R' S' N' G' d' ζ' c' k' j) (.eqRefl d')).eqTrans
    ((poly_modMul_trunc q' F' R' S' N' G' d' _ _ hq hF hR hG).eqTrans
      (poly_fourierForm_body q' F' R' S' N' G' d' ζ' c' k' j).eqSymm)

private def polyFourierContractData (q F R S N G d ζ ζinv L c j0 : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S))
    (pairT (pairT N G) (pairT d (pairT (pairT ζ ζinv) (pairT L (pairT c j0)))))
omit [Coefficients] in
ipra_subst polyFourierContractData

private def polyFourierContractBody : PTm 2 :=
  let L0 := fstT (var 1)
  let R1 := sndT (var 1)
  let qF := fstT L0
  let rs := sndT L0
  let nG := fstT R1
  let tail := sndT R1
  let pzz := sndT tail
  let zz := fstT pzz
  let lcj := sndT pzz
  let cj := sndT lcj
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT tail
  polyModMul q F R S N G d
    (polyFourierForm q F R S N G d (fstT zz) (fstT lcj) (fstT cj) (var 0))
    (polyFourierEntry q F R S N G d (sndT zz) (sndT cj) (var 0))

private theorem poly_fourierContract_body (q F R S N G d ζ ζinv L c j0 k : PTm n) :
    Γ ⊢[PRAAx] inst2 polyFourierContractBody k (polyFourierContractData q F R S N G d ζ ζinv L c j0) ≐
      polyModMul q F R S N G d
        (polyFourierForm q F R S N G d ζ L c k)
        (polyFourierEntry q F R S N G d ζinv j0 k) := by
  ipra_eval [polyFourierContractBody, polyFourierContractData, subst_polyModMul,
    subst_polyFourierForm, subst_polyFourierEntry]

/-- Fourier contraction `∑_{k < L} Φ(c, k) · ζ⁻¹^(j₀ · k) (mod G, T^N)`. -/
def polyFourierContract (q F R S N G d ζ ζinv L c j0 : PTm n) : PTm n :=
  jetSum polyFourierContractBody q F N L (polyFourierContractData q F R S N G d ζ ζinv L c j0)
omit [Coefficients] in
ipra_subst polyFourierContract [subst_jetSum, subst_polyFourierContractData]

theorem poly_fourierContract_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ ζinv L c j0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyFourierContract q F R S N G d ζ ζinv L c j0) d ≐
      polyFourierContract q F R S N G d ζ ζinv L c j0 := by
  have pos := le_trans Common.one_le_two hq
  refine prtf_jetSum_trunc polyFourierContractBody q F N d L _ pos ?_
  ipra_enter [_hk] with [pos, hq, hF, hR, hG] using [subst_polyFourierContractData, subst_polyTrunc]
  ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, ζ, ζinv, L, c, j0]
  exact (poly_trunc_congr q' F' N' (poly_fourierContract_body q' F' R' S' N' G' d' ζ' ζinv' L' c' j0' k) (.eqRefl d')).eqTrans
    ((poly_modMul_trunc q' F' R' S' N' G' d' _ _ hq hF hR hG).eqTrans
      (poly_fourierContract_body q' F' R' S' N' G' d' ζ' ζinv' L' c' j0' k).eqSymm)

private def polyFourierCellH : PTm 3 :=
  let L0 := fstT (var 2)
  let R1 := sndT (var 2)
  let qF := fstT L0
  let rs := sndT L0
  let nG := fstT R1
  let tail := sndT R1
  let pzz := sndT tail
  let zz := fstT pzz
  let cj := sndT pzz
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT tail
  let j := var 1
  let k := var 0
  polyModMul q F R S N G d
    (entry (fstT cj) j)
    (polyModMul q F R S N G d
      (polyFourierEntry q F R S N G d (fstT zz) j k)
      (polyFourierEntry q F R S N G d (sndT zz) (sndT cj) k))

private def polyFourierOuterGramBody : PTm 2 :=
  let L0 := fstT (var 1)
  let R1 := sndT (var 1)
  let qF := fstT L0
  let rs := sndT L0
  let nG := fstT R1
  let tail := sndT R1
  let pzz := sndT tail
  let zz := fstT pzz
  let lcj := sndT pzz
  let cj := sndT lcj
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT nG
  let G := sndT nG
  let d := fstT tail
  polyModMul q F R S N G d
    (entry (fstT cj) (var 0))
    (polyFourierGram q F R S N G d (fstT zz) (sndT zz) (fstT lcj) (var 0) (sndT cj))

private theorem prtf_fourierOuterGram_body (q F R S N G d ζ ζinv L c j0 j : PTm n) :
    Γ ⊢[PRAAx] inst2 polyFourierOuterGramBody j (polyFourierContractData q F R S N G d ζ ζinv L c j0) ≐
      polyModMul q F R S N G d (entry c j) (polyFourierGram q F R S N G d ζ ζinv L j j0) := by
  ipra_eval [polyFourierOuterGramBody, polyFourierContractData, subst_polyModMul,
    subst_entry, subst_polyFourierGram]

/-- Fourier contraction reduced via Gram matrix hypotheses:
`∑_{k < L} Φ(c, k) · ζ⁻¹^(j₀ k) = L · (c_{j₀} mod G)`. -/
theorem poly_ramified_fourier_form_contraction_of_gram [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ ζinv L c j0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hj0 : Γ ⊢[PRAAx] lt j0 L)
    (hdiag : Γ ⊢[PRAAx] polyFourierGram q F R S N G d ζ ζinv L j0 j0 ≐
      jetScale q F N L (jetUnit q F R S N))
    (hoff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶ neg (var 0 ≐ Syn.shift j0) ⟶
      polyFourierGram (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift G) (Syn.shift d) (Syn.shift ζ) (Syn.shift ζinv) (Syn.shift L)
        (var 0) (Syn.shift j0) ≐
      jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))) :
    Γ ⊢[PRAAx] polyFourierContract q F R S N G d ζ ζinv L c j0 ≐
      jetScale q F N L (polyMod q F R S N G d (entry c j0)) := by
  have pos := le_trans Common.one_le_two hq
  let hx := pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d (pairT (pairT ζ ζinv) (pairT c j0))))
  have hexpand : Γ ⊢[PRAAx] polyFourierContract q F R S N G d ζ ζinv L c j0 ≐
      jetSum (jetSwapOuterL polyFourierCellH) q F N L (pairT (pairT (pairT q F) (pairT N L)) hx) := by
    dsimp only [hx]
    refine jet_sum_congr polyFourierContractBody (jetSwapOuterL polyFourierCellH) q F N L _ _ ?_
    ipra_enter [_hk] with [hq, hF, hR, hG, h2d] using
      [subst_polyFourierContractData, subst_pairT, subst_inst2]
    ipra_scope k sh Δ shifting [q, F, R, S, N, G, d, ζ, ζinv, L, c, j0]
    refine (poly_fourierContract_body q' F' R' S' N' G' d' ζ' ζinv' L' c' j0' k).eqTrans ?_
    refine .eqTrans ?_
      (prtf_jetSwapOuterL_at polyFourierCellH q' F' N' L'
        (pairT (pairT (pairT q' F') (pairT R' S')) (pairT (pairT N' G') (pairT d' (pairT (pairT ζ' ζinv') (pairT c' j0'))))) k).eqSymm
    unfold polyFourierForm
    refine prtf_modMul_jetSum_left polyFourierFormBody (jetSwapInnerR polyFourierCellH)
      q' F' R' S' N' G' d' (polyFourierEntry q' F' R' S' N' G' d' ζinv' j0' k) L' _ _ hq hF hR hG ?_
    ipra_enter [_hj] with [hq, hF, hR, hG, h2d] using
      [subst_polyFourierFormData, subst_inst2, subst_pairT, subst_polyModMul]
    ipra_scope j sh2 Δ2 shifting [q', F', N', R', S', G', d', ζ', ζinv', c', j0', k]
    have hcell : Δ2 ⊢[PRAAx] inst2 (jetSwapInnerR polyFourierCellH) j
        (pairT k' (pairT (pairT (pairT q'' F'') (pairT R'' S''))
          (pairT (pairT N'' G'') (pairT d'' (pairT (pairT ζ'' ζinv'') (pairT c'' j0'')))))) ≐
        polyModMul q'' F'' R'' S'' N'' G'' d'' (entry c'' j)
          (polyModMul q'' F'' R'' S'' N'' G'' d''
            (polyFourierEntry q'' F'' R'' S'' N'' G'' d'' ζ'' j k')
            (polyFourierEntry q'' F'' R'' S'' N'' G'' d'' ζinv'' j0'' k')) := by
      refine (prtf_jetSwapInnerR_at polyFourierCellH k' j _).eqTrans ?_
      ipra_eval [polyFourierCellH, subst_polyModMul, subst_entry, subst_polyFourierEntry, subst_pairT]
    exact (poly_modMul_congr q'' F'' R'' S'' N'' G'' d''
        (poly_fourierForm_body q'' F'' R'' S'' N'' G'' d'' ζ'' c'' k' j) (.eqRefl _)).eqTrans
      ((poly_modMul_assoc q'' F'' R'' S'' N'' G'' d'' (entry c'' j)
        (polyFourierEntry q'' F'' R'' S'' N'' G'' d'' ζ'' j k')
        (polyFourierEntry q'' F'' R'' S'' N'' G'' d'' ζinv'' j0'' k') hq hF hR hG h2d).eqTrans
        hcell.eqSymm)
  have hcontract_sum : Γ ⊢[PRAAx]
      jetSum (jetSwapOuterR polyFourierCellH) q F N L (pairT (pairT (pairT q F) (pairT N L)) hx) ≐
      jetSum polyFourierOuterGramBody q F N L (polyFourierContractData q F R S N G d ζ ζinv L c j0) := by
    dsimp only [hx]
    refine jet_sum_congr (jetSwapOuterR polyFourierCellH) polyFourierOuterGramBody q F N L _ _ ?_
    ipra_enter [_hj] with [hq, hF, hR, hG] using
      [subst_pairT, subst_polyFourierContractData, subst_inst2]
    ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, ζ, ζinv, L, c, j0]
    refine (prtf_jetSwapOuterR_at polyFourierCellH q' F' N' L'
      (pairT (pairT (pairT q' F') (pairT R' S')) (pairT (pairT N' G') (pairT d' (pairT (pairT ζ' ζinv') (pairT c' j0'))))) j).eqTrans ?_
    refine .eqTrans ?_ (prtf_fourierOuterGram_body q' F' R' S' N' G' d' ζ' ζinv' L' c' j0' j).eqSymm
    unfold polyFourierGram
    refine (prtf_modMul_jetSum_right polyFourierGramBody (jetSwapInnerC polyFourierCellH)
      q' F' R' S' N' G' d' (entry c' j) L' _ _ hq hF hR hG ?_).eqSymm
    ipra_enter [_hk] with [hq, hF, hR, hG] using
      [subst_polyFourierGramData, subst_inst2, subst_pairT, subst_polyModMul]
    ipra_scope k sh2 Δ2 shifting [q', F', N', R', S', G', d', ζ', ζinv', c', j0', j]
    have hcell : Δ2 ⊢[PRAAx] inst2 (jetSwapInnerC polyFourierCellH) k
        (pairT j' (pairT (pairT (pairT q'' F'') (pairT R'' S''))
          (pairT (pairT N'' G'') (pairT d'' (pairT (pairT ζ'' ζinv'') (pairT c'' j0'')))))) ≐
        polyModMul q'' F'' R'' S'' N'' G'' d'' (entry c'' j')
          (polyModMul q'' F'' R'' S'' N'' G'' d''
            (polyFourierEntry q'' F'' R'' S'' N'' G'' d'' ζ'' j' k)
            (polyFourierEntry q'' F'' R'' S'' N'' G'' d'' ζinv'' j0'' k)) := by
      refine (prtf_jetSwapInnerC_at polyFourierCellH k j' _).eqTrans ?_
      ipra_eval [polyFourierCellH, subst_polyModMul, subst_entry, subst_polyFourierEntry, subst_pairT]
    exact (poly_modMul_congr q'' F'' R'' S'' N'' G'' d'' (.eqRefl (entry c'' j'))
        (poly_fourierGram_body q'' F'' R'' S'' N'' G'' d'' ζ'' ζinv'' j' j0'' k)).eqTrans hcell.eqSymm
  have hsingle : Γ ⊢[PRAAx]
      jetSum polyFourierOuterGramBody q F N L (polyFourierContractData q F R S N G d ζ ζinv L c j0) ≐
      jetScale q F N L (polyMod q F R S N G d (entry c j0)) := by
    refine prtf_jetSum_single_hit polyFourierOuterGramBody q F N L _ j0
      (jetScale q F N L (polyMod q F R S N G d (entry c j0))) pos hj0 ?_
      (poly_scale_red q F N L _ pos) ?_
    · exact (prtf_fourierOuterGram_body q F R S N G d ζ ζinv L c j0 j0).eqTrans
        ((poly_modMul_congr q F R S N G d (.eqRefl (entry c j0)) hdiag).eqTrans
          ((prtf_modMul_scale_right q F R S N G d L (entry c j0) (jetUnit q F R S N) hq hF hR hG).eqTrans
            (jet_scale_congr q F N (.eqRefl L) (poly_modMul_unit_right q F R S N G d (entry c j0) hq hF hR hG hd))))
    · ipra_enter [hj, hne] with [hq, hF, hR, hG] using
        [subst_polyFourierContractData, subst_inst2, subst_jetZero, subst_neg]
      ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, ζ, ζinv, L, c, j0]
      exact (prtf_fourierOuterGram_body q' F' R' S' N' G' d' ζ' ζinv' L' c' j0' j).eqTrans
        ((poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _) ((hoff.allOpen.wk2.impE hj).impE hne)).eqTrans
          (poly_modMul_zero_right q' F' R' S' N' G' d' _ hq hF hR hG))
  exact hexpand.eqTrans
    ((prtf_jetSum_swap polyFourierCellH q F N L L hx pos).eqTrans (hcontract_sum.eqTrans hsingle))

/-- Full constructive Fourier contraction: if `ζ^L = 1`, `ζ · ζ⁻¹ = 1`, `j₀ < L`, and
`Ubody` provides explicit modular inverses of `1 - ζ^j · ζ⁻¹^(j₀)` for `j < L, j ≠ j₀`,
then `∑_{k < L} Φ(c, k) · ζ⁻¹^(j₀ k) = L · (c_{j₀} mod G)`. -/
theorem poly_ramified_fourier_form_contraction [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ ζinv L c j0 : PTm n) (Ubody : PTm 2) (u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hj0 : Γ ⊢[PRAAx] lt j0 L)
    (hζL : Γ ⊢[PRAAx] polyModPow q F R S N G d ζ L ≐ jetUnit q F R S N)
    (hinv : Γ ⊢[PRAAx] polyModMul q F R S N G d ζ ζinv ≐ jetUnit q F R S N)
    (hU : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶ neg (var 0 ≐ Syn.shift j0) ⟶
      polyModMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift G) (Syn.shift d)
        (polySub (Syn.shift q) (Syn.shift F) (Syn.shift N)
          (jetUnit (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N))
          (polyModMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
            (Syn.shift G) (Syn.shift d)
            (polyModPow (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
              (Syn.shift G) (Syn.shift d) (Syn.shift ζ) (var 0))
            (polyModPow (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
              (Syn.shift G) (Syn.shift d) (Syn.shift ζinv) (Syn.shift j0))))
        (inst2 Ubody (var 0) (Syn.shift u)) ≐
      jetUnit (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N))) :
    Γ ⊢[PRAAx] polyFourierContract q F R S N G d ζ ζinv L c j0 ≐
      jetScale q F N L (polyMod q F R S N G d (entry c j0)) := by
  refine poly_ramified_fourier_form_contraction_of_gram q F R S N G d ζ ζinv L c j0
    hq hF hR hG hd h2d hj0
    (poly_ramified_fourier_gram_diag q F R S N G d ζ ζinv L j0 hq hF hR hG hd h2d hinv) ?_
  ipra_enter [hj, hne] with [hq, hF, hR, hG, hd, h2d, hζL, hinv] using
    [subst_polyFourierGram, subst_jetZero, subst_neg]
  ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, ζ, ζinv, L, j0]
  have hU_at : Δ ⊢[PRAAx]
      polyModMul q' F' R' S' N' G' d'
        (polySub q' F' N' (jetUnit q' F' R' S' N')
          (polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' ζ' j)
            (polyModPow q' F' R' S' N' G' d' ζinv' j0')))
        (inst2 Ubody j (Syn.shift u)) ≐
      jetUnit q' F' R' S' N' :=
    (hU.allOpen.wk2.impE hj).impE hne
  exact poly_ramified_fourier_gram_off q' F' R' S' N' G' d' ζ' ζinv' L' (inst2 Ubody j (Syn.shift u)) j j0'
    hq hF hR hG hd h2d hζL hinv hU_at

/-- Normalized Fourier contraction recovery when `u_L · L ≡ 1 (mod q)`. -/
theorem poly_ramified_fourier_form_contraction_inv [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d ζ ζinv L uL c j0 : PTm n) (Ubody : PTm 2) (u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (hd : Γ ⊢[PRAAx] le one d)
    (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hj0 : Γ ⊢[PRAAx] lt j0 L)
    (hζL : Γ ⊢[PRAAx] polyModPow q F R S N G d ζ L ≐ jetUnit q F R S N)
    (hinv : Γ ⊢[PRAAx] polyModMul q F R S N G d ζ ζinv ≐ jetUnit q F R S N)
    (hU : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶ neg (var 0 ≐ Syn.shift j0) ⟶
      polyModMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift G) (Syn.shift d)
        (polySub (Syn.shift q) (Syn.shift F) (Syn.shift N)
          (jetUnit (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N))
          (polyModMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
            (Syn.shift G) (Syn.shift d)
            (polyModPow (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
              (Syn.shift G) (Syn.shift d) (Syn.shift ζ) (var 0))
            (polyModPow (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
              (Syn.shift G) (Syn.shift d) (Syn.shift ζinv) (Syn.shift j0))))
        (inst2 Ubody (var 0) (Syn.shift u)) ≐
      jetUnit (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)))
    (huL : Γ ⊢[PRAAx] rem (uL * L) q ≐ one) :
    Γ ⊢[PRAAx] jetScale q F N uL (polyFourierContract q F R S N G d ζ ζinv L c j0) ≐
      polyMod q F R S N G d (entry c j0) := by
  have pos := le_trans Common.one_le_two hq
  exact (jet_scale_congr q F N (.eqRefl uL)
      (poly_ramified_fourier_form_contraction q F R S N G d ζ ζinv L c j0 Ubody u
        hq hF hR hG hd h2d hj0 hζL hinv hU)).eqTrans
    ((prtf_jet_scale_mul_scale q F N uL L _ pos).eqTrans
      ((prtf_jet_scale_rem q F N (uL * L) _ pos).eqTrans
        ((jet_scale_congr q F N huL (.eqRefl _)).eqTrans
          (poly_mod_red q F R S N G d (entry c j0) hq hF hR hG))))

private theorem prtf_ramifiedResProj_fourierForm [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 ζ₁ L c k I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hID : Γ ⊢[PRAAx] le I D) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    let G_I := jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x f0) I
    let ζ₂ := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I ζ₁
    let c₂ := polyTowerVecMap φ N x L c
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyFourierForm q₁ F₁ R₁ S₁ N G (a * D) ζ₁ L c k) ≐
      polyFourierForm q₂ F₂ R₂ S₂ N G_I (a * I) ζ₂ L c₂ k := by
  intro G G_I ζ₂ c₂
  have hdeg := prtf_lt_of_two_mul_add_one (a * D) N hN
  have hN0 := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI := lt_of_le_of_lt (prtf_mul_le_mul_left a I D hID) hdeg
  have hf0' := jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hGI := poly_monic_power q₂ F₂ R₂ S₂ N (jetMap φ N x f0) a I hq₂ hF₂ hR₂ hN0 hf0' haI
  dsimp only [G, G_I, ζ₂, c₂]
  unfold polyFourierForm
  refine prtf_ramifiedResProj_jetSum φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I L
    polyFourierFormBody polyFourierFormBody _ _
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI ?_
  ipra_enter [hj] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hz0, hf0, hD, hN, hU0, hID, hGI] using
    [subst_polyRamifiedResProj, subst_polyFourierFormData, subst_polyRamifiedMod,
     subst_polyTowerVecMap, subst_jetMap, subst_jetPower, subst_inst2, PTm.subst_mul]
  ipra_scope j sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, f0₁' := f0,
    a, D, z, U0, ζ₁, L, c, k, I]
  let G' := polyRamifiedMod q₁' F₁' R₁' S₁' N' f0₁' D' z' U0'
  let G_I' := jetPower q₂' F₂' R₂' S₂' N' (jetMap φ N' x' f0₁') I'
  let ζ₂' := polyRamifiedResProj φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I' ζ₁'
  let c₂' := polyTowerVecMap φ N' x' L' c'
  have hpow := poly_ramifiedResProj_pow φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' D' z' U0'
    ζ₁' I' (j * k') hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID
  have hc_entry := poly_towerVecMap_at φ N' x' L' c' j hj
  have hproj_c : Δ ⊢[PRAAx]
      polyRamifiedResProj φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I' (entry c' j) ≐
      polyMod q₂' F₂' R₂' S₂' N' G_I' (a' * I') (entry c₂' j) :=
    poly_mod_congr q₂' F₂' R₂' S₂' N' G_I' (a' * I') hc_entry.eqSymm
  exact (poly_ramifiedResProj_congr φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I'
      (poly_fourierForm_body q₁' F₁' R₁' S₁' N' G' (a' * D') ζ₁' c' k' j)).eqTrans
    ((poly_ramifiedResProj_mul φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' D' z' U0'
        (entry c' j) (polyFourierEntry q₁' F₁' R₁' S₁' N' G' (a' * D') ζ₁' j k') I'
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID).eqTrans
      ((poly_modMul_congr q₂' F₂' R₂' S₂' N' G_I' (a' * I') hproj_c hpow).eqTrans
        ((poly_modMul_mod_left q₂' F₂' R₂' S₂' N' G_I' (a' * I') (entry c₂' j)
            (polyFourierEntry q₂' F₂' R₂' S₂' N' G_I' (a' * I') ζ₂' j k')
            hq₂ hF₂ hR₂ hGI).eqTrans
          (poly_fourierForm_body q₂' F₂' R₂' S₂' N' G_I' (a' * I') ζ₂' c₂' k' j).eqSymm)))

/-- Commutation of the residue projection `π_I : 𝒜 → k[X]/(X^I)` with `polyFourierContract`. -/
theorem poly_ramifiedResProj_fourierContract [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 ζ₁ ζinv₁ L c j0 I : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hID : Γ ⊢[PRAAx] le I D) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    let G_I := jetPower q₂ F₂ R₂ S₂ N (jetMap φ N x f0) I
    let ζ₂ := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I ζ₁
    let ζinv₂ := polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I ζinv₁
    let c₂ := polyTowerVecMap φ N x L c
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyFourierContract q₁ F₁ R₁ S₁ N G (a * D) ζ₁ ζinv₁ L c j0) ≐
      polyFourierContract q₂ F₂ R₂ S₂ N G_I (a * I) ζ₂ ζinv₂ L c₂ j0 := by
  intro G G_I ζ₂ ζinv₂ c₂
  have hdeg := prtf_lt_of_two_mul_add_one (a * D) N hN
  have haI := lt_of_le_of_lt (prtf_mul_le_mul_left a I D hID) hdeg
  dsimp only [G, G_I, ζ₂, ζinv₂, c₂]
  unfold polyFourierContract
  refine prtf_ramifiedResProj_jetSum φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I L
    polyFourierContractBody polyFourierContractBody _ _
    hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI ?_
  ipra_enter [_hk] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hz0, hf0, hD, hN, hU0, hID] using
    [subst_polyRamifiedResProj, subst_polyFourierContractData, subst_polyRamifiedMod,
     subst_polyTowerVecMap, subst_jetMap, subst_jetPower, subst_inst2, PTm.subst_mul]
  ipra_scope k sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, f0₁' := f0, a, D, z, U0, ζ₁, ζinv₁, L, c, j0, I]
  let G' := polyRamifiedMod q₁' F₁' R₁' S₁' N' f0₁' D' z' U0'
  let G_I' := jetPower q₂' F₂' R₂' S₂' N' (jetMap φ N' x' f0₁') I'
  let ζ₂' := polyRamifiedResProj φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I' ζ₁'
  let ζinv₂' := polyRamifiedResProj φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I' ζinv₁'
  let c₂' := polyTowerVecMap φ N' x' L' c'
  have hform := prtf_ramifiedResProj_fourierForm φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' D' z' U0'
    ζ₁' L' c' k I' hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID
  have hpow0 := poly_ramifiedResProj_pow φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' D' z' U0'
    ζinv₁' I' (j0' * k) hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID
  exact (poly_ramifiedResProj_congr φ q₂' F₂' R₂' S₂' x' N' f0₁' a' I'
      (poly_fourierContract_body q₁' F₁' R₁' S₁' N' G' (a' * D') ζ₁' ζinv₁' L' c' j0' k)).eqTrans
    ((poly_ramifiedResProj_mul φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' f0₁' a' D' z' U0'
        (polyFourierForm q₁' F₁' R₁' S₁' N' G' (a' * D') ζ₁' L' c' k)
        (polyFourierEntry q₁' F₁' R₁' S₁' N' G' (a' * D') ζinv₁' j0' k) I'
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hN hU0 hID).eqTrans
      ((poly_modMul_congr q₂' F₂' R₂' S₂' N' G_I' (a' * I') hform hpow0).eqTrans
        (poly_fourierContract_body q₂' F₂' R₂' S₂' N' G_I' (a' * I') ζ₂' ζinv₂' L' c₂' j0' k).eqSymm))

/-- Lifted Fourier contraction from `𝒜` to the residue quotient `𝒜̄_I = k[X]/(X^I)`:
whenever Fourier contraction holds in `𝒜`, projecting to `𝒜̄_I` yields `L · π_I(c_{j₀})`. -/
theorem poly_ramified_fourier_lift_contraction [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 ζ ζinv L c j0 I : PTm n)
    (Ubody : PTm 2) (u : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a) (ha : Γ ⊢[PRAAx] le one a)
    (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hj0 : Γ ⊢[PRAAx] lt j0 L)
    (hζL : Γ ⊢[PRAAx] polyModPow q₁ F₁ R₁ S₁ N
      (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) ζ L ≐ jetUnit q₁ F₁ R₁ S₁ N)
    (hinv : Γ ⊢[PRAAx] polyModMul q₁ F₁ R₁ S₁ N
      (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) (a * D) ζ ζinv ≐ jetUnit q₁ F₁ R₁ S₁ N)
    (hU : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶ neg (var 0 ≐ Syn.shift j0) ⟶
      polyModMul (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N)
        (polyRamifiedMod (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁)
          (Syn.shift N) (Syn.shift f0) (Syn.shift D) (Syn.shift z) (Syn.shift U0))
        (Syn.shift a * Syn.shift D)
        (polySub (Syn.shift q₁) (Syn.shift F₁) (Syn.shift N)
          (jetUnit (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N))
          (polyModMul (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N)
            (polyRamifiedMod (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁)
              (Syn.shift N) (Syn.shift f0) (Syn.shift D) (Syn.shift z) (Syn.shift U0))
            (Syn.shift a * Syn.shift D)
            (polyModPow (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N)
              (polyRamifiedMod (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁)
                (Syn.shift N) (Syn.shift f0) (Syn.shift D) (Syn.shift z) (Syn.shift U0))
              (Syn.shift a * Syn.shift D) (Syn.shift ζ) (var 0))
            (polyModPow (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N)
              (polyRamifiedMod (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁)
                (Syn.shift N) (Syn.shift f0) (Syn.shift D) (Syn.shift z) (Syn.shift U0))
              (Syn.shift a * Syn.shift D) (Syn.shift ζinv) (Syn.shift j0))))
        (inst2 Ubody (var 0) (Syn.shift u)) ≐
      jetUnit (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N))) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    Γ ⊢[PRAAx] polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I
        (polyFourierContract q₁ F₁ R₁ S₁ N G (a * D) ζ ζinv L c j0) ≐
      jetScale q₂ F₂ N L (polyRamifiedResProj φ q₂ F₂ R₂ S₂ x N f0 a I (entry c j0)) := by
  intro G
  have hD := le_trans hI hID
  have hd : Γ ⊢[PRAAx] le one (a * D) := le_trans ha (prtf_mul_le_self_left a D hD)
  have h2d := prtf_le_two_mul_of_add_one (a * D) one N hN
  have hdeg := prtf_lt_of_two_mul_add_one (a * D) N hN
  have haI := lt_of_le_of_lt (prtf_mul_le_mul_left a I D hID) hdeg
  have hG := poly_ramifiedMod_monic q₁ F₁ R₁ S₁ N f0 a D z U0 hq₁ hF₁ hR₁ hf0 hD hdeg hU0
  have hU' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶ neg (var 0 ≐ Syn.shift j0) ⟶
      polyModMul (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N)
        (Syn.shift G) (Syn.shift (a * D))
        (polySub (Syn.shift q₁) (Syn.shift F₁) (Syn.shift N)
          (jetUnit (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N))
          (polyModMul (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N)
            (Syn.shift G) (Syn.shift (a * D))
            (polyModPow (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N)
              (Syn.shift G) (Syn.shift (a * D)) (Syn.shift ζ) (var 0))
            (polyModPow (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N)
              (Syn.shift G) (Syn.shift (a * D)) (Syn.shift ζinv) (Syn.shift j0))))
        (inst2 Ubody (var 0) (Syn.shift u)) ≐
      jetUnit (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁) (Syn.shift N)) := by
    have hsG : Syn.shift G =
        polyRamifiedMod (Syn.shift q₁) (Syn.shift F₁) (Syn.shift R₁) (Syn.shift S₁)
          (Syn.shift N) (Syn.shift f0) (Syn.shift D) (Syn.shift z) (Syn.shift U0) := by
      dsimp only [G]
      rw [Syn.shift, subst_polyRamifiedMod]
      rfl
    have hsd : Syn.shift (a * D) = Syn.shift a * Syn.shift D := by
      rw [Syn.shift, PTm.subst_mul]
      rfl
    rw [hsG, hsd]
    exact hU
  have hcon := poly_ramified_fourier_form_contraction q₁ F₁ R₁ S₁ N G (a * D) ζ ζinv L c j0 Ubody u
    hq₁ hF₁ hR₁ hG hd h2d hj0 hζL hinv hU'
  exact (poly_ramifiedResProj_congr φ q₂ F₂ R₂ S₂ x N f0 a I hcon).eqTrans
    ((poly_ramifiedResProj_scale φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a I L
      (polyMod q₁ F₁ R₁ S₁ N G (a * D) (entry c j0))
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0 haI).eqTrans
      (jet_scale_congr q₂ F₂ N (.eqRefl L)
        (poly_ramifiedResProj_mod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D z U0 (entry c j0) I
          hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hz0 hf0 hD hdeg hU0 hID)))

end LeanProofs.IPRA.Algebra.FiniteSeries
