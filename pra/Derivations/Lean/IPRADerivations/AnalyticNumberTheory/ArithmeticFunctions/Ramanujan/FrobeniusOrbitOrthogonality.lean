import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CyclicOrthogonality
import IPRADerivations.Core.Powers
import IPRADerivations.Core.Fubini

/-! # Frobenius-orbit sums and exact Frobenius-orbit orthogonality modulo `E_{M*K}`

Continues `CyclicOrthogonality.lean` and `single_place_packets.md` (§"Irreducible
factors and cyclic sums", lines 122–141, and §"Rational arithmetic for the packets",
lines 199–206) inside `Prf PRAAx`, with zero `GRH/` imports:

- Definitions: `frobHitCount`, `frobOrbitVec`, `frobPairInner`, `frobPairingCount`,
  `frobPairingAvg`, `frobShiftSum`, `frobShiftVec`, and `frobMatchCount`.
- Readback & recursion:
  - `frobOrbitVec_at`, `frobPairingAvg_at`, `frobShiftVec_at`,
  - `frobOrbitVec_zero`, `frobOrbitVec_succ`,
  - `frobShiftVec_zero`, `frobShiftVec_succ`,
  - `frobOrbitVec_mul_conjugate_at`: coordinate readback of `F_b(e) * conj(F_{b'}(e))`.
- Exact pairing reduction & orthogonality modulo `E_{M*K}`:
  - `frobPairingCount_eq_shift_sum`: `frobPairingCount M p m b b' c ≐ m * frobShiftSum M p m b b' c`,
  - `frobPairingAvg_eq_frobShiftVec`: `frobPairingAvg M p m b b' ≐ frobShiftVec M p m b b'`,
  - `frobShiftVec_mul_projector`,
  - `frobPairingAvg_mul_projector`,
  - `frobPairingAvg_mul_projector_same_orbit`, `frobPairingAvg_mul_projector_diff_orbit`,
  - `frobMatchCount_eq_zero_of_all_ne`, `frobMatchCount_eq_one_of_full_orbit`. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors
  (modSub subst_modSub modSub_lt rem_add_modSub modSub_mod_left modSub_mod_right
    rem_cancel_left rem_idem sum_rotate)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_pow_left dvd_of_eq')
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add subst_add add_guard multiply subst_multiply multiply_guard
  recode subst_recode recode_guard)
open RationalAlgebra (add_congr multiply_congr positive_product)
open RationalDivision (rationalEq_of_eq recode_eq_of_rationalEq add_recode_left add_recode_right
  multiply_one_left)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed normalize_fixed_point)
open RationalRepresentations (represents_add represents_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents natCode_congr)
open private rationalProjectorBody from
  IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RationalProjector
open private cyclicHitBody from
  IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CyclicOrthogonality

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Local substitution, modular, and rational helpers -/

private theorem congrPw {a a' m m' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] pw a m ≐ pw a' m' :=
  congrAp2 powF hm ha

private theorem subst_rem {m k : ℕ} (σ : Fin m → PTm k) (a b : PTm m) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem, subst_ap2]

private theorem subst_pw_local {m k : ℕ} (σ : Fin m → PTm k) (a b : PTm m) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp [pw, subst_ap2]

private theorem subst_sumF_app {m k : ℕ} (σ : Fin m → PTm k) (f : PTm 2) (N x : PTm m) :
    Syn.subst σ (ap2 (sumF f) N x) = ap2 (sumF f) (Syn.subst σ N) (Syn.subst σ x) := by
  simp [subst_ap2]

private theorem pos_of_one_le {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  Common.pos_of_one_le ha

private theorem split_at_lt {M k : PTm n} (hk : Γ ⊢[PRAAx] lt k M) :
    Γ ⊢[PRAAx] M ≐ k + one + monus M (succ k) :=
  (eq_add_of_le hk).eqTrans (by ipra_ring)

private theorem coprime_of_pow_rem_one {p m M : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] gcd p M ≐ one := by
  refine .orE (lt_or_eq_of_le hM) ?_ ?_
  · have hcop_pow : (lt one M) :: Γ ⊢[PRAAx] gcd (pw p m) M ≐ one :=
      Gcd.coprime_of_rem_one hpM.wk
    have hmp : (lt one M) :: Γ ⊢[PRAAx] m ≐ succ (pred m) := pos_of_one_le hm.wk
    have hpw_eq : (lt one M) :: Γ ⊢[PRAAx] pw p m ≐ p * pw p (pred m) :=
      (congrPw (.eqRefl p) hmp).eqTrans
        ((pw_succ p (pred m)).eqTrans (mul_comm (pw p (pred m)) p))
    have hdvd : (lt one M) :: Γ ⊢[PRAAx] dvd p (pw p m) := by
      refine .orE (zero_or_succ p) ?_ ?_
      · have hpm0 : (p ≐ zero) :: (lt one M) :: Γ ⊢[PRAAx] pw p m ≐ zero :=
          hpw_eq.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))
        have h10 : (p ≐ zero) :: (lt one M) :: Γ ⊢[PRAAx] one ≐ zero :=
          hpM.wk.wk.eqSymm.eqTrans ((congrAp2 remF hpm0 (.eqRefl M)).eqTrans (rem_zero M))
        exact .botE _ (succ_ne_zero h10)
      · exact dvd_of_eq' Prf.hyp0 hpw_eq.wk
    exact Gcd.coprime_divisors hcop_pow hdvd (LeanProofs.IPRA.dvd_refl M)
  · have hM1 : (one ≐ M) :: Γ ⊢[PRAAx] M ≐ one := Prf.hyp0.eqSymm
    exact (Gcd.congrGcd (.eqRefl p) hM1).eqTrans (DiophantineNumberTheory.Coprime.coprime_one p)

private theorem rem_pw_mul {p m M q : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] rem (pw p (m * q)) M ≐ rem one M := by
  have hMp := pos_of_one_le hM
  ipra_induct q using [subst_rem, subst_pw_local]
  · exact congrAp2 remF ((congrPw (.eqRefl p) (mul_zero m)).eqTrans (pw_zero p)) (.eqRefl M)
  · ipra_step [ih] with [hpM, hMp] using [subst_rem, subst_pw_local]
    ipra_scope q sh Δ shifting [p, m, M]
    have h1 : Δ ⊢[PRAAx] pw p' (m' * succ q) ≐ pw p' (m' * q) * pw p' m' :=
      (congrPw (.eqRefl p') (mul_succ m' q)).eqTrans (pw_add p' (m' * q) m')
    have hpM_rem : Δ ⊢[PRAAx] rem (pw p' m') M' ≐ rem one M' :=
      (rem_idem hMp).eqSymm.eqTrans (congrAp2 remF hpM (.eqRefl M'))
    have h3 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ) hMp
      (x := pw p' (m' * q)) (y := one) (x' := pw p' m') (y' := one) ih hpM_rem
    have h4 := congrAp2 (Γ := Δ) remF (one_mul one) (.eqRefl M')
    exact (congrAp2 remF h1 (.eqRefl M')).eqTrans (h3.eqTrans h4)

private theorem rem_pw_mod {p m M k : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] rem (pw p k) M ≐ rem (pw p (rem k m)) M := by
  have hMp := pos_of_one_le hM
  have hmp := pos_of_one_le hm
  have hk_eq := (div_mod_at (x := k) hmp).andE₁
  have hpw := (congrPw (.eqRefl p) hk_eq).eqTrans (pw_add p (m * quo k m) (rem k m))
  have hmul := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Γ) hMp
    (x := pw p (m * quo k m)) (y := one) (x' := pw p (rem k m)) (y' := pw p (rem k m))
    (rem_pw_mul (q := quo k m) hM hpM) (.eqRefl (rem (pw p (rem k m)) M))
  exact (congrAp2 remF hpw (.eqRefl M)).eqTrans
    (hmul.eqTrans (congrAp2 remF (one_mul (pw p (rem k m))) (.eqRefl M)))

private theorem modSub_mul_scale_left {M u a b : PTm n} (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rem (modSub M (u * a) (u * b)) M ≐ rem (u * modSub M a b) M := by
  have hMp := pos_of_one_le hM
  have hms_eq : Γ ⊢[PRAAx]
      rem (u * b + u * modSub M a b) M ≐ rem (u * b + modSub M (u * a) (u * b)) M := by
    have h1 : Γ ⊢[PRAAx] rem (u * b + u * modSub M a b) M ≐ rem (u * (b + modSub M a b)) M :=
      congrAp2 remF (mul_add u b (modSub M a b)).eqSymm (.eqRefl M)
    have h2 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Γ) hMp
      (x := u) (y := u) (x' := b + modSub M a b) (y' := a)
      (.eqRefl (rem u M)) (rem_add_modSub hMp a b)
    exact h1.eqTrans (h2.eqTrans (rem_add_modSub hMp (u * a) (u * b)).eqSymm)
  exact (rem_cancel_left hMp hms_eq).eqSymm

private theorem modSub_congr_rem {M a a' b b' : PTm n} (hM : Γ ⊢[PRAAx] le one M)
    (ha : Γ ⊢[PRAAx] rem a M ≐ rem a' M) (hb : Γ ⊢[PRAAx] rem b M ≐ rem b' M) :
    Γ ⊢[PRAAx] modSub M a b ≐ modSub M a' b' := by
  have hMp := pos_of_one_le hM
  have hc1 : Γ ⊢[PRAAx] modSub M (rem a M) b ≐ modSub M (rem a' M) b := by
    ipra_congr (modSub (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl M, ha, .eqRefl b]
      using [subst_modSub]
  have hc2 : Γ ⊢[PRAAx] modSub M a' (rem b M) ≐ modSub M a' (rem b' M) := by
    ipra_congr (modSub (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl M, .eqRefl a', hb]
      using [subst_modSub]
  exact ((modSub_mod_left hMp a b).eqSymm.eqTrans (hc1.eqTrans (modSub_mod_left hMp a' b))).eqTrans
    ((modSub_mod_right hMp a' b).eqSymm.eqTrans (hc2.eqTrans (modSub_mod_right hMp a' b')))

private theorem modSub_zero_modSub {M c u : PTm n} (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] modSub M zero (modSub M c u) ≐ modSub M u c := by
  have hMp := pos_of_one_le hM
  have h1 := rem_add_modSub hMp zero (modSub M c u)
  have h2 := rem_add_modSub hMp c u
  have h5 := modSub_lt hMp zero (modSub M c u)
  have h6 := modSub_lt hMp u c
  have hsum1 : Γ ⊢[PRAAx] rem (c + (modSub M c u + modSub M zero (modSub M c u))) M ≐
      rem (c + zero) M :=
    DiophantineNumberTheory.ModularCertificate.rem_add_congr hMp (.eqRefl (rem c M)) h1
  have hsum2 : Γ ⊢[PRAAx] rem (c + (modSub M c u + modSub M u c)) M ≐ rem (c + zero) M := by
    have h_b : Γ ⊢[PRAAx] rem (c + modSub M u c) M ≐ rem u M := rem_add_modSub hMp u c
    have h_c : Γ ⊢[PRAAx] rem ((c + modSub M u c) + modSub M c u) M ≐ rem c M :=
      (DiophantineNumberTheory.ModularCertificate.rem_add_congr hMp h_b
        (.eqRefl (rem (modSub M c u) M))).eqTrans h2
    have hre : Γ ⊢[PRAAx] c + (modSub M c u + modSub M u c) ≐
        (c + modSub M u c) + modSub M c u := by ipra_ring
    exact (congrAp2 remF hre (.eqRefl M)).eqTrans
      (h_c.eqTrans (congrAp2 remF (add_zero c).eqSymm (.eqRefl M)))
  have heq_rem := rem_cancel_left hMp (rem_cancel_left hMp (hsum1.eqTrans hsum2.eqSymm))
  exact (Division.div_mod_of_lt hMp h5).andE₂.eqSymm.eqTrans
    (heq_rem.eqTrans (Division.div_mod_of_lt hMp h6).andE₂)

private theorem modSub_eq_zero_eqb {M a b : PTm n} (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] eqb (rem (modSub M a b) M) zero ≐ eqb (rem a M) (rem b M) := by
  have hMp := pos_of_one_le hM
  have hms := rem_add_modSub hMp a b
  have hrem_ms := (Division.div_mod_of_lt hMp (modSub_lt hMp a b)).andE₂
  refine .orE (eq_or_ne (rem a M) (rem b M)) ?_ ?_
  · have heq : (rem a M ≐ rem b M) :: Γ ⊢[PRAAx] rem a M ≐ rem b M := Prf.hyp0
    have h0 : (rem a M ≐ rem b M) :: Γ ⊢[PRAAx] rem (b + modSub M a b) M ≐ rem (b + zero) M :=
      hms.wk.eqTrans (heq.eqTrans (congrAp2 remF (add_zero b).eqSymm (.eqRefl M)))
    have hms0 : (rem a M ≐ rem b M) :: Γ ⊢[PRAAx] modSub M a b ≐ zero :=
      hrem_ms.wk.eqSymm.eqTrans ((rem_cancel_left hMp.wk h0).eqTrans (rem_zero M))
    have hL : (rem a M ≐ rem b M) :: Γ ⊢[PRAAx] eqb (rem (modSub M a b) M) zero ≐ one :=
      eqb_of_eq ((congrAp2 remF hms0 (.eqRefl M)).eqTrans (rem_zero M))
    exact hL.eqTrans (eqb_of_eq heq).eqSymm
  · have hne0 : (neg (rem a M ≐ rem b M)) :: Γ ⊢[PRAAx] neg (rem a M ≐ rem b M) := Prf.hyp0
    have hne : (neg (rem a M ≐ rem b M)) :: Γ ⊢[PRAAx] neg (rem (modSub M a b) M ≐ zero) := by
      refine .impI ?_
      have hms0 : (rem (modSub M a b) M ≐ zero) :: (neg (rem a M ≐ rem b M)) :: Γ ⊢[PRAAx]
          modSub M a b ≐ zero :=
        hrem_ms.wk.wk.eqSymm.eqTrans Prf.hyp0
      have hEq : (rem (modSub M a b) M ≐ zero) :: (neg (rem a M ≐ rem b M)) :: Γ ⊢[PRAAx]
          rem a M ≐ rem b M :=
        hms.wk.wk.eqSymm.eqTrans
          (congrAp2 remF ((congrAdd (.eqRefl b) hms0).eqTrans (add_zero b)) (.eqRefl M))
      exact hne0.wk.impE hEq
    exact (eqb_of_ne hne).eqTrans (eqb_of_ne hne0).eqSymm

private theorem rem_modSub_eq_eqb {M r₁ r₂ c : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] eqb (modSub M c r₁) (modSub M zero r₂) ≐ eqb (modSub M r₁ r₂) c := by
  have hMp := pos_of_one_le hM
  have hms1 := modSub_lt hMp c r₁
  have hms2 := modSub_lt hMp zero r₂
  have hms3 := modSub_lt hMp r₁ r₂
  have h_a := rem_add_modSub hMp c r₁
  have h_b := rem_add_modSub hMp zero r₂
  have h_c := rem_add_modSub hMp r₁ r₂
  refine .orE (eq_or_ne (modSub M c r₁) (modSub M zero r₂)) ?_ ?_
  · have heq : (modSub M c r₁ ≐ modSub M zero r₂) :: Γ ⊢[PRAAx]
        modSub M c r₁ ≐ modSub M zero r₂ := Prf.hyp0
    have hsum : (modSub M c r₁ ≐ modSub M zero r₂) :: Γ ⊢[PRAAx]
        rem (r₂ + (r₁ + modSub M c r₁)) M ≐ rem (r₂ + c) M :=
      DiophantineNumberTheory.ModularCertificate.rem_add_congr hMp.wk (.eqRefl (rem r₂ M)) h_a.wk
    have hsum2 : (modSub M c r₁ ≐ modSub M zero r₂) :: Γ ⊢[PRAAx]
        rem (r₂ + (r₁ + modSub M zero r₂)) M ≐ rem r₁ M := by
      have hre : (modSub M c r₁ ≐ modSub M zero r₂) :: Γ ⊢[PRAAx]
          r₂ + (r₁ + modSub M zero r₂) ≐ r₁ + (r₂ + modSub M zero r₂) := by ipra_ring
      exact (congrAp2 remF hre (.eqRefl M)).eqTrans
        ((DiophantineNumberTheory.ModularCertificate.rem_add_congr hMp.wk
          (.eqRefl (rem r₁ M)) h_b.wk).eqTrans (congrAp2 remF (add_zero r₁) (.eqRefl M)))
    have hr₁_eq : (modSub M c r₁ ≐ modSub M zero r₂) :: Γ ⊢[PRAAx]
        rem r₁ M ≐ rem (r₂ + c) M :=
      hsum2.eqSymm.eqTrans
        ((congrAp2 remF (congrAdd (.eqRefl r₂) (congrAdd (.eqRefl r₁) heq.eqSymm)) (.eqRefl M)).eqTrans hsum)
    have hrc : (modSub M c r₁ ≐ modSub M zero r₂) :: Γ ⊢[PRAAx]
        rem (r₂ + modSub M r₁ r₂) M ≐ rem (r₂ + c) M := h_c.wk.eqTrans hr₁_eq
    have hmeq : (modSub M c r₁ ≐ modSub M zero r₂) :: Γ ⊢[PRAAx] modSub M r₁ r₂ ≐ c :=
      (Division.div_mod_of_lt hMp.wk hms3.wk).andE₂.eqSymm.eqTrans
        ((rem_cancel_left hMp.wk hrc).eqTrans (Division.div_mod_of_lt hMp.wk hc.wk).andE₂)
    exact (eqb_of_eq heq).eqTrans (eqb_of_eq hmeq).eqSymm
  · have hne0 : (neg (modSub M c r₁ ≐ modSub M zero r₂)) :: Γ ⊢[PRAAx]
        neg (modSub M c r₁ ≐ modSub M zero r₂) := Prf.hyp0
    have hneR : (neg (modSub M c r₁ ≐ modSub M zero r₂)) :: Γ ⊢[PRAAx]
        neg (modSub M r₁ r₂ ≐ c) := by
      let Δ₂ := (modSub M r₁ r₂ ≐ c) :: (neg (modSub M c r₁ ≐ modSub M zero r₂)) :: Γ
      refine .impI ?_
      have hrc : Δ₂ ⊢[PRAAx] rem (r₂ + c) M ≐ rem r₁ M :=
        (congrAp2 remF (congrAdd (.eqRefl r₂) Prf.hyp0.eqSymm) (.eqRefl M)).eqTrans h_c.wk.wk
      have h1 : Δ₂ ⊢[PRAAx] rem (r₂ + (r₁ + modSub M c r₁)) M ≐ rem (r₂ + c) M :=
        DiophantineNumberTheory.ModularCertificate.rem_add_congr hMp.wk.wk
          (.eqRefl (rem r₂ M)) h_a.wk.wk
      have h2 : Δ₂ ⊢[PRAAx] rem (r₁ + (r₂ + modSub M c r₁)) M ≐ rem r₁ M := by
        have hre : Δ₂ ⊢[PRAAx] r₁ + (r₂ + modSub M c r₁) ≐ r₂ + (r₁ + modSub M c r₁) := by ipra_ring
        exact (congrAp2 remF hre (.eqRefl M)).eqTrans (h1.eqTrans hrc)
      have hz := rem_cancel_left hMp.wk.wk
        (h2.eqTrans (congrAp2 remF (add_zero r₁).eqSymm (.eqRefl M)))
      have heq := (Division.div_mod_of_lt hMp.wk.wk hms1.wk.wk).andE₂.eqSymm.eqTrans
        ((rem_cancel_left hMp.wk.wk (hz.eqTrans h_b.wk.wk.eqSymm)).eqTrans
          (Division.div_mod_of_lt hMp.wk.wk hms2.wk.wk).andE₂)
      exact hne0.wk.impE heq
    exact (eqb_of_ne hne0).eqTrans (eqb_of_ne hneR).eqSymm

private theorem normalize_add_nat (a b M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] add (normalize (ZT.ofNat a) M) (normalize (ZT.ofNat b) M) ≐
      normalize (ZT.ofNat (a + b)) M :=
  wellFormed_eq_of_represents (positive_product hM hM) hM
    (add_guard _ _) (normalize_well_formed _ _ hM)
    (represents_add _ _ _ _ _ _ (normalize_preserves_value _ _ hM) (normalize_preserves_value _ _ hM))
    (normalize_preserves_value _ _ hM)
    (by
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat, Q.mk_mul, Q.mk_add, map_mul, map_add]
      ring)

private theorem recode_add_eq (a b : PTm n) :
    Γ ⊢[PRAAx] recode (add a b) ≐ add (recode a) (recode b) :=
  (normalize_fixed_point (add a b) (add_guard a b)).eqTrans
    ((add_recode_right a b).eqSymm.eqTrans (add_recode_left a (recode b)).eqSymm)

private theorem cyclicConjugate_zero (M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] cyclicConjugate M (rationalZero M) ≐ rationalZero M := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM] using [subst_cyclicConjugate, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hsub_lt : Δ ⊢[PRAAx] lt (modSub (S M) zero c) (S M) := modSub_lt (pos_of_one_le hM) zero c
  exact (cyclic_conjugate_at (S M) (rationalZero (S M)) c hc).eqTrans
    ((recode_eq_of_rationalEq (rationalEq_of_eq (rational_zero_at (S M) _ hsub_lt))).eqTrans
      ((normalize_fixed_point (Γ := Δ) (natCode zero)
        (normalize_well_formed (ZT.ofNat zero) one (le_refl one))).eqTrans
        (rational_zero_at (S M) c hc).eqSymm))

private theorem cyclicConjugate_add (M X Y : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] cyclicConjugate M (rationalAdd M X Y) ≐
      rationalAdd M (cyclicConjugate M X) (cyclicConjugate M Y) := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM] using [subst_cyclicConjugate, subst_rationalAdd]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hsub_lt : Δ ⊢[PRAAx] lt (modSub (S M) zero c) (S M) := modSub_lt (pos_of_one_le hM) zero c
  have h1 := cyclic_conjugate_at (S M) (rationalAdd (S M) (S X) (S Y)) c hc
  have h2 := recode_eq_of_rationalEq
    (rationalEq_of_eq (Γ := Δ) (rational_add_at (S M) (S X) (S Y) (modSub (S M) zero c) hsub_lt))
  have h3 := recode_add_eq (Γ := Δ) (entry (S X) (modSub (S M) zero c)) (entry (S Y) (modSub (S M) zero c))
  have hR := (rational_add_at (S M) (cyclicConjugate (S M) (S X)) (cyclicConjugate (S M) (S Y)) c hc).eqTrans
    (add_congr (cyclic_conjugate_at (S M) (S X) c hc) (cyclic_conjugate_at (S M) (S Y) c hc))
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans hR.eqSymm))

private theorem cyclic_basis_mul_conj_basis {M r₁ r₂ : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hr₁ : Γ ⊢[PRAAx] lt r₁ M) (hr₂ : Γ ⊢[PRAAx] lt r₂ M) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor M) M
        (rationalBasis M r₁) (cyclicConjugate M (rationalBasis M r₂)) ≐
      rationalBasis M (modSub M r₁ r₂) := by
  have hMp := pos_of_one_le hM
  have hconj : Γ ⊢[PRAAx] cyclicConjugate M (rationalBasis M r₂) ≐
      rationalBasis M (modSub M zero r₂) := by
    refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_enter [hc] with [hM, hMp, hr₂] using [subst_cyclicConjugate, subst_rationalBasis, subst_modSub]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let c : PTm (n + 1) := var 0
    let Δ := lt c (S M) :: List.map Fm.shift Γ
    have hsub_lt := modSub_lt hMp zero c
    have h1 := cyclic_conjugate_at (S M) (rationalBasis (S M) (S r₂)) c hc
    have h2 := (recode_eq_of_rationalEq
      (rationalEq_of_eq (rational_basis_at (S M) (S r₂) (modSub (S M) zero c) hsub_lt))).eqTrans
      (normalize_fixed_point (Γ := Δ) _ (normalize_well_formed _ _ (le_refl one)))
    have heqb : Δ ⊢[PRAAx] eqb (modSub (S M) zero c) (S r₂) ≐ eqb c (modSub (S M) zero (S r₂)) := by
      refine .orE (eq_or_ne (modSub (S M) zero c) (S r₂)) ?_ ?_
      · have hms_r : (modSub (S M) zero c ≐ S r₂) :: Δ ⊢[PRAAx]
            rem (c + S r₂) (S M) ≐ rem zero (S M) :=
          (congrAp2 remF (congrAdd (.eqRefl c) Prf.hyp0.eqSymm) (.eqRefl _)).eqTrans
            (rem_add_modSub hMp.wk zero c)
        have hce : (modSub (S M) zero c ≐ S r₂) :: Δ ⊢[PRAAx]
            c ≐ modSub (S M) zero (S r₂) :=
          (Division.div_mod_of_lt hMp.wk hc.wk).andE₂.eqSymm.eqTrans
            ((rem_cancel_left hMp.wk
              ((congrAp2 remF (add_comm (S r₂) c) (.eqRefl _)).eqTrans
                (hms_r.eqTrans (rem_add_modSub hMp.wk zero (S r₂)).eqSymm))).eqTrans
              (Division.div_mod_of_lt hMp.wk (modSub_lt hMp.wk zero (S r₂))).andE₂)
        exact (eqb_of_eq Prf.hyp0).eqTrans (eqb_of_eq hce).eqSymm
      · have hne0 : (neg (modSub (S M) zero c ≐ S r₂)) :: Δ ⊢[PRAAx]
            neg (modSub (S M) zero c ≐ S r₂) := Prf.hyp0
        have hneR : (neg (modSub (S M) zero c ≐ S r₂)) :: Δ ⊢[PRAAx]
            neg (c ≐ modSub (S M) zero (S r₂)) := by
          let Δ₂ := (c ≐ modSub (S M) zero (S r₂)) :: (neg (modSub (S M) zero c ≐ S r₂)) :: Δ
          refine .impI ?_
          have hms_r : Δ₂ ⊢[PRAAx] rem (c + S r₂) (S M) ≐ rem zero (S M) :=
            (congrAp2 remF ((congrAdd Prf.hyp0 (.eqRefl (S r₂))).eqTrans (add_comm _ (S r₂))) (.eqRefl _)).eqTrans
              (rem_add_modSub hMp.wk.wk zero (S r₂))
          have hreq : Δ₂ ⊢[PRAAx] modSub (S M) zero c ≐ S r₂ :=
            (Division.div_mod_of_lt hMp.wk.wk hsub_lt.wk.wk).andE₂.eqSymm.eqTrans
              ((rem_cancel_left hMp.wk.wk
                ((rem_add_modSub hMp.wk.wk zero c).eqTrans hms_r.eqSymm)).eqTrans
                (Division.div_mod_of_lt hMp.wk.wk hr₂.wk.wk).andE₂)
          exact hne0.wk.impE hreq
        exact (eqb_of_ne hne0).eqTrans (eqb_of_ne hneR).eqSymm
    exact h1.eqTrans (h2.eqTrans ((natCode_congr heqb).eqTrans (rational_basis_at (S M) _ c hc).eqSymm))
  have hprod : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor M) M (rationalBasis M r₁) (cyclicConjugate M (rationalBasis M r₂)) ≐
      rationalProduct (cyclicTensor M) M (rationalBasis M r₁) (rationalBasis M (modSub M zero r₂)) := by
    ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl M, .eqRefl (rationalBasis M r₁), hconj]
      using [subst_rationalProduct, subst_cyclicTensor]
  refine hprod.eqTrans ?_
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hMp, hr₁, hr₂] using [subst_rationalProduct, subst_cyclicTensor,
    subst_rationalBasis, subst_modSub]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  let j := modSub (S M) c (S r₁)
  have hj_lt : Δ ⊢[PRAAx] lt j (S M) := modSub_lt hMp c (S r₁)
  have hrot_idx : Δ ⊢[PRAAx] rem (S r₁ + j) (S M) ≐ c :=
    (rem_add_modSub hMp c (S r₁)).eqTrans (Division.div_mod_of_lt hMp hc).andE₂
  have h1 := (entry_congr (.eqRefl _) hrot_idx.eqSymm).eqTrans
    (cyclic_basis_rotation (S M) (S r₁) (rationalBasis (S M) (modSub (S M) zero (S r₂))) j hr₁ hj_lt)
  have h2 := (recode_eq_of_rationalEq
    (rationalEq_of_eq (rational_basis_at (S M) (modSub (S M) zero (S r₂)) j hj_lt))).eqTrans
    (normalize_fixed_point (Γ := Δ) _ (normalize_well_formed _ _ (le_refl one)))
  have heqb0 := rem_modSub_eq_eqb (r₁ := S r₁) (r₂ := S r₂) hM hc
  have heqb : Δ ⊢[PRAAx] eqb (modSub (S M) (S r₁) (S r₂)) c ≐ eqb c (modSub (S M) (S r₁) (S r₂)) :=
    .orE (eq_or_ne (modSub (S M) (S r₁) (S r₂)) c)
      ((eqb_of_eq Prf.hyp0).eqTrans (eqb_of_eq Prf.hyp0.eqSymm).eqSymm)
      ((eqb_of_ne Prf.hyp0).eqTrans
        (eqb_of_ne (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))).eqSymm)
  exact h1.eqTrans (h2.eqTrans ((natCode_congr (heqb0.eqTrans heqb)).eqTrans
    (rational_basis_at (S M) (modSub (S M) (S r₁) (S r₂)) c hc).eqSymm))

private theorem rationalScale_zero_vec (M : PTm n) (X : PTm n) :
    Γ ⊢[PRAAx] rationalScale M (natCode zero) X ≐ rationalZero M := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_rationalScale, subst_natCode, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hL := rational_scale_at (S M) (natCode zero) (S X) c hc
  have hmul0 : Δ ⊢[PRAAx] multiply (natCode zero) (entry (S X) c) ≐ natCode zero :=
    wellFormed_eq_of_represents (positive_product (le_refl one) (RationalArgmin.denominator_positive _))
      (le_refl one) (multiply_guard _ _)
      (normalize_well_formed (ZT.ofNat zero) one (le_refl one))
      (represents_multiply _ _ _ _ _ _ (natCode_represents zero)
        (RationalRepresentations.represents_self _))
      (natCode_represents zero)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]
        ring)
  exact hL.eqTrans (hmul0.eqTrans (rational_zero_at (S M) c hc).eqSymm)

private theorem rationalAdd_scale_one (M k : PTm n) (E : PTm n) :
    Γ ⊢[PRAAx] rationalAdd M (rationalScale M (natCode k) E) E ≐
      rationalScale M (natCode (succ k)) E := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_add, subst_rationalAdd, subst_rationalScale, subst_natCode]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hL := (rational_add_at (S M) (rationalScale (S M) (natCode (S k)) (S E)) (S E) c hc).eqTrans
    (add_congr (rational_scale_at (S M) (natCode (S k)) (S E) c hc) (.eqRefl _))
  have hR := rational_scale_at (S M) (natCode (succ (S k))) (S E) c hc
  have hrepE := RationalRepresentations.represents_self (Γ := Δ) (entry (S E) c)
  have hD := RationalArgmin.denominator_positive (Γ := Δ) (entry (S E) c)
  have heq : Δ ⊢[PRAAx]
      add (multiply (natCode (S k)) (entry (S E) c)) (entry (S E) c) ≐
      multiply (natCode (succ (S k))) (entry (S E) c) :=
    wellFormed_eq_of_represents (positive_product (positive_product (le_refl one) hD) hD)
      (positive_product (le_refl one) hD)
      (add_guard _ _) (multiply_guard _ _)
      (represents_add _ _ _ _ _ _
        (represents_multiply _ _ _ _ _ _ (natCode_represents (S k)) hrepE) hrepE)
      (represents_multiply _ _ _ _ _ _ (natCode_represents (succ (S k))) hrepE)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat, Q.mk_mul, Q.mk_succ, Q.mk_zero,
          map_mul, map_add, map_one, map_zero]
        ring)
  exact hL.eqTrans (heq.eqTrans hR.eqSymm)

private theorem rationalAdd_zero_right_scale (M α X : PTm n) :
    Γ ⊢[PRAAx] rationalAdd M (rationalScale M α X) (rationalZero M) ≐ rationalScale M α X := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_rationalAdd, subst_rationalScale, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hwf_c : Δ ⊢[PRAAx] RationalNormalForm.wellFormed (entry (rationalScale (S M) (S α) (S X)) c) := by
    have he := rational_scale_at (S M) (S α) (S X) c hc
    ipra_rw [he] using [RationalNormalForm.subst_wellFormed]
    exact multiply_guard _ _
  have hL := (rational_add_at (S M) (rationalScale (S M) (S α) (S X)) (rationalZero (S M)) c hc).eqTrans
    (add_congr (.eqRefl _) (rational_zero_at (S M) c hc))
  exact hL.eqTrans ((RationalDivision.add_zero_right _).eqTrans (normalize_fixed_point _ hwf_c))

/-! ## Definitions: Frobenius-orbit vectors, pairing counts, shift sums, and match count -/

private def frobHitBody : PTm 2 :=
  let M := fstT (fstT (var 1))
  let p := sndT (fstT (var 1))
  let b := fstT (fstT (sndT (var 1)))
  let e := sndT (fstT (sndT (var 1)))
  let c := sndT (sndT (var 1))
  eqb (rem (b * e * pw p (var 0)) M) c

/-- Number of `i < m` such that `b · e · p^i ≡ c (mod M)`. -/
def frobHitCount (M p m b e c : PTm n) : PTm n :=
  ap2 (sumF frobHitBody) m (pairT (pairT M p) (pairT (pairT b e) c))

ipra_subst frobHitCount [subst_sumF_app, subst_pairT]

private theorem frobHitBody_at (M p b e c i : PTm n) :
    Γ ⊢[PRAAx] inst2 frobHitBody i (pairT (pairT M p) (pairT (pairT b e) c)) ≐
      eqb (rem (b * e * pw p i) M) c := by
  ipra_eval [frobHitBody, subst_rem, subst_pw_local, subst_eqb]

private def frobOrbitBody : PTm 2 :=
  let M := fstT (fstT (var 1))
  let p := sndT (fstT (var 1))
  let m := fstT (sndT (var 1))
  let b := fstT (sndT (sndT (var 1)))
  let e := sndT (sndT (sndT (var 1)))
  natCode (frobHitCount M p m b e (var 0))

/-- Packed cyclic vector `F_b(e) = ∑_{i < m} [b · e · p^i mod M]` of width `M`. -/
def frobOrbitVec (M p m b e : PTm n) : PTm n :=
  sequence frobOrbitBody M (pairT (pairT M p) (pairT m (pairT b e)))

ipra_subst frobOrbitVec [subst_sequence, subst_pairT]

theorem frobOrbitVec_at (M p m b e c : PTm n) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (frobOrbitVec M p m b e) c ≐ natCode (frobHitCount M p m b e c) := by
  refine (sequence_decode frobOrbitBody hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, pairT (pairT M p) (pairT m (pairT b e))] frobOrbitBody ≐ _
  simp only [frobOrbitBody, subst_natCode, subst_frobHitCount, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_eval [subst_natCode, subst_frobHitCount]

private def frobPairJBody : PTm 2 :=
  let i := fstT (var 1)
  let r := sndT (var 1)
  let M := fstT (fstT r)
  let p := sndT (fstT r)
  let b := fstT (fstT (sndT r))
  let b' := sndT (fstT (sndT r))
  let e := fstT (sndT (sndT r))
  let c := sndT (sndT (sndT r))
  eqb (modSub M (rem (b * e * pw p i) M) (rem (b' * e * pw p (var 0)) M)) c

private def frobPairIBody : PTm 2 :=
  ap2 (sumF frobPairJBody) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

/-- Double sum `∑_{i < k₁} ∑_{j < k₂} [(b·e·p^i - b'·e·p^j) mod M = c]`. -/
def frobPairInnerGen (M p k₁ k₂ b b' e c : PTm n) : PTm n :=
  ap2 (sumF frobPairIBody) k₁ (pairT k₂ (pairT (pairT M p) (pairT (pairT b b') (pairT e c))))

ipra_subst frobPairInnerGen [subst_sumF_app, subst_pairT]

/-- Double sum `∑_{i < m} ∑_{j < m} [(b·e·p^i - b'·e·p^j) mod M = c]`. -/
def frobPairInner (M p m b b' e c : PTm n) : PTm n :=
  frobPairInnerGen M p m m b b' e c

ipra_subst frobPairInner [subst_frobPairInnerGen]

private theorem frobPairJBody_at (M p b b' e c i j : PTm n) :
    Γ ⊢[PRAAx] inst2 frobPairJBody j (pairT i (pairT (pairT M p) (pairT (pairT b b') (pairT e c)))) ≐
      eqb (modSub M (rem (b * e * pw p i) M) (rem (b' * e * pw p j) M)) c := by
  ipra_eval [frobPairJBody, subst_modSub, subst_rem, subst_pw_local, subst_eqb]

private def frobPairEBody : PTm 2 :=
  let m := fstT (var 1)
  let r := sndT (var 1)
  let M := fstT (fstT r)
  let p := sndT (fstT r)
  let b := fstT (fstT (sndT r))
  let b' := sndT (fstT (sndT r))
  let c := sndT (sndT r)
  frobPairInner M p m b b' (var 0) c

/-- Triple sum `∑_{e < M} ∑_{i < m} ∑_{j < m} [(b·e·p^i - b'·e·p^j) mod M = c]`. -/
def frobPairingCount (M p m b b' c : PTm n) : PTm n :=
  ap2 (sumF frobPairEBody) M (pairT m (pairT (pairT M p) (pairT (pairT b b') c)))

ipra_subst frobPairingCount [subst_sumF_app, subst_pairT]

private theorem frobPairEBody_at (M p m b b' c e : PTm n) :
    Γ ⊢[PRAAx] inst2 frobPairEBody e (pairT m (pairT (pairT M p) (pairT (pairT b b') c))) ≐
      frobPairInner M p m b b' e c := by
  ipra_eval [frobPairEBody, subst_frobPairInner]

private def frobPairingAvgBody : PTm 2 :=
  let M := fstT (fstT (var 1))
  let p := sndT (fstT (var 1))
  let m := fstT (sndT (var 1))
  let b := fstT (sndT (sndT (var 1)))
  let b' := sndT (sndT (sndT (var 1)))
  normalize (ZT.ofNat (frobPairingCount M p m b b' (var 0))) (m * M)

/-- Averaged Frobenius-orbit pairing vector `(1 / (m · M)) ∑_{e < M} F_b(e) * conj(F_{b'}(e))`. -/
def frobPairingAvg (M p m b b' : PTm n) : PTm n :=
  sequence frobPairingAvgBody M (pairT (pairT M p) (pairT m (pairT b b')))

ipra_subst frobPairingAvg [subst_sequence, subst_pairT]

theorem frobPairingAvg_at (M p m b b' c : PTm n) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (frobPairingAvg M p m b b') c ≐
      normalize (ZT.ofNat (frobPairingCount M p m b b' c)) (m * M) := by
  refine (sequence_decode frobPairingAvgBody hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, pairT (pairT M p) (pairT m (pairT b b'))] frobPairingAvgBody ≐ _
  simp only [frobPairingAvgBody, subst_normalize, ZT.subst_ofNat, subst_frobPairingCount,
    PTm.subst_mul, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_eval [subst_normalize, ZT.subst_ofNat, subst_frobPairingCount]

private def frobShiftSumBody : PTm 2 :=
  let M := fstT (fstT (var 1))
  let p := sndT (fstT (var 1))
  let b := fstT (fstT (sndT (var 1)))
  let b' := sndT (fstT (sndT (var 1)))
  let c := sndT (sndT (var 1))
  cyclicHitCount M (modSub M b (b' * pw p (var 0))) c

/-- Shifted cyclic hit-count sum `∑_{h < m} cyclicHitCount M (modSub M b (b' · p^h)) c`. -/
def frobShiftSum (M p m b b' c : PTm n) : PTm n :=
  ap2 (sumF frobShiftSumBody) m (pairT (pairT M p) (pairT (pairT b b') c))

ipra_subst frobShiftSum [subst_sumF_app, subst_pairT]

private theorem frobShiftSumBody_at (M p b b' c h : PTm n) :
    Γ ⊢[PRAAx] inst2 frobShiftSumBody h (pairT (pairT M p) (pairT (pairT b b') c)) ≐
      cyclicHitCount M (modSub M b (b' * pw p h)) c := by
  ipra_eval [frobShiftSumBody, subst_cyclicHitCount, subst_modSub, subst_pw_local]

private def frobShiftVecBody : PTm 2 :=
  let M := fstT (fstT (var 1))
  let p := sndT (fstT (var 1))
  let m := fstT (sndT (var 1))
  let b := fstT (sndT (sndT (var 1)))
  let b' := sndT (sndT (sndT (var 1)))
  normalize (ZT.ofNat (frobShiftSum M p m b b' (var 0))) M

/-- Packed vector with coordinate `c < M` equal to `frobShiftSum M p m b b' c / M`. -/
def frobShiftVec (M p m b b' : PTm n) : PTm n :=
  sequence frobShiftVecBody M (pairT (pairT M p) (pairT m (pairT b b')))

ipra_subst frobShiftVec [subst_sequence, subst_pairT]

theorem frobShiftVec_at (M p m b b' c : PTm n) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (frobShiftVec M p m b b') c ≐
      normalize (ZT.ofNat (frobShiftSum M p m b b' c)) M := by
  refine (sequence_decode frobShiftVecBody hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, pairT (pairT M p) (pairT m (pairT b b'))] frobShiftVecBody ≐ _
  simp only [frobShiftVecBody, subst_normalize, ZT.subst_ofNat, subst_frobShiftSum,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_eval [subst_normalize, ZT.subst_ofNat, subst_frobShiftSum]

private def frobMatchBody : PTm 2 :=
  let M := fstT (fstT (var 1))
  let p := sndT (fstT (var 1))
  let b := fstT (sndT (var 1))
  let b' := sndT (sndT (var 1))
  eqb (rem b M) (rem (b' * pw p (var 0)) M)

/-- Number of Frobenius shifts `h < m` with `b ≡ b' · p^h (mod M)`. -/
def frobMatchCount (M p m b b' : PTm n) : PTm n :=
  ap2 (sumF frobMatchBody) m (pairT (pairT M p) (pairT b b'))

ipra_subst frobMatchCount [subst_sumF_app, subst_pairT]

private theorem frobMatchBody_at (M p b b' h : PTm n) :
    Γ ⊢[PRAAx] inst2 frobMatchBody h (pairT (pairT M p) (pairT b b')) ≐
      eqb (rem b M) (rem (b' * pw p h) M) := by
  ipra_eval [frobMatchBody, subst_rem, subst_pw_local, subst_eqb]

/-! ## Recursion identities for `frobOrbitVec` and `frobShiftVec` -/

theorem frobOrbitVec_zero (M p b e : PTm n) :
    Γ ⊢[PRAAx] frobOrbitVec M p zero b e ≐ rationalZero M := by
  refine packed_vectors_eq_of_entries M _ _ ⟨frobOrbitBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_frobOrbitVec, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have h1 := frobOrbitVec_at (S M) (S p) zero (S b) (S e) c hc
  have h0 : Δ ⊢[PRAAx] frobHitCount (S M) (S p) zero (S b) (S e) c ≐ zero := sum_zero _ _
  exact h1.eqTrans ((natCode_congr h0).eqTrans (rational_zero_at (S M) c hc).eqSymm)

theorem frobOrbitVec_succ (M p k b e : PTm n) :
    Γ ⊢[PRAAx] frobOrbitVec M p (succ k) b e ≐
      rationalAdd M (frobOrbitVec M p k b e) (rationalBasis M (rem (b * e * pw p k) M)) := by
  refine packed_vectors_eq_of_entries M _ _ ⟨frobOrbitBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_frobOrbitVec, subst_rationalAdd, subst_rationalBasis,
    subst_rem, subst_pw_local]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hL := frobOrbitVec_at (S M) (S p) (succ (S k)) (S b) (S e) c hc
  have hstep : Δ ⊢[PRAAx] frobHitCount (S M) (S p) (succ (S k)) (S b) (S e) c ≐
      frobHitCount (S M) (S p) (S k) (S b) (S e) c +
        eqb (rem (S b * S e * pw (S p) (S k)) (S M)) c :=
    (sum_succ' frobHitBody (S k) _).eqTrans
      (congrAdd (.eqRefl _) (frobHitBody_at (S M) (S p) (S b) (S e) c (S k)))
  have hswap : Δ ⊢[PRAAx] eqb (rem (S b * S e * pw (S p) (S k)) (S M)) c ≐
      eqb c (rem (S b * S e * pw (S p) (S k)) (S M)) :=
    .orE (eq_or_ne (rem (S b * S e * pw (S p) (S k)) (S M)) c)
      ((eqb_of_eq Prf.hyp0).eqTrans (eqb_of_eq Prf.hyp0.eqSymm).eqSymm)
      ((eqb_of_ne Prf.hyp0).eqTrans
        (eqb_of_ne (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))).eqSymm)
  have hR := (rational_add_at (S M)
      (frobOrbitVec (S M) (S p) (S k) (S b) (S e))
      (rationalBasis (S M) (rem (S b * S e * pw (S p) (S k)) (S M))) c hc).eqTrans
    (add_congr (frobOrbitVec_at (S M) (S p) (S k) (S b) (S e) c hc)
      (rational_basis_at (S M) (rem (S b * S e * pw (S p) (S k)) (S M)) c hc))
  exact hL.eqTrans ((natCode_congr (hstep.eqTrans (congrAdd (.eqRefl _) hswap))).eqTrans
    ((RationalSignedInteger.natCode_add _ _).eqSymm.eqTrans hR.eqSymm))

theorem frobShiftVec_zero (M p b b' : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] frobShiftVec M p zero b b' ≐ rationalZero M := by
  refine packed_vectors_eq_of_entries M _ _ ⟨frobShiftVecBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM] using [subst_frobShiftVec, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have h1 := frobShiftVec_at (S M) (S p) zero (S b) (S b') c hc
  have h0 : Δ ⊢[PRAAx] frobShiftSum (S M) (S p) zero (S b) (S b') c ≐ zero := sum_zero _ _
  have hnorm0 : Δ ⊢[PRAAx] normalize (ZT.ofNat (frobShiftSum (S M) (S p) zero (S b) (S b') c)) (S M) ≐
      natCode zero :=
    wellFormed_eq_of_represents hM (le_refl one)
      (normalize_well_formed _ _ hM) (normalize_well_formed _ _ (le_refl one))
      (normalize_preserves_value _ _ hM) (natCode_represents zero)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat]
        rw [natEq h0]
        simp only [Q.mk_zero, map_zero]
        ring)
  exact h1.eqTrans (hnorm0.eqTrans (rational_zero_at (S M) c hc).eqSymm)

theorem frobShiftVec_succ (M p k b b' : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] frobShiftVec M p (succ k) b b' ≐
      rationalAdd M (frobShiftVec M p k b b') (cyclicAvg M (modSub M b (b' * pw p k))) := by
  refine packed_vectors_eq_of_entries M _ _ ⟨frobShiftVecBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM] using [subst_frobShiftVec, subst_rationalAdd, subst_cyclicAvg,
    subst_modSub, subst_pw_local]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hL := frobShiftVec_at (S M) (S p) (succ (S k)) (S b) (S b') c hc
  have hstep : Δ ⊢[PRAAx] frobShiftSum (S M) (S p) (succ (S k)) (S b) (S b') c ≐
      frobShiftSum (S M) (S p) (S k) (S b) (S b') c +
        cyclicHitCount (S M) (modSub (S M) (S b) (S b' * pw (S p) (S k))) c :=
    (sum_succ' frobShiftSumBody (S k) _).eqTrans
      (congrAdd (.eqRefl _) (frobShiftSumBody_at (S M) (S p) (S b) (S b') c (S k)))
  have hnorm_step : Δ ⊢[PRAAx]
      normalize (ZT.ofNat (frobShiftSum (S M) (S p) (succ (S k)) (S b) (S b') c)) (S M) ≐
      normalize (ZT.ofNat (frobShiftSum (S M) (S p) (S k) (S b) (S b') c +
        cyclicHitCount (S M) (modSub (S M) (S b) (S b' * pw (S p) (S k))) c)) (S M) :=
    normalize_congr_cross hM hM (by
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat]
      rw [natEq hstep])
  have hR := (rational_add_at (S M)
      (frobShiftVec (S M) (S p) (S k) (S b) (S b'))
      (cyclicAvg (S M) (modSub (S M) (S b) (S b' * pw (S p) (S k)))) c hc).eqTrans
    (add_congr (frobShiftVec_at (S M) (S p) (S k) (S b) (S b') c hc)
      (cyclicAvg_at (S M) (modSub (S M) (S b) (S b' * pw (S p) (S k))) c hc))
  exact hL.eqTrans (hnorm_step.eqTrans ((normalize_add_nat _ _ (S M) hM).eqSymm.eqTrans hR.eqSymm))

/-! ## Coordinate readback of `F_b(e) * conj(F_{b'}(e))` -/

private theorem frob_basis_mul_conj_at {M p b b' e c i k : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor M) M
        (rationalBasis M (rem (b * e * pw p i) M))
        (cyclicConjugate M (frobOrbitVec M p k b' e))) c ≐
      natCode (ap2 (sumF frobPairJBody) k
        (pairT i (pairT (pairT M p) (pairT (pairT b b') (pairT e c))))) := by
  have hMp := pos_of_one_le hM
  ipra_induct k using [subst_entry, subst_rationalProduct, subst_cyclicTensor,
    subst_rationalBasis, subst_cyclicConjugate, subst_frobOrbitVec, subst_natCode,
    subst_sumF_app, subst_pairT, subst_rem, subst_pw_local]
  · have hcz : Γ ⊢[PRAAx] rationalProduct (cyclicTensor M) M
        (rationalBasis M (rem (b * e * pw p i) M))
        (cyclicConjugate M (frobOrbitVec M p zero b' e)) ≐ rationalZero M := by
      have h1 : Γ ⊢[PRAAx] cyclicConjugate M (frobOrbitVec M p zero b' e) ≐ rationalZero M := by
        have hc0 : Γ ⊢[PRAAx] cyclicConjugate M (frobOrbitVec M p zero b' e) ≐
            cyclicConjugate M (rationalZero M) := by
          ipra_congr (cyclicConjugate (var 0) (var 1) : PTm 2)
            with [.eqRefl M, frobOrbitVec_zero M p b' e] using [subst_cyclicConjugate]
        exact hc0.eqTrans (cyclicConjugate_zero M hM)
      have h2 : Γ ⊢[PRAAx] rationalProduct (cyclicTensor M) M
          (rationalBasis M (rem (b * e * pw p i) M))
          (cyclicConjugate M (frobOrbitVec M p zero b' e)) ≐
          rationalProduct (cyclicTensor M) M
            (rationalBasis M (rem (b * e * pw p i) M)) (rationalZero M) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M, .eqRefl _, h1] using [subst_rationalProduct, subst_cyclicTensor]
      exact h2.eqTrans (rational_product_zero_right (cyclicTensor M) M _)
    exact (entry_congr hcz (.eqRefl c)).eqTrans
      ((rational_zero_at M c hc).eqTrans (natCode_congr (sum_zero _ _).eqSymm))
  · ipra_step [ih] with [hM, hMp, hc] using [subst_entry, subst_rationalProduct,
      subst_cyclicTensor, subst_rationalBasis, subst_cyclicConjugate, subst_frobOrbitVec,
      subst_natCode, subst_sumF_app, subst_pairT, subst_rem, subst_pw_local]
    ipra_scope k sh Δ shifting [M]
    let p' := sh p; let b1 := sh b; let b2 := sh b'
    let e' := sh e; let c' := sh c; let i' := sh i
    have hr1_lt : Δ ⊢[PRAAx] lt (rem (b1 * e' * pw p' i') M') M' := (div_mod_at hMp).andE₂
    have hr2_lt : Δ ⊢[PRAAx] lt (rem (b2 * e' * pw p' k) M') M' := (div_mod_at hMp).andE₂
    have hsucc_f : Δ ⊢[PRAAx]
        cyclicConjugate M' (frobOrbitVec M' p' (succ k) b2 e') ≐
        rationalAdd M'
          (cyclicConjugate M' (frobOrbitVec M' p' k b2 e'))
          (cyclicConjugate M' (rationalBasis M' (rem (b2 * e' * pw p' k) M'))) := by
      have hc1 : Δ ⊢[PRAAx]
          cyclicConjugate M' (frobOrbitVec M' p' (succ k) b2 e') ≐
          cyclicConjugate M' (rationalAdd M' (frobOrbitVec M' p' k b2 e')
            (rationalBasis M' (rem (b2 * e' * pw p' k) M'))) := by
        ipra_congr (cyclicConjugate (var 0) (var 1) : PTm 2)
          with [.eqRefl M', frobOrbitVec_succ M' p' k b2 e'] using [subst_cyclicConjugate]
      exact hc1.eqTrans (cyclicConjugate_add M' _ _ hM)
    have hprod_add : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor M') M'
          (rationalBasis M' (rem (b1 * e' * pw p' i') M'))
          (cyclicConjugate M' (frobOrbitVec M' p' (succ k) b2 e')) ≐
        rationalAdd M'
          (rationalProduct (cyclicTensor M') M'
            (rationalBasis M' (rem (b1 * e' * pw p' i') M'))
            (cyclicConjugate M' (frobOrbitVec M' p' k b2 e')))
          (rationalProduct (cyclicTensor M') M'
            (rationalBasis M' (rem (b1 * e' * pw p' i') M'))
            (cyclicConjugate M' (rationalBasis M' (rem (b2 * e' * pw p' k) M')))) := by
      have hp1 : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor M') M'
            (rationalBasis M' (rem (b1 * e' * pw p' i') M'))
            (cyclicConjugate M' (frobOrbitVec M' p' (succ k) b2 e')) ≐
          rationalProduct (cyclicTensor M') M'
            (rationalBasis M' (rem (b1 * e' * pw p' i') M'))
            (rationalAdd M'
              (cyclicConjugate M' (frobOrbitVec M' p' k b2 e'))
              (cyclicConjugate M' (rationalBasis M' (rem (b2 * e' * pw p' k) M')))) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M', .eqRefl _, hsucc_f] using [subst_rationalProduct, subst_cyclicTensor]
      exact hp1.eqTrans (rational_product_add_right (cyclicTensor M') M' _ _ _)
    have hterm := cyclic_basis_mul_conj_basis hM hr1_lt hr2_lt
    have hcoord : Δ ⊢[PRAAx]
        entry (rationalProduct (cyclicTensor M') M'
          (rationalBasis M' (rem (b1 * e' * pw p' i') M'))
          (cyclicConjugate M' (frobOrbitVec M' p' (succ k) b2 e'))) c' ≐
        add
          (natCode (ap2 (sumF frobPairJBody) k
            (pairT i' (pairT (pairT M' p') (pairT (pairT b1 b2) (pairT e' c'))))))
          (natCode (eqb (modSub M' (rem (b1 * e' * pw p' i') M') (rem (b2 * e' * pw p' k) M')) c')) := by
      refine (entry_congr hprod_add (.eqRefl c')).eqTrans
        ((rational_add_at M' _ _ c' hc).eqTrans (add_congr ih ?_))
      refine (entry_congr hterm (.eqRefl c')).eqTrans
        ((rational_basis_at M' _ c' hc).eqTrans (natCode_congr ?_))
      exact .orE (eq_or_ne (modSub M' (rem (b1 * e' * pw p' i') M') (rem (b2 * e' * pw p' k) M')) c')
        ((eqb_of_eq Prf.hyp0.eqSymm).eqTrans (eqb_of_eq Prf.hyp0).eqSymm)
        ((eqb_of_ne (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))).eqTrans (eqb_of_ne Prf.hyp0).eqSymm)
    have hsum_succ : Δ ⊢[PRAAx]
        ap2 (sumF frobPairJBody) (succ k)
          (pairT i' (pairT (pairT M' p') (pairT (pairT b1 b2) (pairT e' c')))) ≐
        ap2 (sumF frobPairJBody) k
          (pairT i' (pairT (pairT M' p') (pairT (pairT b1 b2) (pairT e' c')))) +
          eqb (modSub M' (rem (b1 * e' * pw p' i') M') (rem (b2 * e' * pw p' k) M')) c' :=
      (sum_succ' frobPairJBody k
        (pairT i' (pairT (pairT M' p') (pairT (pairT b1 b2) (pairT e' c'))))).eqTrans
        (congrAdd (.eqRefl _) (frobPairJBody_at M' p' b1 b2 e' c' i' k))
    exact hcoord.eqTrans ((RationalSignedInteger.natCode_add _ _).eqTrans (natCode_congr hsum_succ.eqSymm))

private theorem frobOrbitVec_mul_conj_gen_at {M p k₁ k₂ b b' e c : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor M) M
        (frobOrbitVec M p k₁ b e) (cyclicConjugate M (frobOrbitVec M p k₂ b' e))) c ≐
      natCode (frobPairInnerGen M p k₁ k₂ b b' e c) := by
  have hMp := pos_of_one_le hM
  -- Outer induction on `k₁`
  ipra_induct k₁ using [subst_entry, subst_rationalProduct, subst_cyclicTensor,
    subst_frobOrbitVec, subst_cyclicConjugate, subst_natCode, subst_frobPairInnerGen]
  · have hzero : Γ ⊢[PRAAx] rationalProduct (cyclicTensor M) M
        (frobOrbitVec M p zero b e) (cyclicConjugate M (frobOrbitVec M p k₂ b' e)) ≐
        rationalZero M := by
      have h1 : Γ ⊢[PRAAx] rationalProduct (cyclicTensor M) M
          (frobOrbitVec M p zero b e) (cyclicConjugate M (frobOrbitVec M p k₂ b' e)) ≐
          rationalProduct (cyclicTensor M) M
            (cyclicConjugate M (frobOrbitVec M p k₂ b' e)) (rationalZero M) := by
        refine (cyclic_product_comm M _ _).eqTrans ?_
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M, .eqRefl _, frobOrbitVec_zero M p b e]
          using [subst_rationalProduct, subst_cyclicTensor]
      exact h1.eqTrans (rational_product_zero_right (cyclicTensor M) M _)
    exact (entry_congr hzero (.eqRefl c)).eqTrans
      ((rational_zero_at M c hc).eqTrans (natCode_congr (sum_zero _ _).eqSymm))
  · ipra_step [ih] with [hM, hMp, hc] using [subst_entry, subst_rationalProduct,
      subst_cyclicTensor, subst_frobOrbitVec, subst_cyclicConjugate, subst_natCode,
      subst_frobPairInnerGen]
    ipra_scope k sh Δ shifting [M]
    let p' := sh p; let k₂' := sh k₂
    let b1 := sh b; let b2 := sh b'; let e' := sh e; let c' := sh c
    have hprod_add : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor M') M'
          (frobOrbitVec M' p' (succ k) b1 e')
          (cyclicConjugate M' (frobOrbitVec M' p' k₂' b2 e')) ≐
        rationalAdd M'
          (rationalProduct (cyclicTensor M') M'
            (frobOrbitVec M' p' k b1 e')
            (cyclicConjugate M' (frobOrbitVec M' p' k₂' b2 e')))
          (rationalProduct (cyclicTensor M') M'
            (rationalBasis M' (rem (b1 * e' * pw p' k) M'))
            (cyclicConjugate M' (frobOrbitVec M' p' k₂' b2 e'))) := by
      have hp1 : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor M') M'
            (frobOrbitVec M' p' (succ k) b1 e')
            (cyclicConjugate M' (frobOrbitVec M' p' k₂' b2 e')) ≐
          rationalProduct (cyclicTensor M') M'
            (cyclicConjugate M' (frobOrbitVec M' p' k₂' b2 e'))
            (rationalAdd M' (frobOrbitVec M' p' k b1 e')
              (rationalBasis M' (rem (b1 * e' * pw p' k) M'))) := by
        refine (cyclic_product_comm M' _ _).eqTrans ?_
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M', .eqRefl _, frobOrbitVec_succ M' p' k b1 e']
          using [subst_rationalProduct, subst_cyclicTensor]
      exact hp1.eqTrans ((rational_product_add_right (cyclicTensor M') M' _ _ _).eqTrans
        (by ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
              with [.eqRefl M', cyclic_product_comm M' _ _, cyclic_product_comm M' _ _]
              using [subst_rationalAdd]))
    have hbasis := frob_basis_mul_conj_at (M := M') (p := p') (b := b1) (b' := b2)
      (e := e') (c := c') (i := k) (k := k₂') hM hc
    have hcoord := (entry_congr hprod_add (.eqRefl c')).eqTrans
      ((rational_add_at M' _ _ c' hc).eqTrans (add_congr ih hbasis))
    have hIBody_at : Δ ⊢[PRAAx]
        inst2 frobPairIBody k
          (pairT k₂' (pairT (pairT M' p') (pairT (pairT b1 b2) (pairT e' c')))) ≐
        ap2 (sumF frobPairJBody) k₂'
          (pairT k (pairT (pairT M' p') (pairT (pairT b1 b2) (pairT e' c')))) := by
      ipra_eval [frobPairIBody, subst_sumF_app, subst_pairT]
    have hsum_succ := (sum_succ' frobPairIBody k
      (pairT k₂' (pairT (pairT M' p') (pairT (pairT b1 b2) (pairT e' c'))))).eqTrans
      (congrAdd (.eqRefl _) hIBody_at)
    exact hcoord.eqTrans ((RationalSignedInteger.natCode_add _ _).eqTrans (natCode_congr hsum_succ.eqSymm))

/-- Coordinate readback of `F_b(e) * conj(F_{b'}(e))`: equals `natCode (frobPairInner M p m b b' e c)`. -/
theorem frobOrbitVec_mul_conjugate_at {M p m b b' e c : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor M) M
        (frobOrbitVec M p m b e) (cyclicConjugate M (frobOrbitVec M p m b' e))) c ≐
      natCode (frobPairInner M p m b b' e c) :=
  frobOrbitVec_mul_conj_gen_at hM hc

/-! ## Exact pairing reduction and Frobenius-orbit orthogonality modulo `E_{M*K}` -/

/-- Exact reduction of `frobPairingCount M p m b b' c` to `m * frobShiftSum M p m b b' c`
whenever `M ≥ 1`, `m ≥ 1`, `p^m ≡ 1 (mod M)`, and `c < M`. -/
theorem frobPairingCount_eq_shift_sum {M p m b b' c : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] frobPairingCount M p m b b' c ≐ m * frobShiftSum M p m b b' c := by
  have hMp := pos_of_one_le hM
  have hmp := pos_of_one_le hm
  have hcop_p : Γ ⊢[PRAAx] gcd p M ≐ one := coprime_of_pow_rem_one hM hm hpM
  let pl0 := pairT m (pairT (pairT M p) (pairT (pairT b b') c))
  let bodyEI : PTm 3 :=
    let pl := var 2
    let m₁ := fstT pl
    let r := sndT pl
    let M₁ := fstT (fstT r)
    let p₁ := sndT (fstT r)
    let b₁ := fstT (fstT (sndT r))
    let b'₁ := sndT (fstT (sndT r))
    let c₁ := sndT (sndT r)
    ap2 (sumF frobPairJBody) m₁
      (pairT (var 1) (pairT (pairT M₁ p₁) (pairT (pairT b₁ b'₁) (pairT (var 0) c₁))))
  have hswap1_lhs : Γ ⊢[PRAAx] frobPairingCount M p m b b' c ≐
      ap2 (sumF (oB bodyEI)) M (pairT m pl0) := by
    refine sum_congr_bounded frobPairEBody (oB bodyEI) _ _ M ?_
    ipra_enter [_he] using [subst_inst2, subst_pairT, subst_frobPairInner, subst_frobPairInnerGen]
    let Δe := lt (var 0) (Syn.shift M) :: List.map Fm.shift Γ
    have h1 := frobPairEBody_at (Γ := Δe) (Syn.shift M) (Syn.shift p) (Syn.shift m)
      (Syn.shift b) (Syn.shift b') (Syn.shift c) (var 0)
    have h2 : Δe ⊢[PRAAx]
        inst2 (oB bodyEI) (var 0) (pairT (Syn.shift m) (Syn.shift pl0)) ≐
        frobPairInner (Syn.shift M) (Syn.shift p) (Syn.shift m)
          (Syn.shift b) (Syn.shift b') (var 0) (Syn.shift c) := by
      have h2a : Δe ⊢[PRAAx]
          inst2 (oB bodyEI) (var 0) (pairT (Syn.shift m) (Syn.shift pl0)) ≐
          ap2 (sumF (rowB bodyEI)) (Syn.shift m) (pairT (var 0) (Syn.shift pl0)) := by
        ipra_eval [oB, subst_sumF_app, subst_pairT]
      refine h2a.eqTrans ?_
      unfold frobPairInner frobPairInnerGen
      refine sum_congr_bounded (rowB bodyEI) frobPairIBody _ _ (Syn.shift m) ?_
      ipra_enter [_hi] using [subst_inst2, subst_pairT]
      have hss : ∀ (t : PTm n),
          Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) t) =
            Syn.subst (fun i => var i.succ.succ) t := fun t => by
        simp [Syn.subst_subst]
      simp only [hss]
      let Δi := lt (var 0) (Syn.subst (fun i => var i.succ.succ) m) :: List.map Fm.shift Δe
      let M2 := Syn.subst (fun i => var i.succ.succ) M
      let p2 := Syn.subst (fun i => var i.succ.succ) p
      let m2 := Syn.subst (fun i => var i.succ.succ) m
      let b2 := Syn.subst (fun i => var i.succ.succ) b
      let b'2 := Syn.subst (fun i => var i.succ.succ) b'
      let c2 := Syn.subst (fun i => var i.succ.succ) c
      have hL : Δi ⊢[PRAAx]
          inst2 (rowB bodyEI) (var 0) (pairT (var 1) (Syn.subst (fun i => var i.succ.succ) pl0)) ≐
          ap2 (sumF frobPairJBody) m2
            (pairT (var 0) (pairT (pairT M2 p2) (pairT (pairT b2 b'2) (pairT (var 1) c2)))) := by
        ipra_eval [rowB, bodyEI, pl0, subst_sumF_app, subst_pairT]
      have hR : Δi ⊢[PRAAx]
          inst2 frobPairIBody (var 0)
            (pairT m2 (pairT (pairT M2 p2) (pairT (pairT b2 b'2) (pairT (var 1) c2)))) ≐
          ap2 (sumF frobPairJBody) m2
            (pairT (var 0) (pairT (pairT M2 p2) (pairT (pairT b2 b'2) (pairT (var 1) c2)))) := by
        ipra_eval [frobPairIBody, subst_sumF_app, subst_pairT]
      exact hL.eqTrans hR.eqSymm
    exact h1.eqTrans h2.eqSymm
  have hswap1 := fubini (Γ := Γ) bodyEI M m pl0
  have hinner_const : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 (pB bodyEI) (var 0) (Syn.shift (pairT M pl0)) ≐
      Syn.shift (frobShiftSum M p m b b' c)) := by
    ipra_enter [hi] with [hM, hMp, hm, hmp, hpM, hcop_p, hc]
      using [subst_inst2, subst_pairT, subst_frobShiftSum, subst_gcd]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let i : PTm (n + 1) := var 0
    let Δ := lt i (S m) :: List.map Fm.shift Γ
    let bodyEJ : PTm 3 :=
      let pl := var 2
      let i₁ := fstT pl
      let r := sndT pl
      let M₁ := fstT (fstT r)
      let p₁ := sndT (fstT r)
      let b₁ := fstT (fstT (sndT r))
      let b'₁ := sndT (fstT (sndT r))
      let c₁ := sndT (sndT r)
      eqb (modSub M₁ (rem (b₁ * var 0 * pw p₁ i₁) M₁) (rem (b'₁ * var 0 * pw p₁ (var 1)) M₁)) c₁
    let plJ := pairT i (pairT (pairT (S M) (S p)) (pairT (pairT (S b) (S b')) (S c)))
    have hL1 : Δ ⊢[PRAAx] inst2 (pB bodyEI) i (pairT (S M) (S pl0)) ≐
        ap2 (sumF (oB bodyEJ)) (S M) (pairT (S m) plJ) := by
      have hL1a : Δ ⊢[PRAAx] inst2 (pB bodyEI) i (pairT (S M) (S pl0)) ≐
          ap2 (sumF (colB bodyEI)) (S M) (pairT i (S pl0)) := by
        ipra_eval [pB, subst_sumF_app, subst_pairT]
      refine hL1a.eqTrans ?_
      refine sum_congr_bounded (colB bodyEI) (oB bodyEJ) (pairT i (S pl0)) (pairT (S m) plJ) (S M) ?_
      ipra_enter [_he] using [subst_inst2, subst_pairT]
      have hss : ∀ (t : PTm n),
          Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) t) =
            Syn.subst (fun k => var k.succ.succ) t := fun t => by
        simp [Syn.subst_subst]
      let Δe2 := lt (var 0) (Syn.subst (fun k => var k.succ.succ) M) :: List.map Fm.shift Δ
      let M2 := Syn.subst (fun k => var k.succ.succ) M
      let p2 := Syn.subst (fun k => var k.succ.succ) p
      let m2 := Syn.subst (fun k => var k.succ.succ) m
      let b2 := Syn.subst (fun k => var k.succ.succ) b
      let b'2 := Syn.subst (fun k => var k.succ.succ) b'
      let c2 := Syn.subst (fun k => var k.succ.succ) c
      let i2 := Syn.subst (fun k => var k.succ) i
      let plJ2 := pairT i2 (pairT (pairT M2 p2) (pairT (pairT b2 b'2) c2))
      have hA : Δe2 ⊢[PRAAx]
          inst2 (colB bodyEI) (var 0) (pairT i2 (Syn.subst (fun k => var k.succ.succ) pl0)) ≐
          ap2 (sumF frobPairJBody) m2
            (pairT i2 (pairT (pairT M2 p2) (pairT (pairT b2 b'2) (pairT (var 0) c2)))) := by
        ipra_eval [colB, bodyEI, pl0, subst_sumF_app, subst_pairT]
      have hB : Δe2 ⊢[PRAAx]
          inst2 (oB bodyEJ) (var 0) (pairT m2 plJ2) ≐
          ap2 (sumF (rowB bodyEJ)) m2 (pairT (var 0) plJ2) := by
        ipra_eval [oB, subst_sumF_app, subst_pairT]
      have hC : Δe2 ⊢[PRAAx]
          ap2 (sumF (rowB bodyEJ)) m2 (pairT (var 0) plJ2) ≐
          ap2 (sumF frobPairJBody) m2
            (pairT i2 (pairT (pairT M2 p2) (pairT (pairT b2 b'2) (pairT (var 0) c2)))) := by
        refine sum_congr_bounded (rowB bodyEJ) frobPairJBody _ _ m2 ?_
        ipra_enter [_hj] using [subst_inst2, subst_pairT]
        let S3 (v : PTm (n + 1 + 1)) := Syn.subst (fun k => var k.succ) v
        let j : PTm (n + 1 + 1 + 1) := var 0
        let Δj := lt j (S3 m2) :: List.map Fm.shift Δe2
        let rhs := eqb (modSub (S3 M2)
          (rem (S3 b2 * var 1 * pw (S3 p2) (S3 i2)) (S3 M2))
          (rem (S3 b'2 * var 1 * pw (S3 p2) j) (S3 M2))) (S3 c2)
        have hL : Δj ⊢[PRAAx] inst2 (rowB bodyEJ) j (pairT (var 1) (S3 plJ2)) ≐ rhs := by
          ipra_eval [rowB, bodyEJ, plJ2, S3, subst_pairT, subst_modSub, subst_rem, subst_pw_local, subst_eqb]
        have hR : Δj ⊢[PRAAx]
            inst2 frobPairJBody j
              (pairT (S3 i2) (pairT (pairT (S3 M2) (S3 p2)) (pairT (pairT (S3 b2) (S3 b'2)) (pairT (var 1) (S3 c2))))) ≐
            rhs := by
          ipra_eval [frobPairJBody, subst_modSub, subst_rem, subst_pw_local, subst_eqb]
        exact hL.eqTrans hR.eqSymm
      simp only [S, plJ, subst_pairT, hss]
      exact hA.eqTrans (hB.eqTrans hC).eqSymm
    have hswap2 := fubini (Γ := Δ) bodyEJ (S M) (S m) plJ
    let shiftJBody : PTm 2 :=
      let r := sndT (var 1)
      let M₁ := fstT (fstT r)
      let p₁ := sndT (fstT r)
      let b₁ := fstT (fstT (sndT r))
      let b'₁ := sndT (fstT (sndT r))
      let c₁ := sndT (sndT r)
      cyclicHitCount M₁ (modSub M₁ (b₁ * pw p₁ (fstT (var 1))) (b'₁ * pw p₁ (var 0))) c₁
    have hL2 : Δ ⊢[PRAAx] ap2 (sumF (pB bodyEJ)) (S m) (pairT (S M) plJ) ≐
        ap2 (sumF shiftJBody) (S m) plJ := by
      refine sum_congr_bounded (pB bodyEJ) shiftJBody (pairT (S M) plJ) plJ (S m) ?_
      ipra_enter [_hj] with [hM, hMp, hc] using [subst_inst2, subst_pairT, subst_cyclicHitCount,
        subst_modSub, subst_rem, subst_pw_local]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
      let j : PTm (n + 1 + 1) := var 0
      let Δj := lt j (S2 (S m)) :: List.map Fm.shift Δ
      have hP : Δj ⊢[PRAAx] inst2 (pB bodyEJ) j (pairT (S2 (S M)) (S2 plJ)) ≐
          ap2 (sumF (colB bodyEJ)) (S2 (S M)) (pairT j (S2 plJ)) := by
        ipra_eval [pB, subst_sumF_app, subst_pairT]
      have hQ : Δj ⊢[PRAAx] inst2 shiftJBody j (S2 plJ) ≐
          cyclicHitCount (S2 (S M))
            (modSub (S2 (S M)) (S2 (S b) * pw (S2 (S p)) (S2 i)) (S2 (S b') * pw (S2 (S p)) j))
            (S2 (S c)) := by
        ipra_eval [shiftJBody, plJ, S2, subst_pairT, subst_cyclicHitCount, subst_modSub, subst_rem, subst_pw_local]
      refine hP.eqTrans (Prf.eqTrans ?_ hQ.eqSymm)
      unfold cyclicHitCount
      refine sum_congr_bounded (colB bodyEJ) cyclicHitBody _ _ (S2 (S M)) ?_
      ipra_enter [_he] with [hM, hMp, hc] using [subst_inst2, subst_pairT, subst_modSub,
        subst_rem, subst_pw_local]
      let S3 (v : PTm (n + 1 + 1)) := Syn.subst (fun k => var k.succ) v
      let e : PTm (n + 1 + 1 + 1) := var 0
      let Δe := lt e (S3 (S2 (S M))) :: List.map Fm.shift Δj
      have hm1 : Δe ⊢[PRAAx]
          modSub (S3 (S2 (S M)))
            (rem (S3 (S2 (S b)) * e * pw (S3 (S2 (S p))) (S3 (S2 i))) (S3 (S2 (S M))))
            (rem (S3 (S2 (S b')) * e * pw (S3 (S2 (S p))) (S3 j)) (S3 (S2 (S M)))) ≐
          rem (e * modSub (S3 (S2 (S M)))
            (S3 (S2 (S b)) * pw (S3 (S2 (S p))) (S3 (S2 i)))
            (S3 (S2 (S b')) * pw (S3 (S2 (S p))) (S3 j))) (S3 (S2 (S M))) := by
        have hre1 : Δe ⊢[PRAAx] S3 (S2 (S b)) * e * pw (S3 (S2 (S p))) (S3 (S2 i)) ≐
            e * (S3 (S2 (S b)) * pw (S3 (S2 (S p))) (S3 (S2 i))) := by ipra_ring
        have hre2 : Δe ⊢[PRAAx] S3 (S2 (S b')) * e * pw (S3 (S2 (S p))) (S3 j) ≐
            e * (S3 (S2 (S b')) * pw (S3 (S2 (S p))) (S3 j)) := by ipra_ring
        have h_a := modSub_congr_rem hM
          (congrAp2 remF hre1 (.eqRefl _)) (congrAp2 remF hre2 (.eqRefl _))
        have h_c := modSub_mul_scale_left (M := S3 (S2 (S M))) (u := e)
          (a := S3 (S2 (S b)) * pw (S3 (S2 (S p))) (S3 (S2 i)))
          (b := S3 (S2 (S b')) * pw (S3 (S2 (S p))) (S3 j)) hM
        have hlt_ms := modSub_lt hMp
          (e * (S3 (S2 (S b)) * pw (S3 (S2 (S p))) (S3 (S2 i))))
          (e * (S3 (S2 (S b')) * pw (S3 (S2 (S p))) (S3 j)))
        have h_b :=
          (modSub_mod_left hMp
            (S3 (S2 (S b)) * e * pw (S3 (S2 (S p))) (S3 (S2 i)))
            (rem (S3 (S2 (S b')) * e * pw (S3 (S2 (S p))) (S3 j)) (S3 (S2 (S M))))).eqTrans
          (modSub_mod_right hMp
            (S3 (S2 (S b)) * e * pw (S3 (S2 (S p))) (S3 (S2 i)))
            (S3 (S2 (S b')) * e * pw (S3 (S2 (S p))) (S3 j)))
        exact h_b.eqTrans (h_a.eqTrans ((Division.div_mod_of_lt hMp hlt_ms).andE₂.eqSymm.eqTrans h_c))
      have hss23 : ∀ (t : PTm (n + 1)), S3 (S2 t) = Syn.subst (fun k => var k.succ.succ) t :=
        fun t => by simp [S2, S3, Syn.subst_subst]
      let rhsE := eqb (rem (e * modSub (S3 (S2 (S M)))
          (S3 (S2 (S b)) * pw (S3 (S2 (S p))) (S3 (S2 i)))
          (S3 (S2 (S b')) * pw (S3 (S2 (S p))) (S3 j))) (S3 (S2 (S M)))) (S3 (S2 (S c)))
      have hlhs1 : Δe ⊢[PRAAx]
          inst2 (colB bodyEJ) e (pairT (S3 j) (S3 (S2 plJ))) ≐
          eqb (modSub (S3 (S2 (S M)))
            (rem (S3 (S2 (S b)) * e * pw (S3 (S2 (S p))) (S3 (S2 i))) (S3 (S2 (S M))))
            (rem (S3 (S2 (S b')) * e * pw (S3 (S2 (S p))) (S3 j)) (S3 (S2 (S M))))) (S3 (S2 (S c))) := by
        simp only [hss23]
        ipra_eval [colB, bodyEJ, plJ, S2, S3, subst_pairT, subst_modSub, subst_rem, subst_pw_local, subst_eqb]
      have hlhs : Δe ⊢[PRAAx] inst2 (colB bodyEJ) e (pairT (S3 j) (S3 (S2 plJ))) ≐ rhsE :=
        hlhs1.eqTrans (Common.congrEqb hm1 (.eqRefl _))
      have hrhs : Δe ⊢[PRAAx]
          inst2 cyclicHitBody e
            (pairT (modSub (S3 (S2 (S M)))
              (S3 (S2 (S b)) * pw (S3 (S2 (S p))) (S3 (S2 i)))
              (S3 (S2 (S b')) * pw (S3 (S2 (S p))) (S3 j)))
              (pairT (S3 (S2 (S M))) (S3 (S2 (S c))))) ≐ rhsE := by
        simp only [rhsE, hss23]
        ipra_eval [cyclicHitBody, S2, S3, subst_modSub, subst_rem, subst_pw_local, subst_eqb]
      exact hlhs.eqTrans hrhs.eqSymm
    have hrot := (sum_rotate shiftJBody hmp i plJ).eqSymm
    have hcancel : Δ ⊢[PRAAx]
        ap2 (sumF (Syn.subst ![rem (fstT (var 1) + var 0) (fstT (sndT (var 1))), sndT (sndT (var 1))] shiftJBody))
          (S m) (pairT i (pairT (S m) plJ)) ≐
        frobShiftSum (S M) (S p) (S m) (S b) (S b') (S c) := by
      refine sum_congr_bounded _ frobShiftSumBody _ _ (S m) ?_
      ipra_enter [_hh] with [hM, hMp, hm, hmp, hpM, hcop_p, hc]
        using [subst_inst2, subst_pairT, subst_cyclicHitCount, subst_modSub, subst_rem,
          subst_pw_local, subst_gcd]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
      let h : PTm (n + 1 + 1) := var 0
      let Δh := lt h (S2 (S m)) :: List.map Fm.shift Δ
      have hpw_shift : Δh ⊢[PRAAx]
          rem (pw (S2 (S p)) (rem (S2 i + h) (S2 (S m)))) (S2 (S M)) ≐
          rem (pw (S2 (S p)) (S2 i) * pw (S2 (S p)) h) (S2 (S M)) :=
        (rem_pw_mod (Γ := Δh) (k := S2 i + h) hM hm hpM).eqSymm.eqTrans
          (congrAp2 remF (pw_add (S2 (S p)) (S2 i) h) (.eqRefl (S2 (S M))))
      have hms_eq : Δh ⊢[PRAAx]
          modSub (S2 (S M)) (S2 (S b) * pw (S2 (S p)) (S2 i))
            (S2 (S b') * pw (S2 (S p)) (rem (S2 i + h) (S2 (S m)))) ≐
          rem (pw (S2 (S p)) (S2 i) *
            modSub (S2 (S M)) (S2 (S b)) (S2 (S b') * pw (S2 (S p)) h)) (S2 (S M)) := by
        have h1 := modSub_congr_rem (Γ := Δh) hM
          (.eqRefl (rem (S2 (S b) * pw (S2 (S p)) (S2 i)) (S2 (S M))))
          (Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δh) hMp
            (.eqRefl (rem (S2 (S b')) (S2 (S M)))) hpw_shift)
        have hre : Δh ⊢[PRAAx]
            S2 (S b') * (pw (S2 (S p)) (S2 i) * pw (S2 (S p)) h) ≐
            pw (S2 (S p)) (S2 i) * (S2 (S b') * pw (S2 (S p)) h) := by ipra_ring
        have h2 := modSub_congr_rem (Γ := Δh) hM
          (congrAp2 remF (mul_comm (S2 (S b)) (pw (S2 (S p)) (S2 i))) (.eqRefl _))
          (congrAp2 remF hre (.eqRefl _))
        have hlt := modSub_lt hMp
          (pw (S2 (S p)) (S2 i) * S2 (S b))
          (pw (S2 (S p)) (S2 i) * (S2 (S b') * pw (S2 (S p)) h))
        exact h1.eqTrans (h2.eqTrans ((Division.div_mod_of_lt hMp hlt).andE₂.eqSymm.eqTrans
          (modSub_mul_scale_left hM)))
      have hcop_i := coprime_pow_left (coprime_of_pow_rem_one (Γ := Δh) hM hm hpM) (S2 i)
      let x0 := pw (S2 (S p)) (S2 i) * modSub (S2 (S M)) (S2 (S b)) (S2 (S b') * pw (S2 (S p)) h)
      have hhit_rem : Δh ⊢[PRAAx]
          cyclicHitCount (S2 (S M)) (rem x0 (S2 (S M))) (S2 (S c)) ≐
          cyclicHitCount (S2 (S M)) x0 (S2 (S c)) := by
        unfold cyclicHitCount
        refine sum_congr_bounded cyclicHitBody cyclicHitBody _ _ (S2 (S M)) ?_
        ipra_enter [_he] with [hM, hMp] using [subst_inst2, subst_pairT, subst_rem]
        let S3 (v : PTm (n + 1 + 1)) := Syn.subst (fun k => var k.succ) v
        let e : PTm (n + 1 + 1 + 1) := var 0
        let Δhe := lt e (S3 (S2 (S M))) :: List.map Fm.shift Δh
        have hr := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δhe) hMp
          (x := e) (y := e) (x' := rem (S3 x0) (S3 (S2 (S M)))) (y' := S3 x0)
          (.eqRefl (rem e (S3 (S2 (S M))))) (rem_idem hMp)
        have hL : Δhe ⊢[PRAAx]
            inst2 cyclicHitBody e (pairT (rem (S3 x0) (S3 (S2 (S M)))) (pairT (S3 (S2 (S M))) (S3 (S2 (S c))))) ≐
            eqb (rem (e * rem (S3 x0) (S3 (S2 (S M)))) (S3 (S2 (S M)))) (S3 (S2 (S c))) := by
          ipra_eval [cyclicHitBody, subst_rem, subst_eqb]
        have hR : Δhe ⊢[PRAAx]
            inst2 cyclicHitBody e (pairT (S3 x0) (pairT (S3 (S2 (S M))) (S3 (S2 (S c))))) ≐
            eqb (rem (e * S3 x0) (S3 (S2 (S M)))) (S3 (S2 (S c))) := by
          ipra_eval [cyclicHitBody, subst_rem, subst_eqb]
        exact hL.eqTrans ((Common.congrEqb hr (.eqRefl _)).eqTrans hR.eqSymm)
      have hstep : Δh ⊢[PRAAx]
          cyclicHitCount (S2 (S M))
            (modSub (S2 (S M)) (S2 (S b) * pw (S2 (S p)) (S2 i))
              (S2 (S b') * pw (S2 (S p)) (rem (S2 i + h) (S2 (S m))))) (S2 (S c)) ≐
          cyclicHitCount (S2 (S M)) (rem x0 (S2 (S M))) (S2 (S c)) := by
        ipra_congr (cyclicHitCount (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl _, hms_eq, .eqRefl _] using [subst_cyclicHitCount]
      have hrot_eval : Δh ⊢[PRAAx]
          inst2 (Syn.subst ![rem (fstT (var 1) + var 0) (fstT (sndT (var 1))), sndT (sndT (var 1))] shiftJBody)
            h (pairT (S2 i) (pairT (S2 (S m)) (S2 plJ))) ≐
          cyclicHitCount (S2 (S M))
            (modSub (S2 (S M)) (S2 (S b) * pw (S2 (S p)) (S2 i))
              (S2 (S b') * pw (S2 (S p)) (rem (S2 i + h) (S2 (S m))))) (S2 (S c)) := by
        ipra_eval [shiftJBody, plJ, S2, subst_pairT, subst_cyclicHitCount, subst_modSub, subst_pw_local, subst_rem]
      exact hrot_eval.eqTrans
        ((hstep.eqTrans (hhit_rem.eqTrans (cyclicHitCount_unit_mul hM hcop_i hc))).eqTrans
          (frobShiftSumBody_at (S2 (S M)) (S2 (S p)) (S2 (S b)) (S2 (S b')) (S2 (S c)) h).eqSymm)
    exact hL1.eqTrans (hswap2.eqTrans (hL2.eqTrans (hrot.eqTrans hcancel)))
  exact hswap1_lhs.eqTrans (hswap1.eqTrans
    (SumTactics.sum_const_of (pB bodyEI) m (frobShiftSum M p m b b' c) (pairT M pl0) hinner_const))

/-- Under `M ≥ 1`, `m ≥ 1`, and `p^m ≡ 1 (mod M)`, `frobPairingAvg M p m b b' ≐ frobShiftVec M p m b b'`. -/
theorem frobPairingAvg_eq_frobShiftVec {M p m b b' : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] frobPairingAvg M p m b b' ≐ frobShiftVec M p m b b' := by
  refine packed_vectors_eq_of_entries M _ _ ⟨frobPairingAvgBody, _, rfl⟩ ⟨frobShiftVecBody, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hm, hpM] using [subst_frobPairingAvg, subst_frobShiftVec]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  have hred := frobPairingCount_eq_shift_sum (p := S p) (m := S m) (b := S b) (b' := S b')
    hM hm hpM hc
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hnorm : Δ ⊢[PRAAx]
      normalize (ZT.ofNat (frobPairingCount (S M) (S p) (S m) (S b) (S b') c)) (S m * S M) ≐
      normalize (ZT.ofNat (frobShiftSum (S M) (S p) (S m) (S b) (S b') c)) (S M) :=
    normalize_congr_cross (positive_product hm hM) hM (by
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat]
      rw [natEq hred]
      simp only [Q.mk_mul, map_mul]
      ring)
  exact (frobPairingAvg_at _ _ _ _ _ c hc).eqTrans
    (hnorm.eqTrans (frobShiftVec_at _ _ _ _ _ c hc).eqSymm)

/-- Frobenius-orbit orthogonality on `frobShiftVec` modulo `E_{M*K}`:
`E_{M*K} * embedVector M K (frobShiftVec M p m b b') ≐ frobMatchCount M p m b b' · E_{M*K}`. -/
theorem frobShiftVec_mul_projector {M K p m b b' : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobShiftVec M p m b b')) ≐
      rationalScale (M * K) (natCode (frobMatchCount M p m b b')) (rationalProjector (M * K)) := by
  ipra_induct m using [subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
    subst_embedVector, subst_frobShiftVec, subst_rationalScale, subst_natCode,
    subst_frobMatchCount]
  · have h1 : Γ ⊢[PRAAx] embedVector M K (frobShiftVec M p zero b b') ≐ rationalZero (M * K) := by
      have hc : Γ ⊢[PRAAx] embedVector M K (frobShiftVec M p zero b b') ≐
          embedVector M K (rationalZero M) := by
        ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M, .eqRefl K, frobShiftVec_zero M p b b' hM] using [subst_embedVector]
      exact hc.eqTrans (embedVector_zero M K)
    have hL : Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobShiftVec M p zero b b')) ≐
        rationalZero (M * K) := by
      have hc : Γ ⊢[PRAAx]
          rationalProduct (cyclicTensor (M * K)) (M * K)
            (rationalProjector (M * K)) (embedVector M K (frobShiftVec M p zero b b')) ≐
          rationalProduct (cyclicTensor (M * K)) (M * K)
            (rationalProjector (M * K)) (rationalZero (M * K)) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl (M * K), .eqRefl (rationalProjector (M * K)), h1]
          using [subst_rationalProduct, subst_cyclicTensor]
      exact hc.eqTrans (rational_product_zero_right (cyclicTensor (M * K)) (M * K) _)
    have hR : Γ ⊢[PRAAx]
        rationalScale (M * K) (natCode (frobMatchCount M p zero b b')) (rationalProjector (M * K)) ≐
        rationalZero (M * K) := by
      have h0 : Γ ⊢[PRAAx] frobMatchCount M p zero b b' ≐ zero := sum_zero _ _
      have hc : Γ ⊢[PRAAx]
          rationalScale (M * K) (natCode (frobMatchCount M p zero b b')) (rationalProjector (M * K)) ≐
          rationalScale (M * K) (natCode zero) (rationalProjector (M * K)) := by
        ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
          with [.eqRefl (M * K), h0, .eqRefl (rationalProjector (M * K))]
          using [subst_rationalScale, subst_natCode]
      exact hc.eqTrans (rationalScale_zero_vec (M * K) _)
    exact hL.eqTrans hR.eqSymm
  · ipra_step [ih] with [hM, hK] using [subst_rationalProduct, subst_cyclicTensor,
      subst_rationalProjector, subst_embedVector, subst_frobShiftVec,
      subst_rationalScale, subst_natCode, subst_frobMatchCount]
    ipra_scope k sh Δ shifting [M]
    let K' := sh K; let p' := sh p; let b1 := sh b; let b2 := sh b'
    let MK := M' * K'
    let ak := modSub M' b1 (b2 * pw p' k)
    have hadd_emb : Δ ⊢[PRAAx]
        embedVector M' K' (frobShiftVec M' p' (succ k) b1 b2) ≐
        rationalAdd MK
          (embedVector M' K' (frobShiftVec M' p' k b1 b2))
          (embedVector M' K' (cyclicAvg M' ak)) := by
      have hc : Δ ⊢[PRAAx]
          embedVector M' K' (frobShiftVec M' p' (succ k) b1 b2) ≐
          embedVector M' K' (rationalAdd M' (frobShiftVec M' p' k b1 b2) (cyclicAvg M' ak)) := by
        ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M', .eqRefl K', frobShiftVec_succ M' p' k b1 b2 hM]
          using [subst_embedVector]
      exact hc.eqTrans (embedVector_add M' K' _ _ hK)
    have hL : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
          (embedVector M' K' (frobShiftVec M' p' (succ k) b1 b2)) ≐
        rationalAdd MK
          (rationalScale MK (natCode (frobMatchCount M' p' k b1 b2)) (rationalProjector MK))
          (rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
            (embedVector M' K' (cyclicAvg M' ak))) := by
      have hc : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
            (embedVector M' K' (frobShiftVec M' p' (succ k) b1 b2)) ≐
          rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
            (rationalAdd MK
              (embedVector M' K' (frobShiftVec M' p' k b1 b2))
              (embedVector M' K' (cyclicAvg M' ak))) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl MK, .eqRefl (rationalProjector MK), hadd_emb]
          using [subst_rationalProduct, subst_cyclicTensor]
      refine hc.eqTrans ((rational_product_add_right (cyclicTensor MK) MK _ _ _).eqTrans ?_)
      have ih' : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
            (embedVector M' K' (frobShiftVec M' p' k b1 b2)) ≐
          rationalScale MK (natCode (frobMatchCount M' p' k b1 b2)) (rationalProjector MK) := ih
      ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl MK, ih', .eqRefl _] using [subst_rationalAdd]
    have hmatch_succ : Δ ⊢[PRAAx]
        frobMatchCount M' p' (succ k) b1 b2 ≐
        frobMatchCount M' p' k b1 b2 + eqb (rem b1 M') (rem (b2 * pw p' k) M') :=
      (sum_succ' frobMatchBody k _).eqTrans
        (congrAdd (.eqRefl _) (frobMatchBody_at M' p' b1 b2 k))
    have hms_eqb := modSub_eq_zero_eqb (a := b1) (b := b2 * pw p' k) hM
    refine hL.eqTrans ?_
    refine .orE (eq_or_ne (rem b1 M') (rem (b2 * pw p' k) M')) ?_ ?_
    · have hdvd_ak : (rem b1 M' ≐ rem (b2 * pw p' k) M') :: Δ ⊢[PRAAx] rem ak M' ≐ zero := by
        have h1 := hms_eqb.wk.eqTrans (eqb_of_eq Prf.hyp0)
        exact .orE (eq_or_ne (rem ak M') zero) Prf.hyp0
          (.botE _ (succ_ne_zero (h1.wk.eqSymm.eqTrans (eqb_of_ne Prf.hyp0))))
      have hterm := cyclicAvg_mul_projector_dvd hM.wk hK.wk hdvd_ak
      have hterm' : ((rem b1 M' ≐ rem (b2 * pw p' k) M') :: Δ) ⊢[PRAAx]
          rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
            (embedVector M' K' (cyclicAvg M' ak)) ≐
          rationalProjector MK := hterm
      have hstep_sum : (rem b1 M' ≐ rem (b2 * pw p' k) M') :: Δ ⊢[PRAAx]
          frobMatchCount M' p' (succ k) b1 b2 ≐ succ (frobMatchCount M' p' k b1 b2) :=
        hmatch_succ.wk.eqTrans ((congrAdd (.eqRefl _) (eqb_of_eq Prf.hyp0)).eqTrans
          ((add_succ _ zero).eqTrans (congrSucc (add_zero _))))
      have hA : ((rem b1 M' ≐ rem (b2 * pw p' k) M') :: Δ) ⊢[PRAAx]
          rationalAdd MK
            (rationalScale MK (natCode (frobMatchCount M' p' k b1 b2)) (rationalProjector MK))
            (rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
              (embedVector M' K' (cyclicAvg M' ak))) ≐
          rationalAdd MK
            (rationalScale MK (natCode (frobMatchCount M' p' k b1 b2)) (rationalProjector MK))
            (rationalProjector MK) := by
        ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl MK, .eqRefl _, hterm'] using [subst_rationalAdd]
      have hsc : ((rem b1 M' ≐ rem (b2 * pw p' k) M') :: Δ) ⊢[PRAAx]
          rationalScale MK (natCode (succ (frobMatchCount M' p' k b1 b2))) (rationalProjector MK) ≐
          rationalScale MK (natCode (frobMatchCount M' p' (succ k) b1 b2)) (rationalProjector MK) := by
        ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
          with [.eqRefl MK, hstep_sum.eqSymm, .eqRefl (rationalProjector MK)]
          using [subst_rationalScale, subst_natCode]
      exact hA.eqTrans ((rationalAdd_scale_one MK _ (rationalProjector MK)).eqTrans hsc)
    · have hndvd_ak : (neg (rem b1 M' ≐ rem (b2 * pw p' k) M')) :: Δ ⊢[PRAAx]
          neg (rem ak M' ≐ zero) := by
        have h1 := hms_eqb.wk.eqTrans (eqb_of_ne Prf.hyp0)
        exact .impI (succ_ne_zero ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans h1.wk))
      have hterm := cyclicAvg_mul_projector_not_dvd hM.wk hK.wk hndvd_ak
      have hterm' : ((neg (rem b1 M' ≐ rem (b2 * pw p' k) M')) :: Δ) ⊢[PRAAx]
          rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
            (embedVector M' K' (cyclicAvg M' ak)) ≐
          rationalZero MK := hterm
      have hstep_sum : (neg (rem b1 M' ≐ rem (b2 * pw p' k) M')) :: Δ ⊢[PRAAx]
          frobMatchCount M' p' (succ k) b1 b2 ≐ frobMatchCount M' p' k b1 b2 :=
        hmatch_succ.wk.eqTrans ((congrAdd (.eqRefl _) (eqb_of_ne Prf.hyp0)).eqTrans (add_zero _))
      have hA : ((neg (rem b1 M' ≐ rem (b2 * pw p' k) M')) :: Δ) ⊢[PRAAx]
          rationalAdd MK
            (rationalScale MK (natCode (frobMatchCount M' p' k b1 b2)) (rationalProjector MK))
            (rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
              (embedVector M' K' (cyclicAvg M' ak))) ≐
          rationalAdd MK
            (rationalScale MK (natCode (frobMatchCount M' p' k b1 b2)) (rationalProjector MK))
            (rationalZero MK) := by
        ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl MK, .eqRefl _, hterm'] using [subst_rationalAdd]
      have hsc : ((neg (rem b1 M' ≐ rem (b2 * pw p' k) M')) :: Δ) ⊢[PRAAx]
          rationalScale MK (natCode (frobMatchCount M' p' k b1 b2)) (rationalProjector MK) ≐
          rationalScale MK (natCode (frobMatchCount M' p' (succ k) b1 b2)) (rationalProjector MK) := by
        ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
          with [.eqRefl MK, hstep_sum.eqSymm, .eqRefl (rationalProjector MK)]
          using [subst_rationalScale, subst_natCode]
      exact hA.eqTrans ((rationalAdd_zero_right_scale MK _ _).eqTrans hsc)

/-- Exact Frobenius-orbit orthogonality modulo `E_{M*K}`:
`E_{M*K} * embedVector M K (frobPairingAvg M p m b b') ≐ frobMatchCount M p m b b' · E_{M*K}`. -/
theorem frobPairingAvg_mul_projector {M K p m b b' : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hm : Γ ⊢[PRAAx] le one m) (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobPairingAvg M p m b b')) ≐
      rationalScale (M * K) (natCode (frobMatchCount M p m b b')) (rationalProjector (M * K)) := by
  have hemb : Γ ⊢[PRAAx] embedVector M K (frobPairingAvg M p m b b') ≐
      embedVector M K (frobShiftVec M p m b b') := by
    ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl M, .eqRefl K, frobPairingAvg_eq_frobShiftVec hM hm hpM]
      using [subst_embedVector]
  have hcongr : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobPairingAvg M p m b b')) ≐
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobShiftVec M p m b b')) := by
    ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (M * K), .eqRefl (rationalProjector (M * K)), hemb]
      using [subst_rationalProduct, subst_cyclicTensor]
  exact hcongr.eqTrans (frobShiftVec_mul_projector hM hK)

/-- Same-orbit specialization: when `frobMatchCount M p m b b' ≐ one`, the projected
Frobenius pairing equals `E_{M*K}`. -/
theorem frobPairingAvg_mul_projector_same_orbit {M K p m b b' : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hm : Γ ⊢[PRAAx] le one m) (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one)
    (hmatch : Γ ⊢[PRAAx] frobMatchCount M p m b b' ≐ one) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobPairingAvg M p m b b')) ≐
      rationalProjector (M * K) := by
  have h1 := frobPairingAvg_mul_projector (K := K) (b := b) (b' := b') hM hK hm hpM
  have h2 : Γ ⊢[PRAAx]
      rationalScale (M * K) (natCode (frobMatchCount M p m b b')) (rationalProjector (M * K)) ≐
      rationalScale (M * K) (natCode one) (rationalProjector (M * K)) := by
    ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
      with [.eqRefl (M * K), hmatch, .eqRefl (rationalProjector (M * K))]
      using [subst_rationalScale, subst_natCode]
  have h3 : Γ ⊢[PRAAx]
      rationalScale (M * K) (natCode one) (rationalProjector (M * K)) ≐
      rationalProjector (M * K) := by
    refine packed_vectors_eq_of_entries (M * K) _ _ ⟨_, _, rfl⟩ ⟨rationalProjectorBody, _, rfl⟩ ?_
    ipra_enter [hc] using [subst_rationalScale, subst_natCode, subst_rationalProjector]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let c : PTm (n + 1) := var 0
    have hL := (rational_scale_at (S M * S K) (natCode one) (rationalProjector (S M * S K)) c hc).eqTrans
      (multiply_congr (.eqRefl (natCode one)) (rationalProjector_at (S M * S K) c hc))
    have hmul : _ ⊢[PRAAx]
        multiply (natCode one) (normalize (signed (S M * S K) c) (S M * S K)) ≐
        normalize (signed (S M * S K) c) (S M * S K) :=
      (multiply_one_left _).eqTrans
        (normalize_fixed_point _ (normalize_well_formed _ _ (le_trans (Common.one_le_succ c) hc)))
    exact hL.eqTrans (hmul.eqTrans (rationalProjector_at (S M * S K) c hc).eqSymm)
  exact h1.eqTrans (h2.eqTrans h3)

/-- Distinct-orbit specialization: when `frobMatchCount M p m b b' ≐ zero`, the projected
Frobenius pairing equals `0`. -/
theorem frobPairingAvg_mul_projector_diff_orbit {M K p m b b' : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hm : Γ ⊢[PRAAx] le one m) (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one)
    (hmatch : Γ ⊢[PRAAx] frobMatchCount M p m b b' ≐ zero) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobPairingAvg M p m b b')) ≐
      rationalZero (M * K) := by
  have h1 := frobPairingAvg_mul_projector (K := K) (b := b) (b' := b') hM hK hm hpM
  have h2 : Γ ⊢[PRAAx]
      rationalScale (M * K) (natCode (frobMatchCount M p m b b')) (rationalProjector (M * K)) ≐
      rationalScale (M * K) (natCode zero) (rationalProjector (M * K)) := by
    ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
      with [.eqRefl (M * K), hmatch, .eqRefl (rationalProjector (M * K))]
      using [subst_rationalScale, subst_natCode]
  exact h1.eqTrans (h2.eqTrans (rationalScale_zero_vec (M * K) _))

/-- If no Frobenius shift `h < m` sends `b'` to `b (mod M)`, then `frobMatchCount ≐ 0`. -/
theorem frobMatchCount_eq_zero_of_all_ne {M p m b b' : PTm n}
    (hne : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      neg (rem (Syn.shift b) (Syn.shift M) ≐ rem (Syn.shift b' * pw (Syn.shift p) (var 0)) (Syn.shift M)))) :
    Γ ⊢[PRAAx] frobMatchCount M p m b b' ≐ zero := by
  refine sum_zero_of_bounded frobMatchBody (pairT (pairT M p) (pairT b b')) m ?_
  ipra_enter [hh] with [hne] using [subst_inst2, subst_pairT, subst_rem, subst_pw_local]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let h : PTm (n + 1) := var 0
  let Δ := lt h (S m) :: List.map Fm.shift Γ
  have hspec0 : Δ ⊢[PRAAx] lt h (S m) ⟶
      neg (rem (S b) (S M) ≐ rem (S b' * pw (S p) h) (S M)) := by
    have hfun : (fun x : Fin n =>
        Syn.subst (Syn.inst h) (Fin.cases (var 0) (fun i => var i.succ.succ) x.succ)) =
        (fun x : Fin n => var x.succ) := by
      funext x; simp [Fin.cases_succ, Syn.inst]
    simpa only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_rem,
      subst_pw_local, PTm.subst_mul, Syn.subst_var, Syn.inst_zero,
      Syn.subst_subst, Syn.up, Syn.shift, Function.comp_def, hfun] using hne.allE h
  exact (frobMatchBody_at (S M) (S p) (S b) (S b') h).eqTrans (eqb_of_ne (hspec0.impE hh))

private theorem frob_shift_ne_of_full_orbit {M p m b b' h₀ h : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one)
    (hh₀ : Γ ⊢[PRAAx] lt h₀ m) (hh : Γ ⊢[PRAAx] lt h m)
    (hne : Γ ⊢[PRAAx] neg (h ≐ h₀))
    (hmatch : Γ ⊢[PRAAx] rem b M ≐ rem (b' * pw p h₀) M)
    (hfull : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      neg (var 0 ≐ zero) ⟶
      neg (rem (Syn.shift b) (Syn.shift M) ≐ rem (Syn.shift b * pw (Syn.shift p) (var 0)) (Syn.shift M)))) :
    Γ ⊢[PRAAx] neg (rem b M ≐ rem (b' * pw p h) M) := by
  have hMp := pos_of_one_le hM
  have hmp := pos_of_one_le hm
  refine .impI ?_
  let δ := modSub m h h₀
  let Δ₁ := (rem b M ≐ rem (b' * pw p h) M) :: Γ
  have hδ_lt : Δ₁ ⊢[PRAAx] lt δ m := modSub_lt hmp.wk h h₀
  have hδ_ne0 : Δ₁ ⊢[PRAAx] neg (δ ≐ zero) := by
    let Δ₂ := (δ ≐ zero) :: Δ₁
    refine .impI ?_
    have hrem_eq : Δ₂ ⊢[PRAAx] rem h m ≐ rem h₀ m :=
      (rem_add_modSub hmp.wk.wk h h₀).eqSymm.eqTrans
        (congrAp2 remF ((congrAdd (.eqRefl h₀) Prf.hyp0).eqTrans (add_zero h₀)) (.eqRefl m))
    have heq_hh0 : Δ₂ ⊢[PRAAx] h ≐ h₀ :=
      (Division.div_mod_of_lt hmp.wk.wk hh.wk.wk).andE₂.eqSymm.eqTrans
        (hrem_eq.eqTrans (Division.div_mod_of_lt hmp.wk.wk hh₀.wk.wk).andE₂)
    exact hne.wk.wk.impE heq_hh0
  have hpw_shift : Δ₁ ⊢[PRAAx] rem (pw p h) M ≐ rem (pw p h₀ * pw p δ) M := by
    have hadd := rem_add_modSub (Γ := Δ₁) hmp.wk h h₀
    have h1 := rem_pw_mod (Γ := Δ₁) (k := h) hM.wk hm.wk hpM.wk
    have h2 := rem_pw_mod (Γ := Δ₁) (k := h₀ + δ) hM.wk hm.wk hpM.wk
    exact h1.eqTrans ((congrAp2 remF (congrPw (.eqRefl p) hadd.eqSymm) (.eqRefl M)).eqTrans
      (h2.eqSymm.eqTrans (congrAp2 remF (pw_add p h₀ δ) (.eqRefl M))))
  have hb_fix : Δ₁ ⊢[PRAAx] rem b M ≐ rem (b * pw p δ) M := by
    have h1 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ₁) hMp.wk
      (x := b') (y := b') (x' := pw p h) (y' := pw p h₀ * pw p δ)
      (.eqRefl (rem b' M)) hpw_shift
    have h2 : Δ₁ ⊢[PRAAx] rem (b' * (pw p h₀ * pw p δ)) M ≐ rem ((b' * pw p h₀) * pw p δ) M :=
      congrAp2 remF (mul_assoc b' (pw p h₀) (pw p δ)).eqSymm (.eqRefl M)
    have h3 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ₁) hMp.wk
      (x := b' * pw p h₀) (y := b) (x' := pw p δ) (y' := pw p δ)
      hmatch.wk.eqSymm (.eqRefl (rem (pw p δ) M))
    exact Prf.hyp0.eqTrans (h1.eqTrans (h2.eqTrans h3))
  have hspec0 : Δ₁ ⊢[PRAAx] lt δ m ⟶ neg (δ ≐ zero) ⟶ neg (rem b M ≐ rem (b * pw p δ) M) := by
    simpa only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_rem,
      subst_pw_local, PTm.subst_mul, PTm.subst_zero, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using hfull.wk.allE δ
  exact ((hspec0.impE hδ_lt).impE hδ_ne0).impE hb_fix

/-- If `b` has a full Frobenius orbit of length `m` modulo `M` and `b ≡ b' · p^{h₀} (mod M)`
for some `h₀ < m`, then `frobMatchCount M p m b b' ≐ one`. -/
theorem frobMatchCount_eq_one_of_full_orbit {M p m b b' h₀ : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one)
    (hh₀ : Γ ⊢[PRAAx] lt h₀ m)
    (hmatch : Γ ⊢[PRAAx] rem b M ≐ rem (b' * pw p h₀) M)
    (hfull : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      neg (var 0 ≐ zero) ⟶
      neg (rem (Syn.shift b) (Syn.shift M) ≐ rem (Syn.shift b * pw (Syn.shift p) (var 0)) (Syn.shift M)))) :
    Γ ⊢[PRAAx] frobMatchCount M p m b b' ≐ one := by
  have hsplit := split_at_lt hh₀
  have hsp3 := (congrAp2 (sumF frobMatchBody) hsplit (.eqRefl _)).eqTrans
    (sum_split₃ frobMatchBody h₀ one (monus m (succ h₀)) (pairT (pairT M p) (pairT b b')))
  have hseg1 : Γ ⊢[PRAAx] ap2 (sumF frobMatchBody) h₀ (pairT (pairT M p) (pairT b b')) ≐ zero := by
    refine sum_zero_of_bounded frobMatchBody (pairT (pairT M p) (pairT b b')) h₀ ?_
    ipra_enter [hh] with [hM, hm, hpM, hh₀, hmatch, hfull]
      using [subst_inst2, subst_pairT, subst_rem, subst_pw_local]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let h : PTm (n + 1) := var 0
    let Δ := lt h (S h₀) :: List.map Fm.shift Γ
    have hhm : Δ ⊢[PRAAx] lt h (S m) := le_trans hh (le_of_lt hh₀)
    have hne : Δ ⊢[PRAAx] neg (h ≐ S h₀) :=
      .impI (lt_irrefl (S h₀) .bot (le_congr (congrSucc Prf.hyp0) (.eqRefl (S h₀)) hh.wk))
    have hfull' : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (S m)) ⟶
        neg (var 0 ≐ zero) ⟶
        neg (rem (Syn.shift (S b)) (Syn.shift (S M)) ≐
          rem (Syn.shift (S b) * pw (Syn.shift (S p)) (var 0)) (Syn.shift (S M)))) := by
      have hcomm : ∀ (t : PTm n),
          Syn.subst (Syn.up (fun k => var k.succ)) (Syn.subst (fun k => var k.succ) t) =
            Syn.shift (S t) := by
        intro t
        simp only [S, Syn.shift, Syn.subst_subst]
        congr 1
      simpa only [hcomm] using hfull
    exact (frobMatchBody_at (S M) (S p) (S b) (S b') h).eqTrans
      (eqb_of_ne (frob_shift_ne_of_full_orbit hM hm hpM hh₀ hhm hne hmatch hfull'))
  have hseg2 : Γ ⊢[PRAAx]
      ap2 (sumF (offB frobMatchBody)) one (pairT h₀ (pairT (pairT M p) (pairT b b'))) ≐ one := by
    have h1 := sum_singleton (Γ := Γ) (offB frobMatchBody) (pairT h₀ (pairT (pairT M p) (pairT b b')))
    have hoff : Γ ⊢[PRAAx]
        inst2 (offB frobMatchBody) zero (pairT h₀ (pairT (pairT M p) (pairT b b'))) ≐
        eqb (rem b M) (rem (b' * pw p (h₀ + zero)) M) := by
      simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
        PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (congrInst2 frobMatchBody (congrAdd (fst_pair _ _) (.eqRefl zero)) (snd_pair _ _)).eqTrans
        (frobMatchBody_at M p b b' (h₀ + zero))
    exact h1.eqTrans (hoff.eqTrans
      (eqb_of_eq (hmatch.eqTrans (congrAp2 remF (congrMul (.eqRefl b')
        (congrPw (.eqRefl p) (add_zero h₀).eqSymm)) (.eqRefl M)))))
  have hseg3 : Γ ⊢[PRAAx]
      ap2 (sumF (offB frobMatchBody)) (monus m (succ h₀))
        (pairT (h₀ + one) (pairT (pairT M p) (pairT b b'))) ≐ zero := by
    refine sum_zero_of_bounded (offB frobMatchBody)
      (pairT (h₀ + one) (pairT (pairT M p) (pairT b b'))) (monus m (succ h₀)) ?_
    ipra_enter [hj] with [hM, hm, hpM, hh₀, hmatch, hfull]
      using [subst_inst2, subst_pairT, subst_rem, subst_pw_local]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let j : PTm (n + 1) := var 0
    let Δ := lt j (monus (S m) (succ (S h₀))) :: List.map Fm.shift Γ
    have hl : Δ ⊢[PRAAx] succ (S h₀ + one + j) ≐ succ (S h₀) + succ j := by ipra_ring
    have hlt_m : Δ ⊢[PRAAx] lt (S h₀ + one + j) (S m) :=
      le_congr hl.eqSymm (eq_add_of_le hh₀).eqSymm (add_le_add_left (succ (S h₀)) hj)
    have hgt : Δ ⊢[PRAAx] lt (S h₀) (S h₀ + one + j) := le_of_eq_add (d := j) (by ipra_ring)
    have hne : Δ ⊢[PRAAx] neg (S h₀ + one + j ≐ S h₀) :=
      .impI (lt_irrefl (S h₀) .bot (le_congr (.eqRefl (succ (S h₀))) Prf.hyp0 hgt.wk))
    have hfull' : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (S m)) ⟶
        neg (var 0 ≐ zero) ⟶
        neg (rem (Syn.shift (S b)) (Syn.shift (S M)) ≐
          rem (Syn.shift (S b) * pw (Syn.shift (S p)) (var 0)) (Syn.shift (S M)))) := by
      have hcomm : ∀ (t : PTm n),
          Syn.subst (Syn.up (fun k => var k.succ)) (Syn.subst (fun k => var k.succ) t) =
            Syn.shift (S t) := by
        intro t
        simp only [S, Syn.shift, Syn.subst_subst]
        congr 1
      simpa only [hcomm] using hfull
    have hoff : Δ ⊢[PRAAx]
        inst2 (offB frobMatchBody) j (pairT (S h₀ + one) (pairT (pairT (S M) (S p)) (pairT (S b) (S b')))) ≐
        eqb (rem (S b) (S M)) (rem (S b' * pw (S p) (S h₀ + one + j)) (S M)) := by
      simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
        PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (congrInst2 frobMatchBody (congrAdd (fst_pair _ _) (.eqRefl j)) (snd_pair _ _)).eqTrans
        (frobMatchBody_at (S M) (S p) (S b) (S b') (S h₀ + one + j))
    exact hoff.eqTrans (eqb_of_ne (frob_shift_ne_of_full_orbit hM hm hpM hh₀ hlt_m hne hmatch hfull'))
  exact hsp3.eqTrans ((congrAdd (congrAdd hseg1 hseg2) hseg3).eqTrans
    ((congrAdd (zero_add one) (.eqRefl zero)).eqTrans (add_zero one)))

#print axioms frobOrbitVec_at
#print axioms frobPairingAvg_at
#print axioms frobShiftVec_at
#print axioms frobOrbitVec_zero
#print axioms frobOrbitVec_succ
#print axioms frobShiftVec_zero
#print axioms frobShiftVec_succ
#print axioms frobOrbitVec_mul_conjugate_at
#print axioms frobPairingCount_eq_shift_sum
#print axioms frobPairingAvg_eq_frobShiftVec
#print axioms frobShiftVec_mul_projector
#print axioms frobPairingAvg_mul_projector
#print axioms frobPairingAvg_mul_projector_same_orbit
#print axioms frobPairingAvg_mul_projector_diff_orbit
#print axioms frobMatchCount_eq_zero_of_all_ne
#print axioms frobMatchCount_eq_one_of_full_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
