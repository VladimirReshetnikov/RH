import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DyadicShellScheduleBounds

/-! # Closed-form lower bounds on `dyadicShellGainSum`

Establishes exact finite-sum identities and closed-form lower bounds for the
accumulated dyadic-shell gain `ap2 (sumF dyadicShellGain) S (pairT E₀ (pairT X Y))`
(which is definitionally `dyadicShellGainSum X Y E₀ S` at `n = 1`), exploiting
the exact identity `4 · (X_k + 1) = M_k`:

- **Sub-cutoff regime** (`2^{E₀ + S} ≤ X`): every shell has full width `Y ∸ X`,
  so `2 · sumGain(S) + E₀ · (Y ∸ X) · (2S + 2^{E₀}) ≥ E₀ · (Y ∸ X) · 2^{E₀ + S}`.
- **In-window regime** (`X ≤ 2^{E₀ + 1}` and `2^{E₀ + S} ≤ Y`): every shell satisfies
  `X ≤ M_k ≤ Y`, giving `8 · sumGain(S) + S·XY + 2(E₀+S)(X+1)·2^{E₀+S+1} + 8S(E₀+S)Y
  ≥ S(2E₀ + S) · XY`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT maxT_eq_right)
open ReciprocalWindow (width width_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_two_g : Γ ⊢[PRAAx] le one two := le_succ_self one

private theorem succ_pred_eq_g {t : PTm n} (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] t ≐ succ (pred t) := by
  have h1 : Γ ⊢[PRAAx] t ≐ succ (monus t one) :=
    (eq_add_of_le ht).eqTrans
      ((add_comm one (monus t one)).eqTrans (succ_eq_add_one (monus t one)).eqSymm)
  have h2 : Γ ⊢[PRAAx] pred t ≐ monus t one :=
    (congrPred h1).eqTrans (pred_succ (monus t one))
  exact h1.eqTrans (congrSucc h2.eqSymm)

private theorem pw_two_add_self (e : PTm n) :
    Γ ⊢[PRAAx] pw two e + pw two e ≐ pw two (succ e) :=
  ((by ipra_ring : Γ ⊢[PRAAx] pw two e + pw two e ≐ pw two e * two)).eqTrans
    (pw_succ two e).eqSymm

private theorem pw_two_mul_two (e : PTm n) :
    Γ ⊢[PRAAx] two * pw two e ≐ pw two (succ e) :=
  (mul_comm two (pw two e)).eqTrans (pw_succ two e).eqSymm

private theorem mul_le_mul_both {a b c d : PTm n}
    (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] le (a * c) (b * d) :=
  Common.mul_le_mul h1 h2

private theorem add_le_add_both {a b c d : PTm n}
    (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] le (a + c) (b + d) :=
  Common.add_le_add h1 h2

-- ============================================================================
-- Section 1: Exact shell-parameter identities
-- ============================================================================

/-- `2 · X_k + 2 = 2^{E₀ + k}` for `E₀ ≥ 2`. -/
theorem two_mul_dyadicShellHalf_add_two {E₀ X Y k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] two * inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) + two ≐
      pw two (E₀ + k) := by
  have hpos_half : Γ ⊢[PRAAx] le one (pw two (pred (E₀ + k))) :=
    pw_one_le one_le_two_g (pred (E₀ + k))
  have hX_eq : Γ ⊢[PRAAx] monus (pw two (pred (E₀ + k))) one + one ≐
      pw two (pred (E₀ + k)) :=
    (add_comm _ one).eqTrans (eq_add_of_le hpos_half).eqSymm
  have h1 : Γ ⊢[PRAAx] two * monus (pw two (pred (E₀ + k))) one + two ≐
      two * pw two (pred (E₀ + k)) := by
    have hdist : Γ ⊢[PRAAx] two * (monus (pw two (pred (E₀ + k))) one + one) ≐
        two * monus (pw two (pred (E₀ + k))) one + two :=
      (mul_add two _ one).eqTrans (congrAdd (.eqRefl _) (Common.mul_one_right two))
    exact hdist.eqSymm.eqTrans (congrMul (.eqRefl two) hX_eq)
  have hpred : Γ ⊢[PRAAx] E₀ + k ≐ succ (pred (E₀ + k)) :=
    succ_pred_eq_g (le_trans (le_trans one_le_two_g hE₀) (le_add_right E₀ k))
  have h2 : Γ ⊢[PRAAx] two * pw two (pred (E₀ + k)) ≐ pw two (E₀ + k) :=
    (pw_two_mul_two (pred (E₀ + k))).eqTrans
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hpred.eqSymm)
  exact (congrAdd (congrMul (.eqRefl two) (dyadicShellHalf_at k E₀ X Y)) (.eqRefl two)).eqTrans
    (h1.eqTrans h2)

/-- Exact cancellation `4 · (X_k + 1) = M_k` for `E₀ ≥ 2`. -/
theorem four_mul_succ_dyadicShellHalf_eq_cap {E₀ X Y k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] (two * two) * succ (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y))) ≐
      inst2 dyadicShellCap k (pairT E₀ (pairT X Y)) := by
  let Xk := inst2 dyadicShellHalf k (pairT E₀ (pairT X Y))
  have htwo_s : Γ ⊢[PRAAx] two * succ Xk ≐ pw two (E₀ + k) := by
    have hdist : Γ ⊢[PRAAx] two * succ Xk ≐ two * Xk + two :=
      (congrMul (.eqRefl two) (succ_eq_add_one Xk)).eqTrans
        ((mul_add two Xk one).eqTrans (congrAdd (.eqRefl _) (Common.mul_one_right two)))
    exact hdist.eqTrans (two_mul_dyadicShellHalf_add_two hE₀)
  have hfour : Γ ⊢[PRAAx] (two * two) * succ Xk ≐ pw two (E₀ + succ k) :=
    (mul_assoc two two (succ Xk)).eqTrans
      ((congrMul (.eqRefl two) htwo_s).eqTrans
        ((pw_two_mul_two (E₀ + k)).eqTrans
          (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_succ E₀ k).eqSymm)))
  exact hfour.eqTrans (dyadicShellCap_at k E₀ X Y).eqSymm

-- ============================================================================
-- Section 2: Exact closed-form sums over dyadic shells
-- ============================================================================

/-- `∑_{k < S} M_k + 2^{E₀ + 1} = 2^{E₀ + S + 1}`. -/
theorem sum_dyadicShellCap_add_eq (E₀ X Y S : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF dyadicShellCap) S (pairT E₀ (pairT X Y)) + pw two (succ E₀) ≐
      pw two (E₀ + succ S) := by
  ipra_induct S using [subst_ap2, subst_pairT, pw, PTm.subst_add, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · exact (congrAdd (sum_zero dyadicShellCap (pairT E₀ (pairT X Y))) (.eqRefl _)).eqTrans
      ((zero_add _).eqTrans
        (Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
          ((add_succ E₀ zero).eqTrans (congrSucc (add_zero E₀))).eqSymm))
  · ipra_step [ih] using [subst_ap2, subst_pairT, pw, PTm.subst_add, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope k _ Δ shifting [E₀, X, Y]
    let z' := pairT E₀' (pairT X' Y')
    have hstep := sum_succ' (Γ := Δ) dyadicShellCap k z'
    have hcap := dyadicShellCap_at (Γ := Δ) k E₀' X' Y'
    have h1 : Δ ⊢[PRAAx] (ap2 (sumF dyadicShellCap) k z' + inst2 dyadicShellCap k z') +
        pw two (succ E₀') ≐ pw two (E₀' + succ k) + pw two (E₀' + succ k) :=
      ((by ipra_ring : Δ ⊢[PRAAx]
          (ap2 (sumF dyadicShellCap) k z' + inst2 dyadicShellCap k z') + pw two (succ E₀') ≐
          (ap2 (sumF dyadicShellCap) k z' + pw two (succ E₀')) + inst2 dyadicShellCap k z')).eqTrans
        (congrAdd ih hcap)
    have h2 : Δ ⊢[PRAAx] pw two (E₀' + succ k) + pw two (E₀' + succ k) ≐
        pw two (E₀' + succ (succ k)) :=
      (pw_two_add_self (E₀' + succ k)).eqTrans
        (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_succ E₀' (succ k)).eqSymm)
    exact (congrAdd hstep (.eqRefl _)).eqTrans (h1.eqTrans h2)

/-- `2 · ∑_{k < S} X_k + 2S + 2^{E₀} = 2^{E₀ + S}` for `E₀ ≥ 2`. -/
theorem two_mul_sum_dyadicShellHalf_add_eq {E₀ X Y : PTm n} (S : PTm n)
    (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] two * ap2 (sumF dyadicShellHalf) S (pairT E₀ (pairT X Y)) +
      two * S + pw two E₀ ≐ pw two (E₀ + S) := by
  have himp : Γ ⊢[PRAAx] le two E₀ ⟶
      (two * ap2 (sumF dyadicShellHalf) S (pairT E₀ (pairT X Y)) +
        two * S + pw two E₀ ≐ pw two (E₀ + S)) := by
    ipra_induct S using [subst_le, subst_ap2, subst_pairT, pw, PTm.subst_add, PTm.subst_mul,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two, one]
    · refine .impI ?_
      exact (congrAdd (congrAdd (congrMul (.eqRefl two) (sum_zero dyadicShellHalf _))
          (mul_zero two)) (.eqRefl _)).eqTrans
        ((by ipra_ring : (le two E₀ :: Γ) ⊢[PRAAx] two * zero + zero + pw two E₀ ≐ pw two E₀).eqTrans
          (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_zero E₀).eqSymm))
    · ipra_step [ih] using [subst_le, subst_ap2, subst_pairT, pw, PTm.subst_add, PTm.subst_mul,
        PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two, one]
      ipra_scope k _ Δ shifting [E₀, X, Y]
      refine .impI ?_
      let z' := pairT E₀' (pairT X' Y')
      have hstep := sum_succ' (Γ := (le two E₀') :: Δ) dyadicShellHalf k z'
      have hhalf := two_mul_dyadicShellHalf_add_two (Γ := (le two E₀') :: Δ)
        (E₀ := E₀') (X := X') (Y := Y') (k := k) Prf.hyp0
      have hih := ih.wk.impE Prf.hyp0
      have hts : (le two E₀') :: Δ ⊢[PRAAx] two * succ k ≐ two * k + two :=
        (congrMul (.eqRefl two) (succ_eq_add_one k)).eqTrans
          ((mul_add two k one).eqTrans (congrAdd (.eqRefl _) (Common.mul_one_right two)))
      have hrearr : (le two E₀') :: Δ ⊢[PRAAx]
          two * (ap2 (sumF dyadicShellHalf) k z' + inst2 dyadicShellHalf k z') +
            (two * k + two) + pw two E₀' ≐
          (two * ap2 (sumF dyadicShellHalf) k z' + two * k + pw two E₀') +
            (two * inst2 dyadicShellHalf k z' + two) := by ipra_ring
      have hsum : (le two E₀') :: Δ ⊢[PRAAx]
          (two * ap2 (sumF dyadicShellHalf) k z' + two * k + pw two E₀') +
            (two * inst2 dyadicShellHalf k z' + two) ≐
          pw two (E₀' + k) + pw two (E₀' + k) :=
        congrAdd hih hhalf
      have hpow : (le two E₀') :: Δ ⊢[PRAAx] pw two (E₀' + k) + pw two (E₀' + k) ≐
          pw two (E₀' + succ k) :=
        (pw_two_add_self (E₀' + k)).eqTrans
          (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_succ E₀' k).eqSymm)
      exact (congrAdd (congrAdd (congrMul (.eqRefl two) hstep) hts) (.eqRefl _)).eqTrans
        (hrearr.eqTrans (hsum.eqTrans hpow))
  exact himp.impE hE₀

/-- `2 · ∑_{k < S} E_k + S = S · (2 E₀ + S)`. -/
theorem two_mul_sum_dyadicShellExp_add_eq (E₀ X Y S : PTm n) :
    Γ ⊢[PRAAx] two * ap2 (sumF dyadicShellExp) S (pairT E₀ (pairT X Y)) + S ≐
      S * (two * E₀ + S) := by
  ipra_induct S using [subst_ap2, subst_pairT, PTm.subst_add, PTm.subst_mul,
    PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two, one]
  · exact (congrAdd (congrMul (.eqRefl two) (sum_zero dyadicShellExp _)) (.eqRefl zero)).eqTrans
      (by ipra_ring)
  · ipra_step [ih] using [subst_ap2, subst_pairT, PTm.subst_add, PTm.subst_mul,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two, one]
    ipra_scope k _ Δ shifting [E₀, X, Y]
    let z' := pairT E₀' (pairT X' Y')
    have hstep := sum_succ' (Γ := Δ) dyadicShellExp k z'
    have hexp := dyadicShellExp_at (Γ := Δ) k E₀' X' Y'
    have hsk := succ_eq_add_one (Γ := Δ) k
    have h1 : Δ ⊢[PRAAx]
        two * ap2 (sumF dyadicShellExp) (succ k) z' + succ k ≐
        (two * ap2 (sumF dyadicShellExp) k z' + k) + (two * (E₀' + k) + one) :=
      (congrAdd (congrMul (.eqRefl two) (hstep.eqTrans (congrAdd (.eqRefl _) hexp))) hsk).eqTrans
        (by ipra_ring)
    have h2 : Δ ⊢[PRAAx]
        k * (two * E₀' + k) + (two * (E₀' + k) + one) ≐
        succ k * (two * E₀' + succ k) :=
      (by ipra_ring : Δ ⊢[PRAAx] k * (two * E₀' + k) + (two * (E₀' + k) + one) ≐
          (k + one) * (two * E₀' + (k + one))).eqTrans
        (congrMul hsk.eqSymm (congrAdd (.eqRefl (two * E₀')) hsk.eqSymm))
    exact h1.eqTrans ((congrAdd ih (.eqRefl _)).eqTrans h2)

-- ============================================================================
-- Section 3: Regime A — Sub-cutoff shells (`2^{E₀ + S} ≤ X`)
-- ============================================================================

/-- On any shell `k < S` with `2^{E₀ + S} ≤ X`,
`E₀ · (Y ∸ X) · X_k ≤ dyadicShellGain(k)`. -/
theorem dyadicShellGain_subcutoff_lower {E₀ X Y S k : PTm n}
    (hx : Γ ⊢[PRAAx] le one X)
    (hSX : Γ ⊢[PRAAx] le (pw two (E₀ + S)) X)
    (hk : Γ ⊢[PRAAx] lt k S) :
    Γ ⊢[PRAAx] le
      (E₀ * monus Y X * inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)))
      (inst2 dyadicShellGain k (pairT E₀ (pairT X Y))) := by
  let z_g := pairT E₀ (pairT X Y)
  have hMX : Γ ⊢[PRAAx] le (inst2 dyadicShellCap k z_g) X :=
    le_congr (dyadicShellCap_at k E₀ X Y).eqSymm (.eqRefl X)
      (le_trans (pw_le_pw_exp one_le_two_g (add_le_add_left E₀ hk)) hSX)
  have hW : Γ ⊢[PRAAx] width X Y (inst2 dyadicShellCap k z_g) ≐ monus Y X :=
    width_eq_sub_of_le hx hMX
  have hE : Γ ⊢[PRAAx] le E₀ (inst2 dyadicShellExp k z_g) :=
    le_congr (.eqRefl E₀) (dyadicShellExp_at k E₀ X Y).eqSymm (le_add_right E₀ k)
  have hprod : Γ ⊢[PRAAx]
      le (E₀ * monus Y X * inst2 dyadicShellHalf k z_g)
         (inst2 dyadicShellHalf k z_g * inst2 dyadicShellExp k z_g *
           width X Y (inst2 dyadicShellCap k z_g)) :=
    le_congr
      (by ipra_ring : Γ ⊢[PRAAx] inst2 dyadicShellHalf k z_g * E₀ * monus Y X ≐
          E₀ * monus Y X * inst2 dyadicShellHalf k z_g)
      (congrMul (.eqRefl _) hW.eqSymm)
      (mul_le_mul_right (monus Y X) (mul_le_mul_left (inst2 dyadicShellHalf k z_g) hE))
  exact le_congr (.eqRefl _) (dyadicShellGain_at k E₀ X Y).eqSymm hprod

private theorem sum_gain_subcutoff_upto {E₀ X Y S : PTm n} (t : PTm n)
    (hx : Γ ⊢[PRAAx] le one X)
    (hSX : Γ ⊢[PRAAx] le (pw two (E₀ + S)) X)
    (htS : Γ ⊢[PRAAx] le t S) :
    Γ ⊢[PRAAx] le
      (E₀ * monus Y X * ap2 (sumF dyadicShellHalf) t (pairT E₀ (pairT X Y)))
      (ap2 (sumF dyadicShellGain) t (pairT E₀ (pairT X Y))) := by
  have himp : Γ ⊢[PRAAx] le one X ⟶ le (pw two (E₀ + S)) X ⟶ le t S ⟶
      le (E₀ * monus Y X * ap2 (sumF dyadicShellHalf) t (pairT E₀ (pairT X Y)))
         (ap2 (sumF dyadicShellGain) t (pairT E₀ (pairT X Y))) := by
    ipra_induct t using [subst_le, subst_ap2, subst_pairT, PTm.subst_mul,
      PTm.subst_monus, PTm.subst_add, pw, two, one]
    · refine .impI (.impI (.impI ?_))
      exact le_congr
        ((congrMul (.eqRefl _) (sum_zero dyadicShellHalf _)).eqTrans (mul_zero _)).eqSymm
        (sum_zero dyadicShellGain _).eqSymm
        (le_refl zero)
    · ipra_step [ih] using [subst_le, subst_ap2, subst_pairT, PTm.subst_mul,
        PTm.subst_monus, PTm.subst_add, pw, two, one]
      ipra_scope k _ Δ shifting [E₀, X, Y, S]
      refine .impI (.impI (.impI ?_))
      let Δ₀ := (le (succ k) S') :: (le (pw two (E₀' + S')) X') :: (le one X') :: Δ
      have hlt : Δ₀ ⊢[PRAAx] lt k S' := Prf.hyp0
      have hkS : Δ₀ ⊢[PRAAx] le k S' := le_trans (le_succ_self k) hlt
      have hih := ((ih.wk.wk.wk.impE Prf.hyp2).impE Prf.hyp1).impE hkS
      have hstep := dyadicShellGain_subcutoff_lower (E₀ := E₀') (X := X') (Y := Y') (S := S')
        (k := k) Prf.hyp2 Prf.hyp1 hlt
      have hsum := add_le_add_both hih hstep
      exact le_congr
        ((mul_add _ _ _).eqSymm.eqTrans
          (congrMul (.eqRefl _) (sum_succ' dyadicShellHalf k _).eqSymm))
        (sum_succ' dyadicShellGain k _).eqSymm
        hsum
  exact ((himp.impE hx).impE hSX).impE htS

/-- Closed-form sub-cutoff lower bound: for `1 ≤ X`, `2 ≤ E₀`, and `2^{E₀ + S} ≤ X`,
`E₀ · (Y ∸ X) · 2^{E₀ + S} ≤ 2 · sumGain(S) + E₀ · (Y ∸ X) · (2S + 2^{E₀})`. -/
theorem two_mul_dyadicShellGainSum_subcutoff_lower {E₀ X Y S : PTm n}
    (hx : Γ ⊢[PRAAx] le one X)
    (hE₀ : Γ ⊢[PRAAx] le two E₀)
    (hSX : Γ ⊢[PRAAx] le (pw two (E₀ + S)) X) :
    Γ ⊢[PRAAx] le (E₀ * monus Y X * pw two (E₀ + S))
      (two * ap2 (sumF dyadicShellGain) S (pairT E₀ (pairT X Y)) +
        E₀ * monus Y X * (two * S + pw two E₀)) := by
  let z_g := pairT E₀ (pairT X Y)
  let c := E₀ * monus Y X
  have hsum := sum_gain_subcutoff_upto (E₀ := E₀) (X := X) (Y := Y) (S := S) S hx hSX (le_refl S)
  have h2 := mul_le_mul_left two hsum
  have hadd := add_le_add_right (c * (two * S + pw two E₀)) h2
  have hlhs : Γ ⊢[PRAAx]
      two * (c * ap2 (sumF dyadicShellHalf) S z_g) + c * (two * S + pw two E₀) ≐
      c * pw two (E₀ + S) :=
    (by ipra_ring : Γ ⊢[PRAAx]
        two * (c * ap2 (sumF dyadicShellHalf) S z_g) + c * (two * S + pw two E₀) ≐
        c * (two * ap2 (sumF dyadicShellHalf) S z_g + two * S + pw two E₀)).eqTrans
      (congrMul (.eqRefl c) (two_mul_sum_dyadicShellHalf_add_eq S hE₀))
  exact le_congr hlhs (.eqRefl _) hadd

-- ============================================================================
-- Section 4: Regime B — In-window shells (`X ≤ 2^{E₀ + 1}` and `2^{E₀ + S} ≤ Y`)
-- ============================================================================

/-- Single-shell inverse-width cancellation from `4 · (X_k + 1) = M_k`:
for `1 ≤ X`, `2 ≤ E₀`, and `X ≤ M_k ≤ Y`,
`X · Y ≤ 4 · X_k · width X Y M_k + M_k · succ X + 4 · Y`. -/
theorem four_mul_dyadicShellHalf_mul_width_lower {E₀ X Y k : PTm n}
    (hx : Γ ⊢[PRAAx] le one X)
    (hE₀ : Γ ⊢[PRAAx] le two E₀)
    (hXM : Γ ⊢[PRAAx] le X (inst2 dyadicShellCap k (pairT E₀ (pairT X Y))))
    (hMY : Γ ⊢[PRAAx] le (inst2 dyadicShellCap k (pairT E₀ (pairT X Y))) Y) :
    Γ ⊢[PRAAx] le (X * Y)
      ((two * two) * inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
          width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y))) +
        inst2 dyadicShellCap k (pairT E₀ (pairT X Y)) * succ X +
        (two * two) * Y) := by
  let z_g := pairT E₀ (pairT X Y)
  let M := inst2 dyadicShellCap k z_g
  let Xk := inst2 dyadicShellHalf k z_g
  let W := width X Y M
  let Q := quo (X * Y) (maxT X M)
  have hmax : Γ ⊢[PRAAx] maxT X M ≐ M := maxT_eq_right hXM
  have hM_pos : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le (le_trans hx hXM)
  have hmax_pos : Γ ⊢[PRAAx] maxT X M ≐ succ (pred (maxT X M)) :=
    Common.pos_of_one_le (le_congr (.eqRefl one) hmax.eqSymm (le_trans hx hXM))
  have hXQ : Γ ⊢[PRAAx] le X Q :=
    Division.le_quo_of_mul_le hmax_pos
      (le_congr (congrMul hmax.eqSymm (.eqRefl X)) (mul_comm Y X) (mul_le_mul_right X hMY))
  have hQ_eq : Γ ⊢[PRAAx] Q ≐ W + X :=
    (eq_add_of_le hXQ).eqTrans (add_comm X W)
  have hlt_mul : Γ ⊢[PRAAx] le (X * Y) (M * succ Q) :=
    le_trans (le_succ_self (X * Y))
      (le_congr (.eqRefl _) (congrMul hmax (.eqRefl (succ Q)))
        (Division.lt_mul_succ_quo hmax_pos))
  have hsQ : Γ ⊢[PRAAx] succ Q ≐ W + succ X :=
    (congrSucc hQ_eq).eqTrans
      ((succ_eq_add_one (W + X)).eqTrans
        ((add_assoc W X one).eqTrans (congrAdd (.eqRefl W) (succ_eq_add_one X).eqSymm)))
  have hMW : Γ ⊢[PRAAx] M * W ≐ (two * two) * Xk * W + (two * two) * W := by
    have h4 := (four_mul_succ_dyadicShellHalf_eq_cap (E₀ := E₀) (X := X) (Y := Y) (k := k) hE₀).eqSymm
    have hdist : Γ ⊢[PRAAx] (two * two) * succ Xk ≐ (two * two) * Xk + (two * two) :=
      (congrMul (.eqRefl _) (succ_eq_add_one Xk)).eqTrans
        ((mul_add _ Xk one).eqTrans (congrAdd (.eqRefl _) (Common.mul_one_right _)))
    exact (congrMul (h4.eqTrans hdist) (.eqRefl W)).eqTrans (by ipra_ring)
  have hW_le : Γ ⊢[PRAAx] le W Y := width_le X Y M hx
  have hchain : Γ ⊢[PRAAx]
      le (M * succ Q) ((two * two) * Xk * W + M * succ X + (two * two) * Y) := by
    have heq : Γ ⊢[PRAAx] M * succ Q ≐ (two * two) * Xk * W + M * succ X + (two * two) * W :=
      (congrMul (.eqRefl M) hsQ).eqTrans
        ((mul_add M W (succ X)).eqTrans
          ((congrAdd hMW (.eqRefl _)).eqTrans (by ipra_ring)))
    exact le_congr heq.eqSymm (.eqRefl _)
      (add_le_add_left ((two * two) * Xk * W + M * succ X) (mul_le_mul_left (two * two) hW_le))
  exact le_trans hlt_mul hchain

/-- Weighted in-window single-shell bound for `k < S`. -/
theorem four_mul_dyadicShellGain_inwindow_lower {E₀ X Y S k : PTm n}
    (hx : Γ ⊢[PRAAx] le one X)
    (hE₀ : Γ ⊢[PRAAx] le two E₀)
    (hX0 : Γ ⊢[PRAAx] le X (pw two (succ E₀)))
    (hSY : Γ ⊢[PRAAx] le (pw two (E₀ + S)) Y)
    (hk : Γ ⊢[PRAAx] lt k S) :
    Γ ⊢[PRAAx] le (inst2 dyadicShellExp k (pairT E₀ (pairT X Y)) * (X * Y))
      ((two * two) * inst2 dyadicShellGain k (pairT E₀ (pairT X Y)) +
        (E₀ + S) * succ X * inst2 dyadicShellCap k (pairT E₀ (pairT X Y)) +
        (E₀ + S) * ((two * two) * Y)) := by
  let z_g := pairT E₀ (pairT X Y)
  have hE01_le : Γ ⊢[PRAAx] le (succ E₀) (E₀ + succ k) :=
    le_congr ((add_succ E₀ zero).eqTrans (congrSucc (add_zero E₀))) (.eqRefl _)
      (add_le_add_left E₀ (Common.one_le_succ k))
  have hXM : Γ ⊢[PRAAx] le X (inst2 dyadicShellCap k z_g) :=
    le_congr (.eqRefl X) (dyadicShellCap_at k E₀ X Y).eqSymm
      (le_trans hX0 (pw_le_pw_exp one_le_two_g hE01_le))
  have hMY : Γ ⊢[PRAAx] le (inst2 dyadicShellCap k z_g) Y :=
    le_congr (dyadicShellCap_at k E₀ X Y).eqSymm (.eqRefl Y)
      (le_trans (pw_le_pw_exp one_le_two_g (add_le_add_left E₀ hk)) hSY)
  have hbase := four_mul_dyadicShellHalf_mul_width_lower hx hE₀ hXM hMY
  have hEk_le : Γ ⊢[PRAAx] le (inst2 dyadicShellExp k z_g) (E₀ + S) :=
    le_congr (dyadicShellExp_at k E₀ X Y).eqSymm (.eqRefl _)
      (add_le_add_left E₀ (le_trans (le_succ_self k) hk))
  have hmul := mul_le_mul_left (inst2 dyadicShellExp k z_g) hbase
  have hrhs_eq : Γ ⊢[PRAAx]
      inst2 dyadicShellExp k z_g *
        ((two * two) * inst2 dyadicShellHalf k z_g * width X Y (inst2 dyadicShellCap k z_g) +
          inst2 dyadicShellCap k z_g * succ X + (two * two) * Y) ≐
      (two * two) * inst2 dyadicShellGain k z_g +
        inst2 dyadicShellExp k z_g * succ X * inst2 dyadicShellCap k z_g +
        inst2 dyadicShellExp k z_g * ((two * two) * Y) :=
    (congrMul (.eqRefl _) (.eqRefl _)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx]
          inst2 dyadicShellExp k z_g *
            ((two * two) * inst2 dyadicShellHalf k z_g * width X Y (inst2 dyadicShellCap k z_g) +
              inst2 dyadicShellCap k z_g * succ X + (two * two) * Y) ≐
          (two * two) * (inst2 dyadicShellHalf k z_g * inst2 dyadicShellExp k z_g *
            width X Y (inst2 dyadicShellCap k z_g)) +
            inst2 dyadicShellExp k z_g * succ X * inst2 dyadicShellCap k z_g +
            inst2 dyadicShellExp k z_g * ((two * two) * Y)).eqTrans
        (congrAdd (congrAdd (congrMul (.eqRefl _) (dyadicShellGain_at k E₀ X Y).eqSymm)
          (.eqRefl _)) (.eqRefl _)))
  have ht1 : Γ ⊢[PRAAx]
      le (inst2 dyadicShellExp k z_g * succ X * inst2 dyadicShellCap k z_g)
         ((E₀ + S) * succ X * inst2 dyadicShellCap k z_g) :=
    mul_le_mul_right _ (mul_le_mul_right (succ X) hEk_le)
  have ht2 : Γ ⊢[PRAAx]
      le (inst2 dyadicShellExp k z_g * ((two * two) * Y))
         ((E₀ + S) * ((two * two) * Y)) :=
    mul_le_mul_right ((two * two) * Y) hEk_le
  exact le_trans (le_congr (.eqRefl _) hrhs_eq hmul)
    (add_le_add_both (add_le_add_left _ ht1) ht2)

private theorem four_mul_sum_inwindow_upto {E₀ X Y S : PTm n} (t : PTm n)
    (hx : Γ ⊢[PRAAx] le one X)
    (hE₀ : Γ ⊢[PRAAx] le two E₀)
    (hX0 : Γ ⊢[PRAAx] le X (pw two (succ E₀)))
    (hSY : Γ ⊢[PRAAx] le (pw two (E₀ + S)) Y)
    (htS : Γ ⊢[PRAAx] le t S) :
    Γ ⊢[PRAAx] le
      (ap2 (sumF dyadicShellExp) t (pairT E₀ (pairT X Y)) * (X * Y))
      ((two * two) * ap2 (sumF dyadicShellGain) t (pairT E₀ (pairT X Y)) +
        (E₀ + S) * succ X * ap2 (sumF dyadicShellCap) t (pairT E₀ (pairT X Y)) +
        t * ((E₀ + S) * ((two * two) * Y))) := by
  have himp : Γ ⊢[PRAAx]
      le one X ⟶ le two E₀ ⟶ le X (pw two (succ E₀)) ⟶ le (pw two (E₀ + S)) Y ⟶ le t S ⟶
      le (ap2 (sumF dyadicShellExp) t (pairT E₀ (pairT X Y)) * (X * Y))
         ((two * two) * ap2 (sumF dyadicShellGain) t (pairT E₀ (pairT X Y)) +
           (E₀ + S) * succ X * ap2 (sumF dyadicShellCap) t (pairT E₀ (pairT X Y)) +
           t * ((E₀ + S) * ((two * two) * Y))) := by
    ipra_induct t using [subst_le, subst_ap2, subst_pairT,
      PTm.subst_add, PTm.subst_mul, PTm.subst_succ, pw, two, one]
    · refine .impI (.impI (.impI (.impI (.impI ?_))))
      exact le_congr
        ((congrMul (sum_zero dyadicShellExp _) (.eqRefl _)).eqTrans (zero_mul _)).eqSymm
        (.eqRefl _) (zero_le _)
    · ipra_step [ih] using [subst_le, subst_ap2, subst_pairT,
        PTm.subst_add, PTm.subst_mul, PTm.subst_succ, pw, two, one]
      ipra_scope k _ Δ shifting [E₀, X, Y, S]
      refine .impI (.impI (.impI (.impI (.impI ?_))))
      let Δ₀ := (le (succ k) S') :: (le (pw two (E₀' + S')) Y') ::
        (le X' (pw two (succ E₀'))) :: (le two E₀') :: (le one X') :: Δ
      have hlt : Δ₀ ⊢[PRAAx] lt k S' := Prf.hyp0
      have hkS : Δ₀ ⊢[PRAAx] le k S' := le_trans (le_succ_self k) hlt
      have h4 : Δ₀ ⊢[PRAAx] le one X' := .hyp (by simp [Δ₀])
      have hih := ((((ih.wk.wk.wk.wk.wk.impE h4).impE Prf.hyp3).impE Prf.hyp2).impE
        Prf.hyp1).impE hkS
      have hstep := four_mul_dyadicShellGain_inwindow_lower
        h4 Prf.hyp3 Prf.hyp2 Prf.hyp1 hlt
      have hsum := add_le_add_both hih hstep
      have hsk := succ_eq_add_one (Γ := Δ₀) k
      have hlhs : Δ₀ ⊢[PRAAx]
          ap2 (sumF dyadicShellExp) k (pairT E₀' (pairT X' Y')) * (X' * Y') +
            inst2 dyadicShellExp k (pairT E₀' (pairT X' Y')) * (X' * Y') ≐
          ap2 (sumF dyadicShellExp) (succ k) (pairT E₀' (pairT X' Y')) * (X' * Y') :=
        (add_mul _ _ _).eqSymm.eqTrans (congrMul (sum_succ' dyadicShellExp k _).eqSymm (.eqRefl _))
      have hrhs : Δ₀ ⊢[PRAAx]
          ((two * two) * ap2 (sumF dyadicShellGain) k (pairT E₀' (pairT X' Y')) +
              (E₀' + S') * succ X' * ap2 (sumF dyadicShellCap) k (pairT E₀' (pairT X' Y')) +
              k * ((E₀' + S') * ((two * two) * Y'))) +
            ((two * two) * inst2 dyadicShellGain k (pairT E₀' (pairT X' Y')) +
              (E₀' + S') * succ X' * inst2 dyadicShellCap k (pairT E₀' (pairT X' Y')) +
              (E₀' + S') * ((two * two) * Y')) ≐
          (two * two) * ap2 (sumF dyadicShellGain) (succ k) (pairT E₀' (pairT X' Y')) +
            (E₀' + S') * succ X' * ap2 (sumF dyadicShellCap) (succ k) (pairT E₀' (pairT X' Y')) +
            succ k * ((E₀' + S') * ((two * two) * Y')) :=
        (by ipra_ring : Δ₀ ⊢[PRAAx]
            ((two * two) * ap2 (sumF dyadicShellGain) k (pairT E₀' (pairT X' Y')) +
                (E₀' + S') * succ X' * ap2 (sumF dyadicShellCap) k (pairT E₀' (pairT X' Y')) +
                k * ((E₀' + S') * ((two * two) * Y'))) +
              ((two * two) * inst2 dyadicShellGain k (pairT E₀' (pairT X' Y')) +
                (E₀' + S') * succ X' * inst2 dyadicShellCap k (pairT E₀' (pairT X' Y')) +
                (E₀' + S') * ((two * two) * Y')) ≐
            (two * two) * (ap2 (sumF dyadicShellGain) k (pairT E₀' (pairT X' Y')) +
                inst2 dyadicShellGain k (pairT E₀' (pairT X' Y'))) +
              (E₀' + S') * succ X' * (ap2 (sumF dyadicShellCap) k (pairT E₀' (pairT X' Y')) +
                inst2 dyadicShellCap k (pairT E₀' (pairT X' Y'))) +
              (k + one) * ((E₀' + S') * ((two * two) * Y'))).eqTrans
          (congrAdd (congrAdd (congrMul (.eqRefl _) (sum_succ' dyadicShellGain k _).eqSymm)
            (congrMul (.eqRefl _) (sum_succ' dyadicShellCap k _).eqSymm))
            (congrMul hsk.eqSymm (.eqRefl _)))
      exact le_congr hlhs hrhs hsum
  exact ((((himp.impE hx).impE hE₀).impE hX0).impE hSY).impE htS

/-- Closed-form in-window lower bound: for `1 ≤ X`, `2 ≤ E₀`, `X ≤ 2^{E₀ + 1}`,
and `2^{E₀ + S} ≤ Y`,
`S·(2E₀+S)·(XY) ≤ 8·sumGain(S) + S·(XY) + 2(E₀+S)(X+1)·2^{E₀+S+1} + 2S(E₀+S)(4Y)`. -/
theorem eight_mul_dyadicShellGainSum_inwindow_lower {E₀ X Y S : PTm n}
    (hx : Γ ⊢[PRAAx] le one X)
    (hE₀ : Γ ⊢[PRAAx] le two E₀)
    (hX0 : Γ ⊢[PRAAx] le X (pw two (succ E₀)))
    (hSY : Γ ⊢[PRAAx] le (pw two (E₀ + S)) Y) :
    Γ ⊢[PRAAx] le (S * (two * E₀ + S) * (X * Y))
      ((two * (two * two)) * ap2 (sumF dyadicShellGain) S (pairT E₀ (pairT X Y)) +
        S * (X * Y) +
        two * (E₀ + S) * succ X * pw two (E₀ + succ S) +
        two * S * (E₀ + S) * ((two * two) * Y)) := by
  let z_g := pairT E₀ (pairT X Y)
  have hsum := four_mul_sum_inwindow_upto (E₀ := E₀) (X := X) (Y := Y) (S := S) S
    hx hE₀ hX0 hSY (le_refl S)
  have h2 := add_le_add_right (S * (X * Y)) (mul_le_mul_left two hsum)
  have hlhs : Γ ⊢[PRAAx]
      two * (ap2 (sumF dyadicShellExp) S z_g * (X * Y)) + S * (X * Y) ≐
      S * (two * E₀ + S) * (X * Y) :=
    (by ipra_ring : Γ ⊢[PRAAx]
        two * (ap2 (sumF dyadicShellExp) S z_g * (X * Y)) + S * (X * Y) ≐
        (two * ap2 (sumF dyadicShellExp) S z_g + S) * (X * Y)).eqTrans
      (congrMul (two_mul_sum_dyadicShellExp_add_eq E₀ X Y S) (.eqRefl (X * Y)))
  have hcap_le : Γ ⊢[PRAAx] le (ap2 (sumF dyadicShellCap) S z_g) (pw two (E₀ + succ S)) :=
    le_congr (.eqRefl _) (sum_dyadicShellCap_add_eq E₀ X Y S)
      (le_add_right (ap2 (sumF dyadicShellCap) S z_g) (pw two (succ E₀)))
  have hrhs_eq : Γ ⊢[PRAAx]
      two * ((two * two) * ap2 (sumF dyadicShellGain) S z_g +
          (E₀ + S) * succ X * ap2 (sumF dyadicShellCap) S z_g +
          S * ((E₀ + S) * ((two * two) * Y))) + S * (X * Y) ≐
      (two * (two * two)) * ap2 (sumF dyadicShellGain) S z_g + S * (X * Y) +
        two * (E₀ + S) * succ X * ap2 (sumF dyadicShellCap) S z_g +
        two * S * (E₀ + S) * ((two * two) * Y) := by ipra_ring
  have hstep := le_congr hlhs hrhs_eq h2
  exact le_trans hstep
    (add_le_add_right (two * S * (E₀ + S) * ((two * two) * Y))
      (add_le_add_left ((two * (two * two)) * ap2 (sumF dyadicShellGain) S z_g + S * (X * Y))
        (mul_le_mul_left (two * (E₀ + S) * succ X) hcap_le)))

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
