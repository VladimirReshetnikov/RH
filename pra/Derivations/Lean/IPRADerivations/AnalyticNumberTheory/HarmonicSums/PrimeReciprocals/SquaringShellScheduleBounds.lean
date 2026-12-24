import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.WeightedWindowScheduleCriteria

/-! # Geometric-exponent (squaring / ratio-`R`) shell schedule bounds

Instantiates `ScheduleWindowReciprocalBounds` and `WeightedWindowScheduleCriteria`
on the geometric-exponent Euler-slot schedule `two + u(k) = 2^{E₀ · R^k}`
(so `u(k) = 2^{E₀ · R^k} ∸ 2`) for `E₀ ≥ 2` and `R ≥ 2`.

Across each shell `[u(k), u(k + 1))`:
- the dyadic exponent scales by `R`: `E_{k+1} = R · E_k`,
- the base cutoff is raised to the `R`-th power: `2 + u(k + 1) = (2 + u(k))^R`
  (squaring for `R = 2`), so Mertens-type ratio doubling `2 · C · L₀ ≤ L₁` can
  be satisfied uniformly across every shell,
- all geometric side conditions (`1 ≤ X_k`, `2 X_k ≤ u(k) + 1`, `2^{E_k} ≤ 2 + u(k)`,
  `2 + u(k + 1) ≤ M_k + 1`) discharge unconditionally from `E₀ ≥ 2` and `R ≥ 2`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open ReciprocalWindow
  (width layer layerInput remaining product_layers
   projectedProduct primeOnlyProfile windowProfile
   weightedPrimeBase weighted_prime_product_layers weighted_prime_le_window)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT le_maxT_l le_maxT_r maxT_le)
open WeightedSelection (base denominator weight selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Concrete geometric-exponent schedule definitions
-- ============================================================================

/-- Slot index schedule `u(k) = 2^{E₀ · R^k} ∸ 2` at `(k, pairT E₀ R)`. -/
def geomEulerSchedule : PTm 2 :=
  monus (pw two (fstT (var 1) * pw (sndT (var 1)) (var 0))) two

/-- Dyadic exponent `E_k = E₀ · R^k` at `(k, pairT (pairT E₀ R) (pairT X Y))`. -/
def geomShellExp : PTm 2 :=
  fstT (fstT (var 1)) * pw (sndT (fstT (var 1))) (var 0)

/-- Half-shell base floor `X_k = 2^{E_k ∸ 1} ∸ 1` at `(k, pairT (pairT E₀ R) (pairT X Y))`. -/
def geomShellHalf : PTm 2 :=
  monus (pw two (pred geomShellExp)) one

/-- Shell upper cutoff `M_k = 2^{E₀ · R^{k+1}}` at `(k, pairT (pairT E₀ R) (pairT X Y))`. -/
def geomShellCap : PTm 2 :=
  pw two (fstT (fstT (var 1)) * pw (sndT (fstT (var 1))) (succ (var 0)))

/-- Per-shell dyadic gain `X_k · E_k · width X Y M_k` at `(k, pairT (pairT E₀ R) (pairT X Y))`. -/
def geomShellGain : PTm 2 :=
  geomShellHalf * geomShellExp *
    width (fstT (sndT (var 1))) (sndT (sndT (var 1))) geomShellCap

/-- Total dyadic gain accumulated over geometric shells `k = 0, …, S ∸ 1`. -/
def geomShellGainSum (X Y E₀ R S : PTm 1) : PTm 1 :=
  ap2 (sumF geomShellGain) S (pairT (pairT E₀ R) (pairT X Y))

-- ============================================================================
-- Section 2: Helpers and evaluation lemmas
-- ============================================================================

private theorem one_le_two_s : Γ ⊢[PRAAx] le one two := le_succ_self one

private theorem two_eq_one_add_one_s : Γ ⊢[PRAAx] two ≐ one + one :=
  ((add_succ one zero).eqTrans (congrSucc (add_zero one))).eqSymm

private theorem succ_pred_eq_s {t : PTm n} (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] t ≐ succ (pred t) := by
  have h1 : Γ ⊢[PRAAx] t ≐ succ (monus t one) :=
    (eq_add_of_le ht).eqTrans
      ((add_comm one (monus t one)).eqTrans (succ_eq_add_one (monus t one)).eqSymm)
  have h2 : Γ ⊢[PRAAx] pred t ≐ monus t one :=
    (congrPred h1).eqTrans (pred_succ (monus t one))
  exact h1.eqTrans (congrSucc h2.eqSymm)

private theorem congrMaxT_s {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a')
    (hb : Γ ⊢[PRAAx] b ≐ b') : Γ ⊢[PRAAx] maxT a b ≐ maxT a' b' :=
  le_antisymm
    (maxT_le (le_congr ha.eqSymm (.eqRefl _) (le_maxT_l a' b'))
      (le_congr hb.eqSymm (.eqRefl _) (le_maxT_r a' b')))
    (maxT_le (le_congr ha (.eqRefl _) (le_maxT_l a b))
      (le_congr hb (.eqRefl _) (le_maxT_r a b)))

private theorem congrWidth_s {X X' Y Y' M M' : PTm n}
    (hX : Γ ⊢[PRAAx] X ≐ X') (hY : Γ ⊢[PRAAx] Y ≐ Y') (hM : Γ ⊢[PRAAx] M ≐ M') :
    Γ ⊢[PRAAx] width X Y M ≐ width X' Y' M' := by
  unfold width
  exact congrMonus (congrAp2 quoF (congrMul hX hY) (congrMaxT_s hX hM)) hX

private theorem pw_two_ge_two_s {t : PTm n} (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] le two (pw two t) := by
  have heq : Γ ⊢[PRAAx] t ≐ succ (pred t) := succ_pred_eq_s ht
  have hpow : Γ ⊢[PRAAx] pw two t ≐ two * pw two (pred t) :=
    ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) heq).eqTrans (pw_succ two (pred t))).eqTrans
      (mul_comm (pw two (pred t)) two)
  exact le_congr (Common.mul_one_right two) hpow.eqSymm
    (mul_le_mul_left two (pw_one_le one_le_two_s (pred t)))

private theorem two_le_geom_exp {E₀ R k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] le two (E₀ * pw R k) :=
  le_congr (Common.mul_one_right two) (.eqRefl _)
    (Common.mul_le_mul hE₀ (pw_one_le (le_trans one_le_two_s hR) k))

private theorem one_le_pred_geom {E₀ R k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] le one (pred (E₀ * pw R k)) := by
  have h2 := two_le_geom_exp (k := k) hE₀ hR
  have hadd : Γ ⊢[PRAAx] le (one + one) (pred (E₀ * pw R k) + one) :=
    le_congr two_eq_one_add_one_s
      ((succ_pred_eq_s (le_trans one_le_two_s h2)).eqTrans (succ_eq_add_one _)) h2
  exact le_of_add_le_add_right hadd

private theorem two_mul_pw_two_pred_geom {E₀ R k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] two * pw two (pred (E₀ * pw R k)) ≐ pw two (E₀ * pw R k) := by
  have h1 := le_trans one_le_two_s (two_le_geom_exp (k := k) hE₀ hR)
  exact (mul_comm two (pw two (pred (E₀ * pw R k)))).eqTrans
    ((pw_succ two (pred (E₀ * pw R k))).eqSymm.eqTrans
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (succ_pred_eq_s h1).eqSymm))

private theorem geom_unpack (E₀ R X Y : PTm n) :
    (Γ ⊢[PRAAx] fstT (fstT (pairT (pairT E₀ R) (pairT X Y))) ≐ E₀) ∧
    (Γ ⊢[PRAAx] sndT (fstT (pairT (pairT E₀ R) (pairT X Y))) ≐ R) ∧
    (Γ ⊢[PRAAx] fstT (sndT (pairT (pairT E₀ R) (pairT X Y))) ≐ X) ∧
    (Γ ⊢[PRAAx] sndT (sndT (pairT (pairT E₀ R) (pairT X Y))) ≐ Y) :=
  ⟨(congrFst (fst_pair (pairT E₀ R) (pairT X Y))).eqTrans (fst_pair E₀ R),
   (congrSnd (fst_pair (pairT E₀ R) (pairT X Y))).eqTrans (snd_pair E₀ R),
   (congrFst (snd_pair (pairT E₀ R) (pairT X Y))).eqTrans (fst_pair X Y),
   (congrSnd (snd_pair (pairT E₀ R) (pairT X Y))).eqTrans (snd_pair X Y)⟩

theorem geomEulerSchedule_at (k E₀ R : PTm n) :
    Γ ⊢[PRAAx] inst2 geomEulerSchedule k (pairT E₀ R) ≐ monus (pw two (E₀ * pw R k)) two := by
  simp only [geomEulerSchedule, inst2, pw, PTm.subst_monus, subst_ap2, PTm.subst_mul,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact congrMonus
    (Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
      (congrMul (fst_pair E₀ R)
        (Combinatorics.BinomialTheorem.congrPw (snd_pair E₀ R) (.eqRefl k))))
    (.eqRefl two)

theorem geomShellExp_at (k E₀ R X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 geomShellExp k (pairT (pairT E₀ R) (pairT X Y)) ≐ E₀ * pw R k := by
  obtain ⟨hE, hR, _, _⟩ := geom_unpack (Γ := Γ) E₀ R X Y
  simp only [geomShellExp, inst2, pw, subst_ap2, PTm.subst_mul, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul hE (Combinatorics.BinomialTheorem.congrPw hR (.eqRefl k))

theorem geomShellHalf_at (k E₀ R X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y)) ≐
      monus (pw two (pred (E₀ * pw R k))) one := by
  have he := geomShellExp_at (Γ := Γ) k E₀ R X Y
  simp only [geomShellHalf, inst2, pw, PTm.subst_monus, subst_ap2, PTm.subst_pred,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact congrMonus
    (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (congrPred he))
    (.eqRefl one)

theorem geomShellCap_at (k E₀ R X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 geomShellCap k (pairT (pairT E₀ R) (pairT X Y)) ≐
      pw two (E₀ * pw R (succ k)) := by
  obtain ⟨hE, hR, _, _⟩ := geom_unpack (Γ := Γ) E₀ R X Y
  simp only [geomShellCap, inst2, pw, subst_ap2, PTm.subst_mul, subst_fstT, subst_sndT,
    PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_zero]
  exact Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
    (congrMul hE (Combinatorics.BinomialTheorem.congrPw hR (.eqRefl (succ k))))

theorem geomShellGain_at (k E₀ R X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 geomShellGain k (pairT (pairT E₀ R) (pairT X Y)) ≐
      inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y)) *
      inst2 geomShellExp k (pairT (pairT E₀ R) (pairT X Y)) *
      width X Y (inst2 geomShellCap k (pairT (pairT E₀ R) (pairT X Y))) := by
  obtain ⟨_, _, hX, hY⟩ := geom_unpack (Γ := Γ) E₀ R X Y
  simp only [geomShellGain, inst2, PTm.subst_mul, ReciprocalWindow.subst_width,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (.eqRefl _) (congrWidth_s hX hY (.eqRefl _))

-- ============================================================================
-- Section 3: Unconditional geometric side conditions for `E₀ ≥ 2, R ≥ 2`
-- ============================================================================

/-- Exact slot-index identity `2 + u(k) = 2^{E₀ · R^k}` for `E₀ ≥ 2, R ≥ 2`. -/
theorem two_add_geomEulerSchedule {E₀ R k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] two + inst2 geomEulerSchedule k (pairT E₀ R) ≐ pw two (E₀ * pw R k) :=
  (congrAdd (.eqRefl two) (geomEulerSchedule_at k E₀ R)).eqTrans
    ((eq_add_of_le (pw_two_ge_two_s (le_trans one_le_two_s (two_le_geom_exp hE₀ hR)))).eqSymm)

/-- Exact exponent-scaling identity `R · E_k = E_{k+1}`. -/
theorem geomShell_exp_ratio (E₀ R X Y k : PTm n) :
    Γ ⊢[PRAAx] R * inst2 geomShellExp k (pairT (pairT E₀ R) (pairT X Y)) ≐
      inst2 geomShellExp (succ k) (pairT (pairT E₀ R) (pairT X Y)) :=
  (congrMul (.eqRefl R) (geomShellExp_at k E₀ R X Y)).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] R * (E₀ * pw R k) ≐ E₀ * (pw R k * R)).eqTrans
      ((congrMul (.eqRefl E₀) (pw_succ R k).eqSymm).eqTrans
        (geomShellExp_at (succ k) E₀ R X Y).eqSymm))

/-- Exact power-law transition `(2 + u(k))^R = 2 + u(k + 1)` (squaring for `R = 2`). -/
theorem geomShell_base_pow {E₀ R k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] pw (two + inst2 geomEulerSchedule k (pairT E₀ R)) R ≐
      two + inst2 geomEulerSchedule (succ k) (pairT E₀ R) := by
  have h1 := Combinatorics.BinomialTheorem.congrPw
    (two_add_geomEulerSchedule (k := k) hE₀ hR) (.eqRefl R)
  have h2 : Γ ⊢[PRAAx] pw (pw two (E₀ * pw R k)) R ≐ pw two (E₀ * pw R k * R) := by ipra_pow_eq
  have h3 : Γ ⊢[PRAAx] E₀ * pw R k * R ≐ E₀ * pw R (succ k) :=
    (mul_assoc E₀ (pw R k) R).eqTrans (congrMul (.eqRefl E₀) (pw_succ R k).eqSymm)
  exact h1.eqTrans (h2.eqTrans
    ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) h3).eqTrans
      (two_add_geomEulerSchedule hE₀ hR).eqSymm))

/-- The geometric-exponent Euler schedule is step-monotone for `E₀ ≥ 2, R ≥ 2`. -/
theorem geomEulerSchedule_mono {E₀ R k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] le (inst2 geomEulerSchedule k (pairT E₀ R))
      (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) := by
  have hR1 : Γ ⊢[PRAAx] le one R := le_trans one_le_two_s hR
  have hexp : Γ ⊢[PRAAx] le (E₀ * pw R k) (E₀ * pw R (succ k)) :=
    mul_le_mul_left E₀ (le_congr (Common.mul_one_right (pw R k)) (pw_succ R k).eqSymm
      (mul_le_mul_left (pw R k) hR1))
  have hpow := pw_le_pw_exp one_le_two_s hexp
  have hadd := le_congr (two_add_geomEulerSchedule hE₀ hR).eqSymm
    (two_add_geomEulerSchedule hE₀ hR).eqSymm hpow
  exact le_of_add_le_add_right (le_congr (add_comm two _) (add_comm two _) hadd)

/-- `1 ≤ X_k` for every `k` when `E₀ ≥ 2, R ≥ 2`. -/
theorem geomShellHalf_pos {E₀ R X Y k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] le one (inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y))) := by
  have hge2 := pw_two_ge_two_s (one_le_pred_geom (k := k) hE₀ hR)
  have h1 : Γ ⊢[PRAAx] le (one + one) (monus (pw two (pred (E₀ * pw R k))) one + one) :=
    le_congr two_eq_one_add_one_s
      ((eq_add_of_le (le_trans one_le_two_s hge2)).eqTrans (add_comm one _)) hge2
  exact le_congr (.eqRefl one) (geomShellHalf_at k E₀ R X Y).eqSymm (le_of_add_le_add_right h1)

/-- `2 · X_k ≤ succ (u(k))` for every `k` when `E₀ ≥ 2, R ≥ 2`. -/
theorem geomShell_large_base {E₀ R X Y k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] le (two * inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y)))
      (succ (inst2 geomEulerSchedule k (pairT E₀ R))) := by
  have hpos_half : Γ ⊢[PRAAx] le one (pw two (pred (E₀ * pw R k))) :=
    pw_one_le one_le_two_s (pred (E₀ * pw R k))
  have hX_eq : Γ ⊢[PRAAx] monus (pw two (pred (E₀ * pw R k))) one + one ≐
      pw two (pred (E₀ * pw R k)) :=
    (add_comm _ one).eqTrans (eq_add_of_le hpos_half).eqSymm
  have h2X_add : Γ ⊢[PRAAx] two * monus (pw two (pred (E₀ * pw R k))) one + two ≐
      two + inst2 geomEulerSchedule k (pairT E₀ R) := by
    have hdist : Γ ⊢[PRAAx] two * (monus (pw two (pred (E₀ * pw R k))) one + one) ≐
        two * monus (pw two (pred (E₀ * pw R k))) one + two :=
      (mul_add two _ one).eqTrans (congrAdd (.eqRefl _) (Common.mul_one_right two))
    exact hdist.eqSymm.eqTrans
      ((congrMul (.eqRefl two) hX_eq).eqTrans
        ((two_mul_pw_two_pred_geom hE₀ hR).eqTrans
          (two_add_geomEulerSchedule hE₀ hR).eqSymm))
  have h2X_eq := add_left_cancel ((add_comm two _).eqTrans h2X_add)
  exact le_congr (congrMul (.eqRefl two) (geomShellHalf_at k E₀ R X Y).eqSymm) (.eqRefl _)
    (le_congr h2X_eq.eqSymm (.eqRefl _) (le_succ_self (inst2 geomEulerSchedule k (pairT E₀ R))))

/-- `2^{E_k} ≤ 2 + u(k)` (equality) for every `k` when `E₀ ≥ 2, R ≥ 2`. -/
theorem geomShell_dyadic_floor {E₀ R X Y k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] le (pw two (inst2 geomShellExp k (pairT (pairT E₀ R) (pairT X Y))))
      (two + inst2 geomEulerSchedule k (pairT E₀ R)) :=
  le_congr (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (geomShellExp_at k E₀ R X Y).eqSymm)
    (two_add_geomEulerSchedule hE₀ hR).eqSymm (le_refl _)

/-- `2 + u(k + 1) ≤ succ M_k` for every `k` when `E₀ ≥ 2, R ≥ 2`. -/
theorem geomShell_cap_fit {E₀ R X Y k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] le (two + inst2 geomEulerSchedule (succ k) (pairT E₀ R))
      (succ (inst2 geomShellCap k (pairT (pairT E₀ R) (pairT X Y)))) :=
  le_congr (two_add_geomEulerSchedule hE₀ hR).eqSymm
    (congrSucc (geomShellCap_at k E₀ R X Y).eqSymm)
    (le_succ_self (pw two (E₀ * pw R (succ k))))

-- ============================================================================
-- Section 4: End-to-end geometric-exponent schedule bounds
-- ============================================================================

/-- **Geometric-exponent shell doubling bound into `remaining`**. -/
theorem geomShell_doubling_le_remaining_exact {D : PRAModel} {x : D.V}
    (G B : PTm 2) {X Y E₀ R S z w m : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x)
    (hSY : le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y)) *
            inst2 geomShellExp k (pairT (pairT E₀ R) (pairT X Y))))
        (pw (windowSelectedProduct natEulerTable G
            (inst2 geomEulerSchedule k (pairT E₀ R))
            (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z)
          (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ R)) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ R S)) (remaining B X Y X w) ∈ theory D x := by
  refine natEuler_schedule_doubling_le_remaining_exact
    G B geomEulerSchedule geomShellCap geomShellHalf geomShellExp geomShellGain
    (X := X) (Y := Y) (S := S) (z_u := pairT E₀ R)
    (z_g := pairT (pairT E₀ R) (pairT X Y)) (z := z) (w := w) (m := m)
    hx ?_ ?_ ?_ ?_ hdoub hB_pos hB_sel
  · intro k _; ipra_derive [hE₀, hR]; exact geomEulerSchedule_mono hE₀ hR
  · ipra_derive [hE₀, hR, hSY]
    exact le_congr (two_add_geomEulerSchedule hE₀ hR).eqSymm (.eqRefl _) hSY
  · intro k _; ipra_derive [hE₀, hR]; exact geomShell_cap_fit hE₀ hR
  · intro k _; ipra_derive []; exact geomShellGain_at k E₀ R X Y

/-- **End-to-end complementary Euler geometric-shell bound into `remaining`**. -/
theorem geomShell_of_complementary_euler_le_remaining_exact {D : PRAModel} {x : D.V}
    (H Sel G B L₀ L₁ A₀ A₁ B₀ B₁ : PTm 2)
    {X Y E₀ R S z_c z w m : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x)
    (hSY : le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x)
    (hL₀ : ∀ k, lt k S ∈ theory D x → le one (inst2 L₀ k z_c) ∈ theory D x)
    (hL₁ : ∀ k, lt k S ∈ theory D x → le one (inst2 L₁ k z_c) ∈ theory D x)
    (hC_pos : ∀ k, lt k S ∈ theory D x →
      le one (inst2 A₁ k z_c * inst2 A₁ k z_c * inst2 B₀ k z_c * inst2 B₀ k z_c *
        inst2 A₀ k z_c * inst2 B₁ k z_c * inst2 L₀ k z_c) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (two * (inst2 A₁ k z_c * inst2 A₁ k z_c * inst2 B₀ k z_c * inst2 B₀ k z_c *
          inst2 A₀ k z_c * inst2 B₁ k z_c * inst2 L₀ k z_c))
        (inst2 L₁ k z_c) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ R)) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H₁ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₁ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z) m)
        (inst2 A₁ k z_c *
          pw (weight natEulerTable H (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z) m)
        ∈ theory D x)
    (up_H₀ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 geomEulerSchedule k (pairT E₀ R)) z) m)
        (inst2 B₀ k z_c * inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z) m)
        ∈ theory D x)
    (up_S₁ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable Sel (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z) (two * m))
        (inst2 B₁ k z_c * inst2 L₁ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z) (two * m))
        ∈ theory D x)
    (low_S₀ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z) (two * m))
        (inst2 A₀ k z_c *
          pw (weight natEulerTable Sel (inst2 geomEulerSchedule k (pairT E₀ R)) z) (two * m))
        ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ R)) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ R S)) (remaining B X Y X w) ∈ theory D x := by
  refine geomShell_doubling_le_remaining_exact G B hx hE₀ hR hSY ?_ hB_pos hB_sel
  intro k hk
  have hcut : le (inst2 geomEulerSchedule k (pairT E₀ R))
      (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) ∈ theory D x := by
    ipra_derive [hE₀, hR]; exact geomEulerSchedule_mono hE₀ hR
  have hX₀ : le one (inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y))) ∈ theory D x := by
    ipra_derive [hE₀, hR]; exact geomShellHalf_pos hE₀ hR
  have h_large : le (two * inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y)))
      (succ (inst2 geomEulerSchedule k (pairT E₀ R))) ∈ theory D x := by
    ipra_derive [hE₀, hR]; exact geomShell_large_base hE₀ hR
  have h_dyadic : le (pw two (inst2 geomShellExp k (pairT (pairT E₀ R) (pairT X Y))))
      (two + inst2 geomEulerSchedule k (pairT E₀ R)) ∈ theory D x := by
    ipra_derive [hE₀, hR]; exact geomShell_dyadic_floor hE₀ hR
  exact complementary_window_doubling_product_lower natEulerTable hcut hX₀
    (hL₀ k hk) (hL₁ k hk) (hC_pos k hk) (hdoub k hk)
    (fun i _ hge => by ipra_derive [h_large, hge]; exact large_base_natEuler_of_le h_large hge)
    (fun i _ hge => by ipra_derive [h_dyadic, hge]; exact dyadic_floor_natEuler_of_le h_dyadic hge)
    (cover k hk) (low_H₁ k hk) (up_H₀ k hk) (up_S₁ k hk) (low_S₀ k hk)

/-- **End-to-end complementary Euler geometric-shell bound into `projectedProduct w_prog primeOnlyProfile`**. -/
theorem geomShell_of_complementary_euler_le_projected_prime_exact {D : PRAModel} {x : D.V}
    (w_prog H Sel G L₀ L₁ A₀ A₁ B₀ B₁ : PTm 2)
    {X Y E₀ R S z_c z_sel z_w m_deg : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x)
    (hSY : le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x)
    (hL₀ : ∀ k, lt k S ∈ theory D x → le one (inst2 L₀ k z_c) ∈ theory D x)
    (hL₁ : ∀ k, lt k S ∈ theory D x → le one (inst2 L₁ k z_c) ∈ theory D x)
    (hC_pos : ∀ k, lt k S ∈ theory D x →
      le one (inst2 A₁ k z_c * inst2 A₁ k z_c * inst2 B₀ k z_c * inst2 B₀ k z_c *
        inst2 A₀ k z_c * inst2 B₁ k z_c * inst2 L₀ k z_c) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (two * (inst2 A₁ k z_c * inst2 A₁ k z_c * inst2 B₀ k z_c * inst2 B₀ k z_c *
          inst2 A₀ k z_c * inst2 B₁ k z_c * inst2 L₀ k z_c))
        (inst2 L₁ k z_c) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ R)) i ∈ theory D x →
        selected D x H i z_sel → selected D x Sel i z_sel ∨ selected D x G i z_sel)
    (low_H₁ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₁ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z_sel) m_deg)
        (inst2 A₁ k z_c *
          pw (weight natEulerTable H (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z_sel) m_deg)
        ∈ theory D x)
    (up_H₀ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 geomEulerSchedule k (pairT E₀ R)) z_sel) m_deg)
        (inst2 B₀ k z_c * inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z_sel) m_deg)
        ∈ theory D x)
    (up_S₁ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable Sel (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z_sel) (two * m_deg))
        (inst2 B₁ k z_c * inst2 L₁ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z_sel) (two * m_deg))
        ∈ theory D x)
    (low_S₀ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z_sel) (two * m_deg))
        (inst2 A₀ k z_c *
          pw (weight natEulerTable Sel (inst2 geomEulerSchedule k (pairT E₀ R)) z_sel) (two * m_deg))
        ∈ theory D x)
    (h_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ R)) ∈ theory D x →
      selected D x G i z_sel → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ R)) ∈ theory D x →
      selected D x G i z_sel → le (two * m_deg) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ R S))
      (projectedProduct w_prog primeOnlyProfile X Y z_w) ∈ theory D x := by
  have hrem := geomShell_of_complementary_euler_le_remaining_exact
    H Sel G (weightedPrimeBase w_prog) L₀ L₁ A₀ A₁ B₀ B₁
    hx hE₀ hR hSY hL₀ hL₁ hC_pos hdoub cover low_H₁ up_H₀ up_S₁ low_S₀
    (fun j _ => of_derivation .nil (weightedPrimeBase_pos w_prog j z_w))
    (fun i hi hsel => by
      have hp := h_prime i hi hsel
      have hw := h_weight i hi hsel
      ipra_derive [hp, hw]
      exact weightedPrimeBase_sel_lower w_prog hp hw)
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _)
    ((product_layers (weightedPrimeBase w_prog) X Y z_w hx hxy).eqTrans
      (weighted_prime_product_layers w_prog X Y z_w hx hxy).eqSymm)
    hrem

/-- **End-to-end complementary Euler geometric-shell bound into `projectedProduct w_prog windowProfile`**. -/
theorem geomShell_of_complementary_euler_le_projected_window_exact {D : PRAModel} {x : D.V}
    (w_prog H Sel G L₀ L₁ A₀ A₁ B₀ B₁ : PTm 2)
    {X Y E₀ R S z_c z_sel z_w m_deg : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x)
    (hSY : le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x)
    (hL₀ : ∀ k, lt k S ∈ theory D x → le one (inst2 L₀ k z_c) ∈ theory D x)
    (hL₁ : ∀ k, lt k S ∈ theory D x → le one (inst2 L₁ k z_c) ∈ theory D x)
    (hC_pos : ∀ k, lt k S ∈ theory D x →
      le one (inst2 A₁ k z_c * inst2 A₁ k z_c * inst2 B₀ k z_c * inst2 B₀ k z_c *
        inst2 A₀ k z_c * inst2 B₁ k z_c * inst2 L₀ k z_c) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (two * (inst2 A₁ k z_c * inst2 A₁ k z_c * inst2 B₀ k z_c * inst2 B₀ k z_c *
          inst2 A₀ k z_c * inst2 B₁ k z_c * inst2 L₀ k z_c))
        (inst2 L₁ k z_c) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ R)) i ∈ theory D x →
        selected D x H i z_sel → selected D x Sel i z_sel ∨ selected D x G i z_sel)
    (low_H₁ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₁ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z_sel) m_deg)
        (inst2 A₁ k z_c *
          pw (weight natEulerTable H (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z_sel) m_deg)
        ∈ theory D x)
    (up_H₀ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 geomEulerSchedule k (pairT E₀ R)) z_sel) m_deg)
        (inst2 B₀ k z_c * inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z_sel) m_deg)
        ∈ theory D x)
    (up_S₁ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable Sel (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z_sel) (two * m_deg))
        (inst2 B₁ k z_c * inst2 L₁ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) z_sel) (two * m_deg))
        ∈ theory D x)
    (low_S₀ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z_sel) (two * m_deg))
        (inst2 A₀ k z_c *
          pw (weight natEulerTable Sel (inst2 geomEulerSchedule k (pairT E₀ R)) z_sel) (two * m_deg))
        ∈ theory D x)
    (h_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ R)) ∈ theory D x →
      selected D x G i z_sel → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ R)) ∈ theory D x →
      selected D x G i z_sel → le (two * m_deg) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ R S))
      (projectedProduct w_prog windowProfile X Y z_w) ∈ theory D x := by
  have hp := geomShell_of_complementary_euler_le_projected_prime_exact
    w_prog H Sel G L₀ L₁ A₀ A₁ B₀ B₁ hx hxy hE₀ hR hSY hL₀ hL₁ hC_pos hdoub cover low_H₁ up_H₀
    up_S₁ low_S₀ h_prime h_weight
  ipra_derive [hp]
  exact le_trans hp (weighted_prime_le_window w_prog X Y z_w)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
