import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ScheduleWindowReciprocalBounds

/-! # Dyadic shell schedule bounds for `ReciprocalWindow.remaining`

Instantiates the arbitrary-length schedule accumulation of
`ScheduleWindowReciprocalBounds` on the concrete dyadic Euler-slot schedule
`two + u(k) = 2^{E₀ + k}` (so `u(k) = 2^{E₀ + k} ∸ 2`).

For every `E₀ ≥ 2` and shell index `k`:
- `X_k = 2^{(E₀ + k) ∸ 1} ∸ 1` satisfies `1 ≤ X_k` and `2 · X_k ≤ u(k) + 1`,
- `E_k = E₀ + k` satisfies `2^{E_k} ≤ 2 + u(k)`,
- `M_k = 2^{E₀ + k + 1}` satisfies `2 + u(k + 1) ≤ M_k + 1`,
so all geometric side conditions of `complementary_window_doubling_product_lower`
and `natEuler_schedule_doubling_le_remaining_exact` discharge automatically.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open ReciprocalWindow (width column layer layerInput remaining product_layers subst_width)
open WeightedSelection (base denominator weight selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Concrete dyadic shell schedule definitions
-- ============================================================================

/-- Slot index schedule `u(k) = 2^{E₀ + k} ∸ 2` at `(k, E₀)`. -/
def dyadicEulerSchedule : PTm 2 :=
  monus (pw two (var 1 + var 0)) two

/-- Dyadic exponent `E_k = E₀ + k` at `(k, pairT E₀ (pairT X Y))`. -/
def dyadicShellExp : PTm 2 :=
  fstT (var 1) + var 0

/-- Half-shell base floor `X_k = 2^{(E₀ + k) ∸ 1} ∸ 1` at `(k, pairT E₀ (pairT X Y))`. -/
def dyadicShellHalf : PTm 2 :=
  monus (pw two (pred (fstT (var 1) + var 0))) one

/-- Shell upper cutoff `M_k = 2^{E₀ + k + 1}` at `(k, pairT E₀ (pairT X Y))`. -/
def dyadicShellCap : PTm 2 :=
  pw two (fstT (var 1) + succ (var 0))

/-- Per-shell dyadic gain `X_k · E_k · width X Y M_k` at `(k, pairT E₀ (pairT X Y))`. -/
def dyadicShellGain : PTm 2 :=
  dyadicShellHalf * dyadicShellExp *
    width (fstT (sndT (var 1))) (sndT (sndT (var 1))) dyadicShellCap

/-- Total dyadic gain accumulated over shells `k = 0, …, S ∸ 1`. -/
def dyadicShellGainSum (X Y E₀ S : PTm 1) : PTm 1 :=
  ap2 (sumF dyadicShellGain) S (pairT E₀ (pairT X Y))

-- ============================================================================
-- Section 2: Evaluation lemmas
-- ============================================================================

open LeanProofs.IPRA.Foundations.RangeMaximum (maxT le_maxT_l le_maxT_r maxT_le)

private theorem one_le_two' : Γ ⊢[PRAAx] le one two := le_succ_self one

private theorem two_eq_one_add_one' : Γ ⊢[PRAAx] two ≐ one + one :=
  ((add_succ one zero).eqTrans (congrSucc (add_zero one))).eqSymm

private theorem succ_pred_eq {t : PTm n} (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] t ≐ succ (pred t) := by
  have h1 : Γ ⊢[PRAAx] t ≐ succ (monus t one) :=
    (eq_add_of_le ht).eqTrans
      ((add_comm one (monus t one)).eqTrans
        ((add_succ (monus t one) zero).eqTrans (congrSucc (add_zero (monus t one)))))
  have h2 : Γ ⊢[PRAAx] pred t ≐ monus t one :=
    (congrPred h1).eqTrans (pred_succ (monus t one))
  exact h1.eqTrans (congrSucc h2.eqSymm)

private theorem congrMaxT' {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a')
    (hb : Γ ⊢[PRAAx] b ≐ b') : Γ ⊢[PRAAx] maxT a b ≐ maxT a' b' :=
  le_antisymm
    (maxT_le (le_congr ha.eqSymm (.eqRefl _) (le_maxT_l a' b'))
      (le_congr hb.eqSymm (.eqRefl _) (le_maxT_r a' b')))
    (maxT_le (le_congr ha (.eqRefl _) (le_maxT_l a b))
      (le_congr hb (.eqRefl _) (le_maxT_r a b)))

private theorem congrWidth' {X X' Y Y' M M' : PTm n}
    (hX : Γ ⊢[PRAAx] X ≐ X') (hY : Γ ⊢[PRAAx] Y ≐ Y') (hM : Γ ⊢[PRAAx] M ≐ M') :
    Γ ⊢[PRAAx] width X Y M ≐ width X' Y' M' := by
  unfold width
  exact congrMonus (congrAp2 quoF (congrMul hX hY) (congrMaxT' hX hM)) hX

private theorem pw_two_ge_two {t : PTm n} (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] le two (pw two t) := by
  have heq : Γ ⊢[PRAAx] t ≐ succ (pred t) := succ_pred_eq ht
  have hpow : Γ ⊢[PRAAx] pw two t ≐ two * pw two (pred t) :=
    ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) heq).eqTrans (pw_succ two (pred t))).eqTrans
      (mul_comm (pw two (pred t)) two)
  have hpos : Γ ⊢[PRAAx] le one (pw two (pred t)) := pw_one_le one_le_two' (pred t)
  exact le_congr (Common.mul_one_right two) hpow.eqSymm (mul_le_mul_left two hpos)

private theorem pw_two_ge_two_of_two_le {E₀ k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] le two (pw two (E₀ + k)) :=
  pw_two_ge_two (le_trans (le_trans one_le_two' hE₀) (le_add_right E₀ k))

private theorem one_le_pred_add {E₀ k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] le one (pred (E₀ + k)) := by
  have h2 : Γ ⊢[PRAAx] le two (E₀ + k) := le_trans hE₀ (le_add_right E₀ k)
  have hsucc : Γ ⊢[PRAAx] succ (pred (E₀ + k)) ≐ pred (E₀ + k) + one :=
    ((add_succ (pred (E₀ + k)) zero).eqTrans (congrSucc (add_zero (pred (E₀ + k))))).eqSymm
  have hadd : Γ ⊢[PRAAx] le (one + one) (pred (E₀ + k) + one) :=
    le_congr two_eq_one_add_one'
      ((succ_pred_eq (le_trans one_le_two' h2)).eqTrans hsucc) h2
  exact le_of_add_le_add_right hadd

private theorem two_mul_pw_two_pred {E₀ k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] two * pw two (pred (E₀ + k)) ≐ pw two (E₀ + k) := by
  have h1 : Γ ⊢[PRAAx] le one (E₀ + k) := le_trans (le_trans one_le_two' hE₀) (le_add_right E₀ k)
  have heq : Γ ⊢[PRAAx] E₀ + k ≐ succ (pred (E₀ + k)) := succ_pred_eq h1
  exact (mul_comm two (pw two (pred (E₀ + k)))).eqTrans
    ((pw_succ two (pred (E₀ + k))).eqSymm.eqTrans
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) heq.eqSymm))

private theorem pair_fst_snd_eq (E₀ X Y : PTm n) :
    (Γ ⊢[PRAAx] fstT (pairT E₀ (pairT X Y)) ≐ E₀) ∧
    (Γ ⊢[PRAAx] fstT (sndT (pairT E₀ (pairT X Y))) ≐ X) ∧
    (Γ ⊢[PRAAx] sndT (sndT (pairT E₀ (pairT X Y))) ≐ Y) :=
  ⟨fst_pair E₀ (pairT X Y),
   (congrFst (snd_pair E₀ (pairT X Y))).eqTrans (fst_pair X Y),
   (congrSnd (snd_pair E₀ (pairT X Y))).eqTrans (snd_pair X Y)⟩

theorem dyadicEulerSchedule_at (k E₀ : PTm n) :
    Γ ⊢[PRAAx] inst2 dyadicEulerSchedule k E₀ ≐ monus (pw two (E₀ + k)) two := by
  simp only [dyadicEulerSchedule, inst2, pw, PTm.subst_monus, subst_ap2, PTm.subst_add,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact .eqRefl _

theorem dyadicShellExp_at (k E₀ X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 dyadicShellExp k (pairT E₀ (pairT X Y)) ≐ E₀ + k := by
  simp only [dyadicShellExp, inst2, PTm.subst_add, subst_fstT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAdd (fst_pair E₀ (pairT X Y)) (.eqRefl k)

theorem dyadicShellHalf_at (k E₀ X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) ≐
      monus (pw two (pred (E₀ + k))) one := by
  simp only [dyadicShellHalf, inst2, pw, PTm.subst_monus, subst_ap2, PTm.subst_pred,
    PTm.subst_add, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact congrMonus
    (Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
      (congrPred (congrAdd (fst_pair E₀ (pairT X Y)) (.eqRefl k))))
    (.eqRefl one)

theorem dyadicShellCap_at (k E₀ X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 dyadicShellCap k (pairT E₀ (pairT X Y)) ≐ pw two (E₀ + succ k) := by
  simp only [dyadicShellCap, inst2, pw, subst_ap2, PTm.subst_add, subst_fstT, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ConciseIPRA.PTm.subst_zero]
  exact Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
    (congrAdd (fst_pair E₀ (pairT X Y)) (.eqRefl (succ k)))

theorem dyadicShellGain_at (k E₀ X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 dyadicShellGain k (pairT E₀ (pairT X Y)) ≐
      inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
      inst2 dyadicShellExp k (pairT E₀ (pairT X Y)) *
      width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y))) := by
  obtain ⟨_, hX, hY⟩ := pair_fst_snd_eq (Γ := Γ) E₀ X Y
  simp only [dyadicShellGain, inst2, PTm.subst_mul, subst_width, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (.eqRefl _) (congrWidth' hX hY (.eqRefl _))

-- ============================================================================
-- Section 3: Unconditional geometric side conditions for `E₀ ≥ 2`
-- ============================================================================

/-- Exact slot-index identity `2 + u(k) = 2^{E₀ + k}` for `E₀ ≥ 2`. -/
theorem two_add_dyadicEulerSchedule {E₀ k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] two + inst2 dyadicEulerSchedule k E₀ ≐ pw two (E₀ + k) :=
  (congrAdd (.eqRefl two) (dyadicEulerSchedule_at k E₀)).eqTrans
    ((eq_add_of_le (pw_two_ge_two_of_two_le hE₀)).eqSymm)

/-- The dyadic Euler schedule is strictly/weakly step-monotone for `E₀ ≥ 2`. -/
theorem dyadicEulerSchedule_mono {E₀ k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] le (inst2 dyadicEulerSchedule k E₀) (inst2 dyadicEulerSchedule (succ k) E₀) := by
  have hpow : Γ ⊢[PRAAx] le (pw two (E₀ + k)) (pw two (E₀ + succ k)) := by
    have heq : Γ ⊢[PRAAx] pw two (E₀ + succ k) ≐ two * pw two (E₀ + k) :=
      ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_succ E₀ k)).eqTrans
        (pw_succ two (E₀ + k))).eqTrans (mul_comm (pw two (E₀ + k)) two)
    have hle : Γ ⊢[PRAAx] le (pw two (E₀ + k)) (two * pw two (E₀ + k)) :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ one_le_two')
    exact le_congr (.eqRefl _) heq.eqSymm hle
  have hadd : Γ ⊢[PRAAx] le (two + inst2 dyadicEulerSchedule k E₀)
      (two + inst2 dyadicEulerSchedule (succ k) E₀) :=
    le_congr (two_add_dyadicEulerSchedule hE₀).eqSymm
      (two_add_dyadicEulerSchedule hE₀).eqSymm hpow
  exact le_of_add_le_add_right
    (le_congr (add_comm two _) (add_comm two _) hadd)

/-- `1 ≤ X_k` for every `k` when `E₀ ≥ 2`. -/
theorem dyadicShellHalf_pos {E₀ X Y k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] le one (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y))) := by
  have hge2 : Γ ⊢[PRAAx] le two (pw two (pred (E₀ + k))) :=
    pw_two_ge_two (one_le_pred_add hE₀)
  have h1 : Γ ⊢[PRAAx] le (one + one) (monus (pw two (pred (E₀ + k))) one + one) :=
    le_congr two_eq_one_add_one'
      ((eq_add_of_le (le_trans one_le_two' hge2)).eqTrans (add_comm one _)) hge2
  exact le_congr (.eqRefl one) (dyadicShellHalf_at k E₀ X Y).eqSymm
    (le_of_add_le_add_right h1)

/-- `2 · X_k ≤ succ (u(k))` for every `k` when `E₀ ≥ 2`. -/
theorem dyadicShell_large_base {E₀ X Y k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] le (two * inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)))
      (succ (inst2 dyadicEulerSchedule k E₀)) := by
  have hpos_half : Γ ⊢[PRAAx] le one (pw two (pred (E₀ + k))) :=
    pw_one_le one_le_two' (pred (E₀ + k))
  have hX_eq : Γ ⊢[PRAAx] monus (pw two (pred (E₀ + k))) one + one ≐ pw two (pred (E₀ + k)) :=
    (add_comm _ one).eqTrans (eq_add_of_le hpos_half).eqSymm
  have h2X_add : Γ ⊢[PRAAx] two * monus (pw two (pred (E₀ + k))) one + two ≐
      two + inst2 dyadicEulerSchedule k E₀ := by
    have hmul : Γ ⊢[PRAAx] two * (monus (pw two (pred (E₀ + k))) one + one) ≐
        two * pw two (pred (E₀ + k)) := congrMul (.eqRefl two) hX_eq
    have hdist : Γ ⊢[PRAAx] two * (monus (pw two (pred (E₀ + k))) one + one) ≐
        two * monus (pw two (pred (E₀ + k))) one + two :=
      (mul_add two _ one).eqTrans (congrAdd (.eqRefl _) (Common.mul_one_right two))
    exact hdist.eqSymm.eqTrans (hmul.eqTrans
      ((two_mul_pw_two_pred hE₀).eqTrans (two_add_dyadicEulerSchedule hE₀).eqSymm))
  have h2X_eq : Γ ⊢[PRAAx] two * monus (pw two (pred (E₀ + k))) one ≐
      inst2 dyadicEulerSchedule k E₀ :=
    add_left_cancel ((add_comm two _).eqTrans h2X_add)
  exact le_congr
    (congrMul (.eqRefl two) (dyadicShellHalf_at k E₀ X Y).eqSymm)
    (.eqRefl _)
    (le_congr h2X_eq.eqSymm (.eqRefl _) (le_succ_self (inst2 dyadicEulerSchedule k E₀)))

/-- `2^{E_k} ≤ 2 + u(k)` (in fact equality) for every `k` when `E₀ ≥ 2`. -/
theorem dyadicShell_dyadic_floor {E₀ X Y k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] le (pw two (inst2 dyadicShellExp k (pairT E₀ (pairT X Y))))
      (two + inst2 dyadicEulerSchedule k E₀) :=
  le_congr
    (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (dyadicShellExp_at k E₀ X Y).eqSymm)
    (two_add_dyadicEulerSchedule hE₀).eqSymm
    (le_refl (pw two (E₀ + k)))

/-- `2 + u(k + 1) ≤ succ M_k` for every `k` when `E₀ ≥ 2`. -/
theorem dyadicShell_cap_fit {E₀ X Y k : PTm n} (hE₀ : Γ ⊢[PRAAx] le two E₀) :
    Γ ⊢[PRAAx] le (two + inst2 dyadicEulerSchedule (succ k) E₀)
      (succ (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) :=
  le_congr (two_add_dyadicEulerSchedule hE₀).eqSymm
    (congrSucc (dyadicShellCap_at k E₀ X Y).eqSymm)
    (le_succ_self (pw two (E₀ + succ k)))

/-- Multiplicative lower bound on the shell width `width X Y M_k`. -/
theorem dyadicShell_width_lower {E₀ X Y k W : PTm n}
    (hx : Γ ⊢[PRAAx] le one X)
    (hXM : Γ ⊢[PRAAx] le X (pw two (E₀ + succ k)))
    (hmul : Γ ⊢[PRAAx] le (pw two (E₀ + succ k) * (X + W)) (X * Y)) :
    Γ ⊢[PRAAx] le W (width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) :=
  le_congr (.eqRefl W)
    (congrWidth' (.eqRefl X) (.eqRefl Y) (dyadicShellCap_at k E₀ X Y).eqSymm)
    (width_lower_of_mul_le hx hXM hmul)

-- ============================================================================
-- Section 4: End-to-end dyadic shell product and layer bounds
-- ============================================================================

/-- **Dyadic shell doubling bound into `remaining`**: specialized form of
`natEuler_schedule_doubling_le_remaining_exact` on `u(k) = 2^{E₀ + k} ∸ 2`. -/
theorem dyadicShell_doubling_le_remaining_exact {D : PRAModel} {x : D.V}
    (G B : PTm 2) {X Y E₀ S z w m : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
            inst2 dyadicShellExp k (pairT E₀ (pairT X Y))))
        (pw (windowSelectedProduct natEulerTable G
            (inst2 dyadicEulerSchedule k E₀) (inst2 dyadicEulerSchedule (succ k) E₀) z)
          (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (dyadicShellGainSum X Y E₀ S)) (remaining B X Y X w) ∈ theory D x := by
  refine natEuler_schedule_doubling_le_remaining_exact
    G B dyadicEulerSchedule dyadicShellCap dyadicShellHalf dyadicShellExp dyadicShellGain
    (X := X) (Y := Y) (S := S) (z_u := E₀) (z_g := pairT E₀ (pairT X Y)) (z := z) (w := w) (m := m)
    hx ?_ ?_ ?_ ?_ hdoub hB_pos hB_sel
  · intro k _; ipra_derive [hE₀]; exact dyadicEulerSchedule_mono hE₀
  · ipra_derive [hE₀, hSY]
    exact le_congr (two_add_dyadicEulerSchedule hE₀).eqSymm (.eqRefl _) hSY
  · intro k _; ipra_derive [hE₀]; exact dyadicShell_cap_fit hE₀
  · intro k _; ipra_derive []; exact dyadicShellGain_at k E₀ X Y

/-- Layer-product form of `dyadicShell_doubling_le_remaining_exact`. -/
theorem dyadicShell_doubling_le_layers_exact {D : PRAModel} {x : D.V}
    (G B : PTm 2) {X Y E₀ S z w m : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
            inst2 dyadicShellExp k (pairT E₀ (pairT X Y))))
        (pw (windowSelectedProduct natEulerTable G
            (inst2 dyadicEulerSchedule k E₀) (inst2 dyadicEulerSchedule (succ k) E₀) z)
          (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (dyadicShellGainSum X Y E₀ S))
      (ap2 (prodF (layer B)) (monus Y X) (layerInput X Y w)) ∈ theory D x := by
  have hrem := dyadicShell_doubling_le_remaining_exact G B hx hE₀ hSY hdoub hB_pos hB_sel
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers B X Y w hx hxy) hrem

/-- **End-to-end complementary Euler dyadic-shell bound into `remaining`**:
takes per-shell complementary Euler split hypotheses on `[u(k), u(k + 1))`
and discharges all geometric side conditions automatically for `E₀ ≥ 2`. -/
theorem dyadicShell_of_complementary_euler_le_remaining_exact {D : PRAModel} {x : D.V}
    (H Sel G B L₀ L₁ A₀ A₁ B₀ B₁ : PTm 2)
    {X Y E₀ S z_c z w m : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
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
      ∀ i, lt i (inst2 dyadicEulerSchedule (succ k) E₀) ∈ theory D x →
        le (inst2 dyadicEulerSchedule k E₀) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H₁ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₁ k z_c * pw (denominator natEulerTable (inst2 dyadicEulerSchedule (succ k) E₀) z) m)
        (inst2 A₁ k z_c * pw (weight natEulerTable H (inst2 dyadicEulerSchedule (succ k) E₀) z) m)
        ∈ theory D x)
    (up_H₀ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 dyadicEulerSchedule k E₀) z) m)
        (inst2 B₀ k z_c * inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) m)
        ∈ theory D x)
    (up_S₁ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule (succ k) E₀) z) (two * m))
        (inst2 B₁ k z_c * inst2 L₁ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule (succ k) E₀) z) (two * m))
        ∈ theory D x)
    (low_S₀ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) (two * m))
        (inst2 A₀ k z_c *
          pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z) (two * m))
        ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (dyadicShellGainSum X Y E₀ S)) (remaining B X Y X w) ∈ theory D x := by
  refine dyadicShell_doubling_le_remaining_exact G B hx hE₀ hSY ?_ hB_pos hB_sel
  intro k hk
  have hcut : le (inst2 dyadicEulerSchedule k E₀) (inst2 dyadicEulerSchedule (succ k) E₀) ∈
      theory D x := by ipra_derive [hE₀]; exact dyadicEulerSchedule_mono hE₀
  have hX₀ : le one (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y))) ∈ theory D x := by
    ipra_derive [hE₀]; exact dyadicShellHalf_pos hE₀
  have h_large : le (two * inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)))
      (succ (inst2 dyadicEulerSchedule k E₀)) ∈ theory D x := by
    ipra_derive [hE₀]; exact dyadicShell_large_base hE₀
  have h_dyadic : le (pw two (inst2 dyadicShellExp k (pairT E₀ (pairT X Y))))
      (two + inst2 dyadicEulerSchedule k E₀) ∈ theory D x := by
    ipra_derive [hE₀]; exact dyadicShell_dyadic_floor hE₀
  exact complementary_window_doubling_product_lower natEulerTable hcut hX₀
    (hL₀ k hk) (hL₁ k hk) (hC_pos k hk) (hdoub k hk)
    (fun i _ hge => by ipra_derive [h_large, hge]; exact large_base_natEuler_of_le h_large hge)
    (fun i _ hge => by ipra_derive [h_dyadic, hge]; exact dyadic_floor_natEuler_of_le h_dyadic hge)
    (cover k hk) (low_H₁ k hk) (up_H₀ k hk) (up_S₁ k hk) (low_S₀ k hk)

/-- Layer-product form of `dyadicShell_of_complementary_euler_le_remaining_exact`. -/
theorem dyadicShell_of_complementary_euler_le_layers_exact {D : PRAModel} {x : D.V}
    (H Sel G B L₀ L₁ A₀ A₁ B₀ B₁ : PTm 2)
    {X Y E₀ S z_c z w m : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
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
      ∀ i, lt i (inst2 dyadicEulerSchedule (succ k) E₀) ∈ theory D x →
        le (inst2 dyadicEulerSchedule k E₀) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H₁ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₁ k z_c * pw (denominator natEulerTable (inst2 dyadicEulerSchedule (succ k) E₀) z) m)
        (inst2 A₁ k z_c * pw (weight natEulerTable H (inst2 dyadicEulerSchedule (succ k) E₀) z) m)
        ∈ theory D x)
    (up_H₀ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 dyadicEulerSchedule k E₀) z) m)
        (inst2 B₀ k z_c * inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) m)
        ∈ theory D x)
    (up_S₁ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule (succ k) E₀) z) (two * m))
        (inst2 B₁ k z_c * inst2 L₁ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule (succ k) E₀) z) (two * m))
        ∈ theory D x)
    (low_S₀ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) (two * m))
        (inst2 A₀ k z_c *
          pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z) (two * m))
        ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (dyadicShellGainSum X Y E₀ S))
      (ap2 (prodF (layer B)) (monus Y X) (layerInput X Y w)) ∈ theory D x := by
  have hrem := dyadicShell_of_complementary_euler_le_remaining_exact
    H Sel G B L₀ L₁ A₀ A₁ B₀ B₁ hx hE₀ hSY hL₀ hL₁ hC_pos hdoub cover low_H₁ up_H₀ up_S₁ low_S₀
    hB_pos hB_sel
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers B X Y w hx hxy) hrem

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
