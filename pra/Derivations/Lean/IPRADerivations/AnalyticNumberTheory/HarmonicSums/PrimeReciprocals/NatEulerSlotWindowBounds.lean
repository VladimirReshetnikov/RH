import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ReciprocalWindowSubproductBounds

/-! # Canonical Euler slot table and exact degree-canceling window bounds

Specializes `WeightedSelection` to the canonical Euler slot table
`natEulerTable := var 0`, where slot `i` encodes denominator `i + 1` and prime
base `i + 2 = two + i`. Embeds `windowSelectedProduct natEulerTable G N₀ N₁ z`
raised to `K * width X Y M` into the shifted sub-window `[two + N₀, two + N₁)`
of `ReciprocalWindow.column B`, and when `K = two * m` cancels the degree
factor `2 * m` completely against `complementary_window_doubling_product_lower`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_neg_iff of_derivation)
open ModelCompleteness (PRAModel)
open ReciprocalWindow (width column layer layerInput remaining initial_column product_layers)
open WeightedSelection (base denominator weight selected repeats product_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inst2_snd_pair_nat (f : PTm 2) (j a b : PTm n) :
    Γ ⊢[PRAAx]
      Syn.subst ![j, pairT a b] (Syn.subst ![var 0, sndT (var 1)] f) ≐ inst2 f j b := by
  have harg : (fun i : Fin 2 => Syn.subst ![j, pairT a b] (![var 0, sndT (var 1)] i)) =
      ![j, sndT (pairT a b)] := by
    funext i; fin_cases i <;> simp
  simp only [Syn.subst_subst]
  rw [harg]
  exact congrInst2 f (.eqRefl j) (snd_pair a b)

private theorem product_one_le_nat {D : PRAModel} {x : D.V} (F : PTm 2) (N y : PTm 1)
    (h : ∀ j, lt j N ∈ theory D x → le one (inst2 F j y) ∈ theory D x) :
    le one (ap2 (prodF F) N y) ∈ theory D x := by
  have hraw := product_le (D := D) (x := x) (F := one) (G := F) (N := N) (z := y) (fun j hj => by
    have hj' := h j hj
    ipra_derive [hj']
    refine le_congr ?_ (.eqRefl (inst2 F j y)) hj'
    simp only [inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact .eqRefl _)
  have hones := of_derivation (M := D) (x := x) .nil
    ((prod_const_of one N one y (by
      ipra_enter [_hi]
      simp only [inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      exact .eqRefl _)).eqTrans (pw_base_one N))
  ipra_derive [hraw, hones]
  exact le_congr hones (.eqRefl _) hraw

private theorem succ_succ_eq_two_add (u : PTm n) :
    Γ ⊢[PRAAx] succ (succ u) ≐ two + u := by
  have h1 := succ_eq_add_one (Γ := Γ) (succ u)
  have h2 := succ_eq_add_one (Γ := Γ) u
  have h3 : Γ ⊢[PRAAx] (u + one) + one ≐ (one + one) + u := by ipra_ring
  have h4 := congrAdd (succ_eq_add_one (Γ := Γ) one).eqSymm (.eqRefl u)
  exact h1.eqTrans ((congrAdd h2 (.eqRefl one)).eqTrans (h3.eqTrans h4))

private theorem monus_two_add_eq {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] monus (two + b) (two + a) ≐ monus b a := by
  have hle2 := add_le_add_left two h
  have h1 := eq_add_of_le hle2
  have h2 := (congrAdd (.eqRefl two) (eq_add_of_le h)).eqTrans (add_assoc two a (monus b a)).eqSymm
  exact add_left_cancel (h1.eqSymm.eqTrans h2)

-- ============================================================================
-- Section 1: Canonical Euler slot table and slot arithmetic
-- ============================================================================

/-- Canonical Euler slot table: slot `i` stores `i`, so `base = succ i`
and `succ base = succ (succ i) = two + i`. -/
def natEulerTable : PTm 2 := var 0

theorem natEulerTable_at (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 natEulerTable i z ≐ i := by
  simp only [natEulerTable, inst2, Syn.subst_var, Matrix.cons_val_zero]
  exact .eqRefl i

theorem base_natEulerTable_at (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (base natEulerTable) i z ≐ succ i := by
  simp only [base, natEulerTable, inst2, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero]
  exact .eqRefl (succ i)

theorem succ_base_natEulerTable_at (i z : PTm n) :
    Γ ⊢[PRAAx] succ (inst2 (base natEulerTable) i z) ≐ succ (succ i) :=
  congrSucc (base_natEulerTable_at i z)

theorem large_base_natEuler_of_le {X₀ N₀ i z : PTm n}
    (h0 : Γ ⊢[PRAAx] le (two * X₀) (succ N₀)) (hi : Γ ⊢[PRAAx] le N₀ i) :
    Γ ⊢[PRAAx] le (two * X₀) (inst2 (base natEulerTable) i z) :=
  le_congr (.eqRefl _) (base_natEulerTable_at i z).eqSymm
    (le_trans h0 (Order.succ_le_succ hi))

theorem dyadic_floor_natEuler_of_le {E N₀ i z : PTm n}
    (hE : Γ ⊢[PRAAx] le (pw two E) (two + N₀)) (hi : Γ ⊢[PRAAx] le N₀ i) :
    Γ ⊢[PRAAx] le (pw two E) (succ (inst2 (base natEulerTable) i z)) :=
  le_congr (.eqRefl _)
    ((succ_succ_eq_two_add i).eqSymm.eqTrans (succ_base_natEulerTable_at i z).eqSymm)
    (le_trans hE (add_le_add_left two hi))

/-- Construct `WeightedSelection.repeats` into `natEulerTable` whenever `g` itself
records the target Euler slot. -/
theorem repeats_natEulerTable_of_g {M : PRAModel} {x : M.V} {g S : PTm 2} {I N z y m : PTm 1}
    (fit : ∀ i, lt i I ∈ theory M x → lt (inst2 g i z) N ∈ theory M x)
    (hit : ∀ i, lt i I ∈ theory M x → selected M x S (inst2 g i z) y)
    (copies : ∀ j, lt j N ∈ theory M x → selected M x S j y →
      (NaturalHistogram.count g I z j ≐ m) ∈ theory M x) :
    repeats M x g natEulerTable S g I N z y m :=
  ⟨fit, hit, fun t _ => of_derivation .nil (natEulerTable_at (inst2 g t z) y).eqSymm, copies⟩

private theorem selectedPrimeFactor_nat_eq_one_of_bit {G : PTm 2} {i z : PTm n}
    (hbit : Γ ⊢[PRAAx] eqb (inst2 G i z) zero ≐ zero) :
    Γ ⊢[PRAAx] inst2 (selectedPrimeFactor natEulerTable G) i z ≐ one := by
  simp only [selectedPrimeFactor, inst2, PTm.subst_add, PTm.subst_mul, subst_eqb,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]
  exact (congrAdd (.eqRefl one) ((congrMul hbit (.eqRefl _)).eqTrans (zero_mul _))).eqTrans
    (add_zero one)

-- ============================================================================
-- Section 2: Shifted-column subproduct bounds and exact `2 · m` cancellation
-- ============================================================================

/-- Localized shifted-column embedding: bounds
`windowSelectedProduct natEulerTable G N₀ N₁ z ^ (K * width X Y M)` by the shifted
subproduct of `column B` on `[two + N₀, two + N₁)`. -/
theorem natEuler_window_pow_le_sub_column {D : PRAModel} {x : D.V} (G B : PTm 2)
    {X Y N₀ N₁ M K z w : PTm 1} (hx : le one X ∈ theory D x)
    (h01 : le N₀ N₁ ∈ theory D x) (h1M : le (two + N₁) (succ M) ∈ theory D x)
    (hB_pos : ∀ j, lt j (two + N₁) ∈ theory D x → le (two + N₀) j ∈ theory D x →
      le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) K) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (K * width X Y M))
      (ap2 (prodF (offB (column B))) (monus (two + N₁) (two + N₀))
        (pairT (two + N₀) (layerInput X Y (pairT X w)))) ∈ theory D x := by
  let col : PTm 2 := column B
  let param : PTm 1 := layerInput X Y (pairT X w)
  let W : PTm 1 := width X Y M
  let Eexp : PTm 1 := K * W
  let selF : PTm 2 := selectedPrimeFactor natEulerTable G
  let bigZ : PTm 1 := pairT Eexp (pairT (pairT N₀ z) (pairT (two + N₀) param))
  let powBody : PTm 2 := pw (Syn.subst ![var 0, fstT (sndT (var 1))] (offB selF)) (fstT (var 1))
  let colLift : PTm 2 := Syn.subst ![var 0, sndT (sndT (var 1))] (offB col)
  have hpow_at : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (t ev av bv : PTm k),
      Δ ⊢[PRAAx] inst2 powBody t (pairT ev (pairT av bv)) ≐ pw (inst2 (offB selF) t av) ev := by
    intro k Δ t ev av bv
    have harg : (fun i : Fin 2 =>
        Syn.subst ![t, pairT ev (pairT av bv)] (![var 0, fstT (sndT (var 1))] i)) =
        ![t, fstT (sndT (pairT ev (pairT av bv)))] := by
      funext i; fin_cases i <;> simp [subst_fstT, subst_sndT]
    simp only [powBody, inst2, pw, subst_ap2, subst_fstT, Syn.subst_subst,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [harg]
    exact Combinatorics.BinomialTheorem.congrPw
      (congrInst2 (offB selF) (.eqRefl t)
        ((congrFst (snd_pair ev (pairT av bv))).eqTrans (fst_pair av bv)))
      (fst_pair ev (pairT av bv))
  have hcol_at : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (t ev av bv : PTm k),
      Δ ⊢[PRAAx] inst2 colLift t (pairT ev (pairT av bv)) ≐ inst2 (offB col) t bv := by
    intro k Δ t ev av bv
    have harg : (fun i : Fin 2 =>
        Syn.subst ![t, pairT ev (pairT av bv)] (![var 0, sndT (sndT (var 1))] i)) =
        ![t, sndT (sndT (pairT ev (pairT av bv)))] := by
      funext i; fin_cases i <;> simp [subst_sndT]
    simp only [colLift, inst2, Syn.subst_subst]
    rw [harg]
    exact congrInst2 (offB col) (.eqRefl t)
      ((congrSnd (snd_pair ev (pairT av bv))).eqTrans (snd_pair av bv))
  have hraw := product_le (D := D) (x := x)
    (F := powBody) (G := colLift) (N := monus N₁ N₀) (z := bigZ) (fun t ht => by
      have hi_lt : lt (N₀ + t) N₁ ∈ theory D x := by
        ipra_derive [h01, ht]
        exact lt_congr (.eqRefl _) (eq_add_of_le h01).eqSymm
          (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left N₀ ht))
      have hi_ge : le N₀ (N₀ + t) ∈ theory D x := of_derivation .nil (le_add_right N₀ t)
      have hj_eq : (((two + N₀) + t) ≐ succ (succ (N₀ + t))) ∈ theory D x := by
        ipra_derive []
        exact (add_assoc two N₀ t).eqTrans (succ_succ_eq_two_add (N₀ + t)).eqSymm
      have hj_lt : lt ((two + N₀) + t) (two + N₁) ∈ theory D x := by
        ipra_derive [hi_lt, hj_eq]
        exact lt_congr hj_eq.eqSymm (.eqRefl _)
          (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left two hi_lt))
      have hj_ge : le (two + N₀) ((two + N₀) + t) ∈ theory D x :=
        of_derivation .nil (le_add_right (two + N₀) t)
      have hss_le_M : le (succ (succ (N₀ + t))) M ∈ theory D x := by
        ipra_derive [hj_lt, h1M, hj_eq]
        exact Order.le_of_lt_succ (lt_of_lt_of_le (lt_congr hj_eq (.eqRefl _) hj_lt) h1M)
      have hBj_pos := hB_pos ((two + N₀) + t) hj_lt hj_ge
      by_cases hg : selected D x G (N₀ + t) z
      · have hsel := hB_sel (N₀ + t) hi_lt hi_ge hg
        ipra_derive [hx, hss_le_M, hj_eq, hg, hsel, hBj_pos]
        have hbit := eqb_of_eq hg
        have hsf : [le one X, le (succ (succ (N₀ + t))) M, (two + N₀) + t ≐ succ (succ (N₀ + t)),
            inst2 G (N₀ + t) z ≐ zero,
            le (pw (succ (succ (N₀ + t))) K) (inst2 B (succ (succ (N₀ + t))) w),
            le one (inst2 B ((two + N₀) + t) w)] ⊢[PRAAx]
            inst2 selF (N₀ + t) z ≐ succ (succ (N₀ + t)) := by
          simp only [selF, selectedPrimeFactor, inst2, PTm.subst_add, PTm.subst_mul, subst_eqb,
            ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]
          exact (congrAdd (.eqRefl one)
            ((congrMul hbit (base_natEulerTable_at (N₀ + t) z)).eqTrans (one_mul _))).eqTrans
            ((add_comm one _).eqTrans (succ_eq_add_one _).eqSymm)
        have hl := (hpow_at t Eexp (pairT N₀ z) (pairT (two + N₀) param)).eqTrans
          (Combinatorics.BinomialTheorem.congrPw
            ((inst2_offB_pair selF t N₀ z).eqTrans hsf) (.eqRefl Eexp))
        have hmax_eq := le_antisymm
          (Foundations.RangeMaximum.maxT_le (Foundations.RangeMaximum.le_maxT_l X _)
            (le_trans (le_congr hj_eq.eqSymm (.eqRefl _) (le_refl _))
              (Foundations.RangeMaximum.le_maxT_r X _)))
          (Foundations.RangeMaximum.maxT_le (Foundations.RangeMaximum.le_maxT_l X _)
            (le_trans (le_congr hj_eq (.eqRefl _) (le_refl _))
              (Foundations.RangeMaximum.le_maxT_r X _)))
        have hr := (hcol_at t Eexp (pairT N₀ z) (pairT (two + N₀) param)).eqTrans
          ((inst2_offB_pair col t (two + N₀) param).eqTrans
            ((initial_column B X Y ((two + N₀) + t) w).eqTrans
              (Combinatorics.BinomialTheorem.congrPw
                (congrInst2 B hj_eq (.eqRefl w))
                (congrMonus (congrAp2 quoF (.eqRefl (X * Y)) hmax_eq) (.eqRefl X)))))
        have hBss_pos := le_congr (.eqRefl one) (congrInst2 B hj_eq (.eqRefl w)) hBj_pos
        have hstep1 := le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw W hsel)
        have hstep2 := pw_le_pw_exp hBss_pos (width_anti (Y := Y) hx hss_le_M)
        exact le_congr hl.eqSymm hr.eqSymm (le_trans hstep1 hstep2)
      · ipra_derive [miss := mem_neg_iff.mpr hg, hBj_pos]
        have hsf := selectedPrimeFactor_nat_eq_one_of_bit (eqb_of_ne miss)
        have hl := (hpow_at t Eexp (pairT N₀ z) (pairT (two + N₀) param)).eqTrans
          ((Combinatorics.BinomialTheorem.congrPw
            ((inst2_offB_pair selF t N₀ z).eqTrans hsf) (.eqRefl Eexp)).eqTrans
            (pw_base_one Eexp))
        exact le_congr hl.eqSymm
          ((hcol_at t Eexp (pairT N₀ z) (pairT (two + N₀) param)).eqTrans
            ((inst2_offB_pair col t (two + N₀) param).eqTrans
              (initial_column B X Y ((two + N₀) + t) w))).eqSymm
          (pw_one_le hBj_pos _))
  have hpow_eq : (ap2 (prodF powBody) (monus N₁ N₀) bigZ ≐
      pw (windowSelectedProduct natEulerTable G N₀ N₁ z) Eexp) ∈ theory D x := by
    have hp := of_derivation (M := D) (x := x) .nil
      (prod_pw_const (offB selF) (monus N₁ N₀) (pairT N₀ z) Eexp)
    have hcongr : (ap2 (prodF powBody) (monus N₁ N₀) bigZ ≐
        ap2 (prodF (pw (Syn.subst ![var 0, sndT (var 1)] (offB selF)) (fstT (var 1))))
          (monus N₁ N₀) (pairT Eexp (pairT N₀ z))) ∈ theory D x := by
      ipra_derive []
      refine prod_congr_bounded powBody
        (pw (Syn.subst ![var 0, sndT (var 1)] (offB selF)) (fstT (var 1)))
        bigZ (pairT Eexp (pairT N₀ z)) (monus N₁ N₀) (.allImpI ?_)
      simp only [bigZ, shift_pairT]
      exact (hpow_at (var 0) (Syn.shift Eexp) (pairT (Syn.shift N₀) (Syn.shift z))
        (pairT (Syn.shift (two + N₀)) (Syn.shift param))).eqTrans (by
          simp only [inst2, pw, subst_ap2, subst_fstT, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact (Combinatorics.BinomialTheorem.congrPw
            (inst2_snd_pair_nat (offB selF) (var 0) (Syn.shift Eexp)
              (pairT (Syn.shift N₀) (Syn.shift z)))
            (fst_pair (Syn.shift Eexp) (pairT (Syn.shift N₀) (Syn.shift z)))).eqSymm)
    ipra_derive [hp, hcongr]
    exact hcongr.eqTrans hp.eqSymm
  have hcol_eq : (ap2 (prodF colLift) (monus N₁ N₀) bigZ ≐
      ap2 (prodF (offB col)) (monus (two + N₁) (two + N₀)) (pairT (two + N₀) param)) ∈
      theory D x := by
    have hc : (ap2 (prodF colLift) (monus N₁ N₀) bigZ ≐
        ap2 (prodF (offB col)) (monus N₁ N₀) (pairT (two + N₀) param)) ∈ theory D x := by
      ipra_derive []
      refine prod_congr_bounded colLift (offB col) bigZ (pairT (two + N₀) param) (monus N₁ N₀)
        (.allImpI ?_)
      simp only [bigZ, shift_pairT]
      exact hcol_at (var 0) (Syn.shift Eexp) (pairT (Syn.shift N₀) (Syn.shift z))
        (pairT (Syn.shift (two + N₀)) (Syn.shift param))
    ipra_derive [h01, hc]
    exact hc.eqTrans (congrAp2 (prodF (offB col)) (monus_two_add_eq h01).eqSymm (.eqRefl _))
  ipra_derive [hraw, hpow_eq, hcol_eq]
  exact le_congr hpow_eq hcol_eq hraw

/-- Global `remaining` embedding of `natEuler_window_pow_le_sub_column`. -/
theorem natEuler_window_pow_le_remaining {D : PRAModel} {x : D.V} (G B : PTm 2)
    {X Y N₀ N₁ M K z w : PTm 1} (hx : le one X ∈ theory D x)
    (h01 : le N₀ N₁ ∈ theory D x) (h1M : le (two + N₁) (succ M) ∈ theory D x)
    (hMY : le M Y ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) K) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (K * width X Y M))
      (remaining B X Y X w) ∈ theory D x := by
  let col : PTm 2 := column B
  let param : PTm 1 := layerInput X Y (pairT X w)
  have h1Y : le (two + N₁) (succ Y) ∈ theory D x := by
    ipra_derive [h1M, hMY]
    exact le_trans h1M (Order.succ_le_succ hMY)
  have h01' : le (two + N₀) (two + N₁) ∈ theory D x := by
    ipra_derive [h01]; exact add_le_add_left two h01
  have h0Y : le (two + N₀) (succ Y) ∈ theory D x := by
    ipra_derive [h01', h1Y]; exact le_trans h01' h1Y
  have hsub := natEuler_window_pow_le_sub_column G B (Y := Y) hx h01 h1M
    (fun j hj _ => hB_pos j (by ipra_derive [hj, h1Y]; exact lt_of_lt_of_le hj h1Y)) hB_sel
  have hcol_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 col j param) ∈ theory D x := by
    intro j hj
    have hbj := hB_pos j hj
    ipra_derive [hbj]
    exact le_congr (.eqRefl one) (initial_column B X Y j w).eqSymm
      (pw_one_le hbj (width X Y j))
  have hpre_pos := product_one_le_nat col (two + N₀) param (fun j hj =>
    hcol_pos j (by ipra_derive [hj, h0Y]; exact lt_of_lt_of_le hj h0Y))
  have htail_pos := product_one_le_nat (offB col) (monus (succ Y) (two + N₁))
    (pairT (two + N₁) param) (fun j hj => by
      have hlt : lt ((two + N₁) + j) (succ Y) ∈ theory D x := by
        ipra_derive [h1Y, hj]
        exact lt_congr (.eqRefl _) (eq_add_of_le h1Y).eqSymm
          (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (two + N₁) hj))
      have hc := hcol_pos ((two + N₁) + j) hlt
      ipra_derive [hc]
      exact le_congr (.eqRefl one) (inst2_offB_pair col j (two + N₁) param).eqSymm hc)
  have hmid_le : le (ap2 (prodF (offB col)) (monus (two + N₁) (two + N₀)) (pairT (two + N₀) param))
      (remaining B X Y X w) ∈ theory D x := by
    ipra_derive [h01', h1Y, hpre_pos, htail_pos]
    have s1 := prod_split_of_le col (x := param) h1Y
    have s0 := prod_split_of_le col (x := param) h01'
    have hmid_eq := s1.eqTrans (congrMul s0 (.eqRefl _))
    let mid := ap2 (prodF (offB col)) (monus (two + N₁) (two + N₀)) (pairT (two + N₀) param)
    have h1 := le_congr (one_mul mid) (.eqRefl _) (mul_le_mul_right mid hpre_pos)
    have h2 := le_congr (Common.mul_one_right (ap2 (prodF col) (two + N₀) param * mid)) (.eqRefl _)
      (mul_le_mul_left (ap2 (prodF col) (two + N₀) param * mid) htail_pos)
    exact le_congr (.eqRefl _) hmid_eq.eqSymm (le_trans h1 h2)
  ipra_derive [hsub, hmid_le]
  exact le_trans hsub hmid_le

/-- Layer-product form of `natEuler_window_pow_le_remaining`. -/
theorem natEuler_window_pow_le_layers {D : PRAModel} {x : D.V} (G B : PTm 2)
    {X Y N₀ N₁ M K z w : PTm 1} (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (h01 : le N₀ N₁ ∈ theory D x) (h1M : le (two + N₁) (succ M) ∈ theory D x)
    (hMY : le M Y ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) K) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (K * width X Y M))
      (ap2 (prodF (layer B)) (monus Y X) (layerInput X Y w)) ∈ theory D x := by
  have hrem := natEuler_window_pow_le_remaining G B hx h01 h1M hMY hB_pos hB_sel
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers B X Y w hx hxy) hrem

/-- **Exact degree-canceling bound**: when `B` carries multiplicity `K = two * m`
on selected primes in `[N₀, N₁)`, the degree factor `2 * m` cancels completely against
`complementary_window_doubling_product_lower`, yielding
`2^{X₀ * E * width X Y M} ≤ remaining B X Y X w`. -/
theorem natEuler_complementary_doubling_le_remaining_exact {D : PRAModel} {x : D.V}
    {H S G B : PTm 2} {X Y N₀ N₁ M z w m X₀ E L₀ L₁ A₀ A₁ B₀ B₁ : PTm 1}
    (hx : le one X ∈ theory D x) (cut : le N₀ N₁ ∈ theory D x)
    (h1M : le (two + N₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hX₀ : le one X₀ ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (hC_pos : le one (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) ∈ theory D x)
    (hdoub : le (two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀)) L₁ ∈ theory D x)
    (h_large : le (two * X₀) (succ N₀) ∈ theory D x)
    (h_dyadic : le (pw two E) (two + N₀) ∈ theory D x)
    (cover : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (low_H₁ : le (L₁ * pw (denominator natEulerTable N₁ z) m)
      (A₁ * pw (weight natEulerTable H N₁ z) m) ∈ theory D x)
    (up_H₀ : le (pw (weight natEulerTable H N₀ z) m)
      (B₀ * L₀ * pw (denominator natEulerTable N₀ z) m) ∈ theory D x)
    (up_S₁ : le (pw (weight natEulerTable S N₁ z) (two * m))
      (B₁ * L₁ * pw (denominator natEulerTable N₁ z) (two * m)) ∈ theory D x)
    (low_S₀ : le (L₀ * pw (denominator natEulerTable N₀ z) (two * m))
      (A₀ * pw (weight natEulerTable S N₀ z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (X₀ * E * width X Y M)) (remaining B X Y X w) ∈ theory D x := by
  have h2 := complementary_window_doubling_product_lower natEulerTable cut hX₀ hL₀ hL₁ hC_pos hdoub
    (fun i _ hge => by ipra_derive [h_large, hge]; exact large_base_natEuler_of_le h_large hge)
    (fun i _ hge => by ipra_derive [h_dyadic, hge]; exact dyadic_floor_natEuler_of_le h_dyadic hge)
    cover low_H₁ up_H₀ up_S₁ low_S₀
  have hrem := natEuler_window_pow_le_remaining G B (K := two * m) hx cut h1M hMY hB_pos hB_sel
  ipra_derive [h2, hrem]
  have h1 := le_congr
    (show [le (pw two (X₀ * E)) (pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (two * m)),
        le (pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (two * m * width X Y M))
          (remaining B X Y X w)] ⊢[PRAAx]
      pw (pw two (X₀ * E)) (width X Y M) ≐ pw two (X₀ * E * width X Y M) by ipra_pow_eq)
    (show [le (pw two (X₀ * E)) (pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (two * m)),
        le (pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (two * m * width X Y M))
          (remaining B X Y X w)] ⊢[PRAAx]
      pw (pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (two * m)) (width X Y M) ≐
        pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (two * m * width X Y M) by ipra_pow_eq)
    (pw_le_pw (width X Y M) h2)
  exact le_trans h1 hrem

/-- Layer-product form of `natEuler_complementary_doubling_le_remaining_exact`. -/
theorem natEuler_complementary_doubling_le_layers_exact {D : PRAModel} {x : D.V}
    {H S G B : PTm 2} {X Y N₀ N₁ M z w m X₀ E L₀ L₁ A₀ A₁ B₀ B₁ : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x) (cut : le N₀ N₁ ∈ theory D x)
    (h1M : le (two + N₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hX₀ : le one X₀ ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (hC_pos : le one (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) ∈ theory D x)
    (hdoub : le (two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀)) L₁ ∈ theory D x)
    (h_large : le (two * X₀) (succ N₀) ∈ theory D x)
    (h_dyadic : le (pw two E) (two + N₀) ∈ theory D x)
    (cover : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (low_H₁ : le (L₁ * pw (denominator natEulerTable N₁ z) m)
      (A₁ * pw (weight natEulerTable H N₁ z) m) ∈ theory D x)
    (up_H₀ : le (pw (weight natEulerTable H N₀ z) m)
      (B₀ * L₀ * pw (denominator natEulerTable N₀ z) m) ∈ theory D x)
    (up_S₁ : le (pw (weight natEulerTable S N₁ z) (two * m))
      (B₁ * L₁ * pw (denominator natEulerTable N₁ z) (two * m)) ∈ theory D x)
    (low_S₀ : le (L₀ * pw (denominator natEulerTable N₀ z) (two * m))
      (A₀ * pw (weight natEulerTable S N₀ z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (X₀ * E * width X Y M))
      (ap2 (prodF (layer B)) (monus Y X) (layerInput X Y w)) ∈ theory D x := by
  have hrem := natEuler_complementary_doubling_le_remaining_exact hx cut h1M hMY hX₀ hL₀ hL₁
    hC_pos hdoub h_large h_dyadic cover low_H₁ up_H₀ up_S₁ low_S₀ hB_pos hB_sel
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers B X Y w hx hxy) hrem

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
