import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DisjointWindowReciprocalBounds

/-! # Arbitrary-length schedule accumulation inside `ReciprocalWindow.remaining`

Lifts the disjoint-pair accumulation of `DisjointWindowReciprocalBounds` to
arbitrary-length (possibly nonstandard) schedules `S : PTm 1` via
`Foundations.GeneratedModels.TermHull.term_induction`, yielding additive
dyadic-exponent lower bounds on `ReciprocalWindow.remaining` and
`ReciprocalWindow.layer` with exact `2 · m` cancellation on `natEulerTable`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation mem_imp_iff)
open GeneratedModels.TermHull (term_induction subst_qf)
open ModelCompleteness (PRAModel)
open ReciprocalWindow (width column layer layerInput remaining product_layers)
open WeightedSelection (base denominator weight selected)

-- ============================================================================
-- Section 1: Bounded model-point induction and monotone schedules
-- ============================================================================

/-- Bounded quantifier-free induction along unary terms up to `S` at a model point. -/
theorem term_induction_upto (D : PRAModel) (x : D.V) (ψ : Fm PTm 2) (q : ψ.QF) (S : PTm 1)
    (hbase : ψ.subst (Syn.inst zero) ∈ theory D x)
    (hstep : ∀ t : PTm 1, lt t S ∈ theory D x →
      ψ.subst (Syn.inst t) ∈ theory D x → ψ.subst (Syn.inst (succ t)) ∈ theory D x) :
    ψ.subst (Syn.inst S) ∈ theory D x := by
  let φ : Fm PTm 2 := le (var 0) (Syn.shift S) ⟶ ψ
  have hbase' : φ.subst (Syn.inst zero) ∈ theory D x := by
    rw [Fm.subst_imp, subst_le, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, mem_imp_iff]
    intro _; exact hbase
  have hstep' : ∀ t : PTm 1, φ.subst (Syn.inst t) ∈ theory D x →
      φ.subst (Syn.inst (succ t)) ∈ theory D x := by
    intro t ht
    rw [Fm.subst_imp, subst_le, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, mem_imp_iff]
      at ht ⊢
    intro hlt
    have hle : le t S ∈ theory D x := by
      ipra_derive [hlt]; exact le_trans (le_succ_self t) hlt
    exact hstep t hlt (ht hle)
  have hres := term_induction D x φ ⟨trivial, q⟩ hbase' hstep' S
  rw [Fm.subst_imp, subst_le, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, mem_imp_iff] at hres
  exact hres (of_derivation .nil (le_refl S))

/-- For a step-monotone schedule `u` on `[0, S)`, `u(0) ≤ u(t)` for all `t ≤ S`. -/
theorem schedule_zero_le {D : PRAModel} {x : D.V} (u : PTm 2) {S t z_u : PTm 1}
    (htS : le t S ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x) :
    le (inst2 u zero z_u) (inst2 u t z_u) ∈ theory D x := by
  let ψ : Fm PTm 2 := le (Syn.shift (inst2 u zero z_u)) (inst2 u (var 0) (Syn.shift z_u))
  have h := term_induction_upto D x ψ trivial t
    (by
      simp only [ψ, subst_le, Syn.subst_inst_shift, subst_inst2, Syn.subst_var, Syn.inst_zero]
      exact of_derivation .nil (le_refl _))
    (fun k hk ih => by
      simp only [ψ, subst_le, Syn.subst_inst_shift, subst_inst2, Syn.subst_var, Syn.inst_zero]
        at ih ⊢
      have hkS : lt k S ∈ theory D x := by
        ipra_derive [hk, htS]; exact lt_of_lt_of_le hk htS
      have hstep := hmono k hkS
      ipra_derive [ih, hstep]
      exact le_trans ih hstep)
  simpa only [ψ, subst_le, Syn.subst_inst_shift, subst_inst2, Syn.subst_var, Syn.inst_zero] using h

/-- For a step-monotone schedule `u` on `[0, S)`, `u(t) ≤ u(S)` for all `t ≤ S`. -/
theorem schedule_le_top {D : PRAModel} {x : D.V} (u : PTm 2) {S t z_u : PTm 1}
    (htS : le t S ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x) :
    le (inst2 u t z_u) (inst2 u S z_u) ∈ theory D x := by
  let d : PTm 1 := monus S t
  let ψ : Fm PTm 2 :=
    le (Syn.shift (inst2 u t z_u)) (inst2 u (Syn.shift t + var 0) (Syn.shift z_u))
  have h := term_induction_upto D x ψ trivial d
    (by
      simp only [ψ, subst_le, Syn.subst_inst_shift, subst_inst2, PTm.subst_add, Syn.subst_var,
        Syn.inst_zero]
      ipra_derive []
      exact le_congr (.eqRefl _) (congrInst2 u (add_zero t).eqSymm (.eqRefl z_u)) (le_refl _))
    (fun k hk ih => by
      simp only [ψ, subst_le, Syn.subst_inst_shift, subst_inst2, PTm.subst_add, Syn.subst_var,
        Syn.inst_zero] at ih ⊢
      have hkS : lt (t + k) S ∈ theory D x := by
        ipra_derive [htS, hk]
        exact lt_congr (.eqRefl _) (eq_add_of_le htS).eqSymm
          (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left t hk))
      have hstep := hmono (t + k) hkS
      ipra_derive [ih, hstep]
      exact le_trans ih (le_congr (.eqRefl _)
        (congrInst2 u (add_succ t k).eqSymm (.eqRefl z_u)) hstep))
  simp only [ψ, subst_le, Syn.subst_inst_shift, subst_inst2, PTm.subst_add, Syn.subst_var,
    Syn.inst_zero] at h
  ipra_derive [h, htS]
  exact le_congr (.eqRefl _) (congrInst2 u (eq_add_of_le htS).eqSymm (.eqRefl z_u)) h

-- ============================================================================
-- Section 2: Degenerate and single-subwindow `windowRemaining` lemmas
-- ============================================================================

theorem windowRemaining_empty {D : PRAModel} {x : D.V} (B : PTm 2) (X Y J w : PTm 1) :
    (windowRemaining B X Y J J w ≐ one) ∈ theory D x := by
  ipra_derive []
  exact (congrAp2 (prodF (offB (column B))) (le_refl J) (.eqRefl _)).eqTrans
    (prod_zero (offB (column B)) (pairT J (layerInput X Y (pairT X w))))

theorem windowRemaining_sub_le_remaining {D : PRAModel} {x : D.V} (B : PTm 2)
    {X Y J₀ J₁ w : PTm 1} (h01 : le J₀ J₁ ∈ theory D x) (h1Y : le J₁ (succ Y) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x) :
    le (windowRemaining B X Y J₀ J₁ w) (remaining B X Y X w) ∈ theory D x := by
  have hpair := windowRemaining_disjoint_pair_le_remaining B (X := X) (Y := Y)
    h01 (of_derivation .nil (le_refl J₁)) (of_derivation .nil (le_refl J₁)) h1Y hB_pos
  have hemp := windowRemaining_empty (D := D) (x := x) B X Y J₁ w
  ipra_derive [hpair, hemp]
  exact le_congr ((congrMul (.eqRefl _) hemp).eqTrans (Common.mul_one_right _)) (.eqRefl _) hpair

-- ============================================================================
-- Section 3: Arbitrary-length schedule accumulation
-- ============================================================================

/-- Multiplicative schedule accumulation into `windowRemaining B X Y (u 0) (u S) w`. -/
theorem windowRemaining_of_schedule_prod_le {D : PRAModel} {x : D.V} (B u shell : PTm 2)
    {X Y S z_u z_s w : PTm 1}
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hB_pos : ∀ j, lt j (inst2 u S z_u) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hshell : ∀ k, lt k S ∈ theory D x →
      le (inst2 shell k z_s)
        (windowRemaining B X Y (inst2 u k z_u) (inst2 u (succ k) z_u) w) ∈ theory D x) :
    le (ap2 (prodF shell) S z_s)
      (windowRemaining B X Y (inst2 u zero z_u) (inst2 u S z_u) w) ∈ theory D x := by
  let J₀ : PTm 1 := inst2 u zero z_u
  let param : PTm 1 := layerInput X Y (pairT X w)
  let ψ : Fm PTm 2 :=
    le (ap2 (prodF shell) (var 0) (Syn.shift z_s))
      (ap2 (prodF (offB (column B)))
        (monus (inst2 u (var 0) (Syn.shift z_u)) (Syn.shift J₀))
        (pairT (Syn.shift J₀) (Syn.shift param)))
  have h := term_induction_upto D x ψ trivial S
    (by
      simp only [ψ, subst_le, subst_ap2, subst_pairT, subst_inst2, PTm.subst_monus,
        Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
      have hemp := windowRemaining_empty (D := D) (x := x) B X Y J₀ w
      ipra_derive [hemp]
      exact le_congr (prod_zero shell z_s).eqSymm hemp.eqSymm (le_refl one))
    (fun k hk ih => by
      simp only [ψ, subst_le, subst_ap2, subst_pairT, subst_inst2, PTm.subst_monus,
        Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] at ih ⊢
      have hk_le : le k S ∈ theory D x := by
        ipra_derive [hk]; exact le_trans (le_succ_self k) hk
      have hu0_k := schedule_zero_le u hk_le hmono
      have huk_sk := hmono k hk
      have huk_S := schedule_le_top u hk_le hmono
      have hsp := windowRemaining_split B (X := X) (Y := Y) hu0_k huk_sk
        (fun j hj => hB_pos j (by ipra_derive [hj, huk_S]; exact lt_of_lt_of_le hj huk_S))
      have hsh := hshell k hk
      ipra_derive [ih, hsh, hsp]
      exact le_congr (prod_succ' shell k z_s).eqSymm hsp.eqSymm (Common.mul_le_mul ih hsh))
  simp only [ψ, subst_le, subst_ap2, subst_pairT, subst_inst2, PTm.subst_monus,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] at h
  exact h

theorem remaining_of_schedule_prod_le {D : PRAModel} {x : D.V} (B u shell : PTm 2)
    {X Y S z_u z_s w : PTm 1}
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (inst2 u S z_u) (succ Y) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hshell : ∀ k, lt k S ∈ theory D x →
      le (inst2 shell k z_s)
        (windowRemaining B X Y (inst2 u k z_u) (inst2 u (succ k) z_u) w) ∈ theory D x) :
    le (ap2 (prodF shell) S z_s) (remaining B X Y X w) ∈ theory D x := by
  have h0S := schedule_zero_le u (of_derivation .nil (le_refl S)) hmono
  have hw := windowRemaining_of_schedule_prod_le B u shell hmono
    (fun j hj => hB_pos j (by ipra_derive [hj, hSY]; exact lt_of_lt_of_le hj hSY)) hshell
  have hsub := windowRemaining_sub_le_remaining B (X := X) (Y := Y) h0S hSY hB_pos
  ipra_derive [hw, hsub]; exact le_trans hw hsub

theorem layers_of_schedule_prod_le {D : PRAModel} {x : D.V} (B u shell : PTm 2)
    {X Y S z_u z_s w : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (inst2 u S z_u) (succ Y) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hshell : ∀ k, lt k S ∈ theory D x →
      le (inst2 shell k z_s)
        (windowRemaining B X Y (inst2 u k z_u) (inst2 u (succ k) z_u) w) ∈ theory D x) :
    le (ap2 (prodF shell) S z_s)
      (ap2 (prodF (layer B)) (monus Y X) (layerInput X Y w)) ∈ theory D x := by
  have hrem := remaining_of_schedule_prod_le B u shell hmono hSY hB_pos hshell
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers B X Y w hx hxy) hrem

/-- Additive dyadic-exponent schedule accumulation into `windowRemaining`. -/
theorem windowRemaining_of_schedule_dyadic_sum_le {D : PRAModel} {x : D.V} (B u gain : PTm 2)
    {X Y S z_u z_g w : PTm 1}
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hB_pos : ∀ j, lt j (inst2 u S z_u) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hgain : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 gain k z_g))
        (windowRemaining B X Y (inst2 u k z_u) (inst2 u (succ k) z_u) w) ∈ theory D x) :
    le (pw two (ap2 (sumF gain) S z_g))
      (windowRemaining B X Y (inst2 u zero z_u) (inst2 u S z_u) w) ∈ theory D x := by
  let g' : PTm 2 := inst2 gain (var 0) (sndT (var 1))
  let shell : PTm 2 := pw (fstT (var 1)) g'
  have hprod := windowRemaining_of_schedule_prod_le B u shell (z_s := pairT two z_g) hmono hB_pos
    (fun k hk => by
      have hg := hgain k hk
      ipra_derive [hg]
      have hsh : [le (pw two (inst2 gain k z_g))
          (windowRemaining B X Y (inst2 u k z_u) (inst2 u (succ k) z_u) w)] ⊢[PRAAx]
          inst2 shell k (pairT two z_g) ≐ pw two (inst2 gain k z_g) := by
        have harg : (fun i : Fin 2 =>
            Syn.subst ![k, pairT two z_g] (![var 0, sndT (var 1)] i)) =
            ![k, sndT (pairT two z_g)] := by funext i; fin_cases i <;> simp
        simp only [shell, g', inst2, pw, subst_ap2, subst_fstT, Syn.subst_subst, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [harg]
        exact Combinatorics.BinomialTheorem.congrPw (fst_pair two z_g)
          (congrInst2 gain (.eqRefl k) (snd_pair two z_g))
      exact le_congr hsh.eqSymm (.eqRefl _) hg)
  have hp := of_derivation (M := D) (x := x) .nil
    (prod_pw_pair_eq_pw_sum (two : PTm 1) gain S z_g)
  ipra_derive [hprod, hp]
  exact le_congr hp (.eqRefl _) hprod

theorem remaining_of_schedule_dyadic_sum_le {D : PRAModel} {x : D.V} (B u gain : PTm 2)
    {X Y S z_u z_g w : PTm 1}
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (inst2 u S z_u) (succ Y) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hgain : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 gain k z_g))
        (windowRemaining B X Y (inst2 u k z_u) (inst2 u (succ k) z_u) w) ∈ theory D x) :
    le (pw two (ap2 (sumF gain) S z_g)) (remaining B X Y X w) ∈ theory D x := by
  have h0S := schedule_zero_le u (of_derivation .nil (le_refl S)) hmono
  have hw := windowRemaining_of_schedule_dyadic_sum_le B u gain hmono
    (fun j hj => hB_pos j (by ipra_derive [hj, hSY]; exact lt_of_lt_of_le hj hSY)) hgain
  have hsub := windowRemaining_sub_le_remaining B (X := X) (Y := Y) h0S hSY hB_pos
  ipra_derive [hw, hsub]; exact le_trans hw hsub

theorem layers_of_schedule_dyadic_sum_le {D : PRAModel} {x : D.V} (B u gain : PTm 2)
    {X Y S z_u z_g w : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (inst2 u S z_u) (succ Y) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hgain : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 gain k z_g))
        (windowRemaining B X Y (inst2 u k z_u) (inst2 u (succ k) z_u) w) ∈ theory D x) :
    le (pw two (ap2 (sumF gain) S z_g))
      (ap2 (prodF (layer B)) (monus Y X) (layerInput X Y w)) ∈ theory D x := by
  have hrem := remaining_of_schedule_dyadic_sum_le B u gain hmono hSY hB_pos hgain
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers B X Y w hx hxy) hrem

/-- **Exact degree-canceling schedule bound**: lifts any nondecreasing
`natEulerTable` slot schedule `u` of arbitrary length `S` with per-shell doubling
bounds at weight `two * m` into `remaining B X Y X w`. -/
theorem natEuler_schedule_doubling_le_remaining_exact {D : PRAModel} {x : D.V}
    (G B u M_sched X_sched E_sched gain : PTm 2)
    {X Y S z_u z_g z w m : PTm 1}
    (hx : le one X ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (two + inst2 u S z_u) (succ Y) ∈ theory D x)
    (hcap : ∀ k, lt k S ∈ theory D x →
      le (two + inst2 u (succ k) z_u) (succ (inst2 M_sched k z_g)) ∈ theory D x)
    (hgain_eq : ∀ k, lt k S ∈ theory D x →
      (inst2 gain k z_g ≐
        inst2 X_sched k z_g * inst2 E_sched k z_g * width X Y (inst2 M_sched k z_g)) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 X_sched k z_g * inst2 E_sched k z_g))
        (pw (windowSelectedProduct natEulerTable G (inst2 u k z_u) (inst2 u (succ k) z_u) z)
          (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 u S z_u) ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (ap2 (sumF gain) S z_g)) (remaining B X Y X w) ∈ theory D x := by
  let uTwo : PTm 2 := two + u
  have huTwo_at : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (t zv : PTm k),
      Δ ⊢[PRAAx] inst2 uTwo t zv ≐ two + inst2 u t zv := by
    intro k Δ t zv
    simp only [uTwo, inst2, PTm.subst_add, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact .eqRefl _
  refine remaining_of_schedule_dyadic_sum_le B uTwo gain (X := X) (Y := Y) (S := S)
    (z_u := z_u) (z_g := z_g) (w := w) ?_ ?_ hB_pos ?_
  · intro k hk
    have hm := hmono k hk
    ipra_derive [hm]
    exact le_congr (huTwo_at k z_u).eqSymm (huTwo_at (succ k) z_u).eqSymm (add_le_add_left two hm)
  · ipra_derive [hSY]
    exact le_congr (huTwo_at S z_u).eqSymm (.eqRefl _) hSY
  · intro k hk
    have h01 := hmono k hk
    have hk1_le : le (succ k) S ∈ theory D x := hk
    have huk1_S := schedule_le_top u hk1_le hmono
    have h1Y : le (two + inst2 u (succ k) z_u) (succ Y) ∈ theory D x := by
      ipra_derive [huk1_S, hSY]; exact le_trans (add_le_add_left two huk1_S) hSY
    have hrem := natEuler_window_pow_le_windowRemaining G B (Y := Y) (K := two * m) hx h01 (hcap k hk)
      (fun j hj _ => hB_pos j (by ipra_derive [hj, h1Y]; exact lt_of_lt_of_le hj h1Y))
      (fun i hi _ hsel => hB_sel i (by ipra_derive [hi, huk1_S]; exact lt_of_lt_of_le hi huk1_S) hsel)
    have hd := hdoub k hk
    have hge := hgain_eq k hk
    ipra_derive [hd, hrem, hge]
    let Q := windowSelectedProduct natEulerTable G (inst2 u k z_u) (inst2 u (succ k) z_u) z
    let W := width X Y (inst2 M_sched k z_g)
    let XE := inst2 X_sched k z_g * inst2 E_sched k z_g
    have h1 := le_congr
      (show [le (pw two XE) (pw Q (two * m)),
          le (pw Q (two * m * W)) (windowRemaining B X Y (two + inst2 u k z_u) (two + inst2 u (succ k) z_u) w),
          inst2 gain k z_g ≐ XE * W] ⊢[PRAAx]
        pw (pw two XE) W ≐ pw two (XE * W) by ipra_pow_eq)
      (show [le (pw two XE) (pw Q (two * m)),
          le (pw Q (two * m * W)) (windowRemaining B X Y (two + inst2 u k z_u) (two + inst2 u (succ k) z_u) w),
          inst2 gain k z_g ≐ XE * W] ⊢[PRAAx]
        pw (pw Q (two * m)) W ≐ pw Q (two * m * W) by ipra_pow_eq)
      (pw_le_pw W hd)
    have h2 := le_trans h1 hrem
    exact le_congr (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hge.eqSymm)
      (by
        unfold windowRemaining
        exact congrAp2 (prodF (offB (column B)))
          (congrMonus (huTwo_at (succ k) z_u).eqSymm (huTwo_at k z_u).eqSymm)
          (congrPairT (huTwo_at k z_u).eqSymm (.eqRefl _)))
      h2

/-- Layer-product form of `natEuler_schedule_doubling_le_remaining_exact`. -/
theorem natEuler_schedule_doubling_le_layers_exact {D : PRAModel} {x : D.V}
    (G B u M_sched X_sched E_sched gain : PTm 2)
    {X Y S z_u z_g z w m : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (two + inst2 u S z_u) (succ Y) ∈ theory D x)
    (hcap : ∀ k, lt k S ∈ theory D x →
      le (two + inst2 u (succ k) z_u) (succ (inst2 M_sched k z_g)) ∈ theory D x)
    (hgain_eq : ∀ k, lt k S ∈ theory D x →
      (inst2 gain k z_g ≐
        inst2 X_sched k z_g * inst2 E_sched k z_g * width X Y (inst2 M_sched k z_g)) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 X_sched k z_g * inst2 E_sched k z_g))
        (pw (windowSelectedProduct natEulerTable G (inst2 u k z_u) (inst2 u (succ k) z_u) z)
          (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 u S z_u) ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (ap2 (sumF gain) S z_g))
      (ap2 (prodF (layer B)) (monus Y X) (layerInput X Y w)) ∈ theory D x := by
  have hrem := natEuler_schedule_doubling_le_remaining_exact G B u M_sched X_sched E_sched gain
    hx hmono hSY hcap hgain_eq hdoub hB_pos hB_sel
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers B X Y w hx hxy) hrem

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
