import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ComplementarySplitEstimates

/-! # Prime count and product lower bounds from complementary Euler windows

Converts lower bounds on the complementary/inert Euler weight
`windowWeight U G N₀ N₁ z / windowDenominator U N₀ N₁ z` into quantitative
lower bounds on the number of selected primes `windowSelectedCount G N₀ N₁ z`
and their product `windowSelectedProduct U G N₀ N₁ z` in `[N₀, N₁)`.

Includes the quantifier-free, fraction-free telescoping inequality
`(b + 1)^X ≤ 2 · b^X` for all `1 ≤ X` and `2 · X ≤ b`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_neg_iff of_derivation)
open ModelCompleteness (PRAModel)
open WeightedSelection (base denominator weight selected product_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inst2_snd_pair (f : PTm 2) (j a b : PTm n) :
    Γ ⊢[PRAAx]
      Syn.subst ![j, pairT a b] (Syn.subst ![var 0, sndT (var 1)] f) ≐ inst2 f j b := by
  have harg : (fun i : Fin 2 => Syn.subst ![j, pairT a b] (![var 0, sndT (var 1)] i)) =
      ![j, sndT (pairT a b)] := by
    funext i; fin_cases i <;> simp
  simp only [Syn.subst_subst]
  rw [harg]
  exact congrInst2 f (.eqRefl j) (snd_pair a b)

private theorem one_pw_local (X : PTm n) : Γ ⊢[PRAAx] pw one X ≐ one := by
  ipra_induct X using [subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  · exact pw_zero one
  · ipra_step [ih] using [subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    ipra_scope k _ Δ
    exact (pw_succ one k).eqTrans ((congrMul ih (.eqRefl one)).eqTrans (one_mul one))

-- ============================================================================
-- Section 1: Finite product/power identities and telescoping (b+1)^X ≤ 2·b^X
-- ============================================================================

/-- `∏_{j < M} (fst z)^{g(j, snd z)} = (fst z)^{∑_{j < M} g(j, snd z)}`. -/
theorem prod_pw_eq_pw_sum (g : PTm 2) (M z : PTm n) :
    let g' : PTm 2 := inst2 g (var 0) (sndT (var 1))
    let body : PTm 2 := pw (fstT (var 1)) g'
    Γ ⊢[PRAAx] ap2 (prodF body) M z ≐ pw (fstT z) (ap2 (sumF g') M z) := by
  intro g' body
  ipra_induct M using [subst_ap2, subst_fstT]
  · exact (prod_zero body z).eqTrans ((pw_zero (fstT z)).eqSymm.eqTrans
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl _) (sum_zero g' z).eqSymm))
  · ipra_step [ih] using [subst_ap2, subst_fstT]
    ipra_scope k _ Δ shifting [z]
    have hbody : Δ ⊢[PRAAx] inst2 body k z' ≐ pw (fstT z') (inst2 g' k z') := by
      simp only [body, g', inst2, pw, subst_ap2, subst_fstT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact .eqRefl _
    have hl : Δ ⊢[PRAAx] ap2 (prodF body) (succ k) z' ≐
        ap2 (prodF body) k z' * pw (fstT z') (inst2 g' k z') :=
      (prod_succ' body k z').eqTrans (congrMul (.eqRefl _) hbody)
    have hr : Δ ⊢[PRAAx] pw (fstT z') (ap2 (sumF g') (succ k) z') ≐
        pw (fstT z') (ap2 (sumF g') k z') * pw (fstT z') (inst2 g' k z') :=
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl _) (sum_succ' g' k z')).eqTrans
        (pw_add (fstT z') (ap2 (sumF g') k z') (inst2 g' k z'))
    exact hl.eqTrans ((congrMul ih (.eqRefl _)).eqTrans hr.eqSymm)

/-- Specialization of `prod_pw_eq_pw_sum` to `z = pairT P y`:
`∏_{j < M} P^{g(j, y)} = P^{∑_{j < M} g(j, y)}`. -/
theorem prod_pw_pair_eq_pw_sum (P : PTm n) (g : PTm 2) (M y : PTm n) :
    let g' : PTm 2 := inst2 g (var 0) (sndT (var 1))
    let body : PTm 2 := pw (fstT (var 1)) g'
    Γ ⊢[PRAAx] ap2 (prodF body) M (pairT P y) ≐ pw P (ap2 (sumF g) M y) := by
  intro g' body
  have h0 := prod_pw_eq_pw_sum (Γ := Γ) g M (pairT P y)
  have hsum : Γ ⊢[PRAAx] ap2 (sumF g') M (pairT P y) ≐ ap2 (sumF g) M y := by
    refine sum_congr_bounded g' g (pairT P y) y M (.allImpI ?_)
    simp only [shift_pairT]
    exact inst2_snd_pair g (var 0) (Syn.shift P) (Syn.shift y)
  exact h0.eqTrans (Combinatorics.BinomialTheorem.congrPw (fst_pair P y) hsum)

/-- `(∏_{j < M} f(j, y))^X = ∏_{j < M} f(j, y)^X`. -/
theorem prod_pw_const (f : PTm 2) (M y X : PTm n) :
    Γ ⊢[PRAAx] pw (ap2 (prodF f) M y) X ≐
      ap2 (prodF (pw (Syn.subst ![var 0, sndT (var 1)] f) (fstT (var 1)))) M (pairT X y) := by
  let body : PTm 2 := pw (Syn.subst ![var 0, sndT (var 1)] f) (fstT (var 1))
  ipra_induct M using [subst_ap2, subst_pairT]
  · exact (Combinatorics.BinomialTheorem.congrPw (prod_zero f y) (.eqRefl X)).eqTrans
      ((one_pw_local X).eqTrans (prod_zero body (pairT X y)).eqSymm)
  · ipra_step [ih] using [subst_ap2, subst_pairT]
    ipra_scope k _ Δ shifting [y, X]
    have hbody : Δ ⊢[PRAAx] inst2 body k (pairT X' y') ≐ pw (inst2 f k y') X' := by
      simp only [body, inst2, pw, subst_ap2, subst_fstT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Combinatorics.BinomialTheorem.congrPw (inst2_snd_pair f k X' y') (fst_pair X' y')
    have hl : Δ ⊢[PRAAx] pw (ap2 (prodF f) (succ k) y') X' ≐
        pw (ap2 (prodF f) k y') X' * pw (inst2 f k y') X' :=
      (Combinatorics.BinomialTheorem.congrPw (prod_succ' f k y') (.eqRefl X')).eqTrans
        (by ipra_pow_eq)
    have hr : Δ ⊢[PRAAx] ap2 (prodF body) (succ k) (pairT X' y') ≐
        ap2 (prodF body) k (pairT X' y') * pw (inst2 f k y') X' :=
      (prod_succ' body k (pairT X' y')).eqTrans (congrMul (.eqRefl _) hbody)
    exact hl.eqTrans ((congrMul ih (.eqRefl _)).eqTrans hr.eqSymm)

private theorem telescoping_pow_succ_closed :
    ([] : List (Fm PTm 2)) ⊢[PRAAx]
      (le (var 0) (var 1) ⟶
        le (pw (succ (var 1)) (var 0) * monus (var 1) (var 0))
           (pw (var 1) (var 0) * var 1)) := by
  let P : Fm PTm 2 :=
    le (var 0) (var 1) ⟶
      le (pw (succ (var 1)) (var 0) * monus (var 1) (var 0))
         (pw (var 1) (var 0) * var 1)
  have h0 : ([] : List (Fm PTm 1)) ⊢[PRAAx] P.subst (Syn.inst zero) := by
    have hbase : ([] : List (Fm PTm 1)) ⊢[PRAAx]
        le (pw (succ (var 0)) zero * monus (var 0) zero) (pw (var 0) zero * var 0) :=
      le_congr
        ((congrMul (pw_zero _) (monus_zero _)).eqTrans (one_mul _)).eqSymm
        ((congrMul (pw_zero _) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
        (le_refl _)
    have e0 : P.subst (Syn.inst zero) =
        (le zero (var 0) ⟶
          le (pw (succ (var 0)) zero * monus (var 0) zero) (pw (var 0) zero * var 0)) := by
      simp only [P, Fm.subst_imp, subst_le, PTm.subst_mul, PTm.subst_monus, PTm.subst_succ,
        pw, subst_ap2, Syn.subst_var, Syn.inst_zero]
      rfl
    rw [e0]
    exact .impI hbase.wk
  have hstep : [P] ⊢[PRAAx] P.subst (Syn.repl (succ (var 0))) := by
    have e1 : P.subst (Syn.repl (succ (var 0))) =
        (le (succ (var 0)) (var 1) ⟶
          le (pw (succ (var 1)) (succ (var 0)) * monus (var 1) (succ (var 0)))
             (pw (var 1) (succ (var 0)) * var 1)) := by
      simp only [P, Fm.subst_imp, subst_le, PTm.subst_mul, PTm.subst_monus, PTm.subst_succ,
        pw, subst_ap2, Syn.subst_var]
      rfl
    rw [e1]
    refine .impI ?_
    let Δ : List (Fm PTm 2) := [le (succ (var 0)) (var 1), P]
    let j : PTm 2 := var 0
    let bb : PTm 2 := var 1
    let c : PTm 2 := monus bb (succ j)
    have hlt : Δ ⊢[PRAAx] lt j bb := Prf.hyp0
    have hle : Δ ⊢[PRAAx] le j bb := le_trans (le_succ_self j) hlt
    have hih : Δ ⊢[PRAAx] le (pw (succ bb) j * monus bb j) (pw bb j * bb) :=
      (Prf.hyp1 : Δ ⊢[PRAAx] P).impE hle
    have hmon_eq : Δ ⊢[PRAAx] monus bb j ≐ succ c := by
      have h1 : Δ ⊢[PRAAx] j + monus bb j ≐ bb := (eq_add_of_le hle).eqSymm
      have h2 : Δ ⊢[PRAAx] succ j + c ≐ bb := (eq_add_of_le hlt).eqSymm
      have h3 : Δ ⊢[PRAAx] j + succ c ≐ j + monus bb j :=
        (add_succ j c).eqTrans ((succ_add j c).eqSymm.eqTrans (h2.eqTrans h1.eqSymm))
      exact (add_left_cancel h3).eqSymm
    have hih' : Δ ⊢[PRAAx] le (pw (succ bb) j * succ c) (pw bb j * bb) :=
      le_congr (congrMul (.eqRefl _) hmon_eq) (.eqRefl _) hih
    have hc_le : Δ ⊢[PRAAx] le c bb :=
      le_congr (.eqRefl c) (eq_add_of_le hlt).eqSymm (le_add_left c (succ j))
    have hswap : Δ ⊢[PRAAx] le (succ bb * c) (bb * succ c) := by
      have hb1 := succ_eq_add_one (Γ := Δ) bb
      have hc1 := succ_eq_add_one (Γ := Δ) c
      have hl : Δ ⊢[PRAAx] succ bb * c ≐ bb * c + c :=
        (congrMul hb1 (.eqRefl c)).eqTrans (by ipra_ring)
      have hr : Δ ⊢[PRAAx] bb * succ c ≐ bb * c + bb :=
        (congrMul (.eqRefl bb) hc1).eqTrans (by ipra_ring)
      exact le_congr hl.eqSymm hr.eqSymm (add_le_add_left (bb * c) hc_le)
    have hchain1 : Δ ⊢[PRAAx]
        le (pw (succ bb) (succ j) * c) (bb * (pw (succ bb) j * succ c)) := by
      have hl : Δ ⊢[PRAAx] pw (succ bb) (succ j) * c ≐ pw (succ bb) j * (succ bb * c) :=
        (congrMul (pw_succ (succ bb) j) (.eqRefl c)).eqTrans (mul_assoc _ _ _)
      have hr : Δ ⊢[PRAAx] pw (succ bb) j * (bb * succ c) ≐ bb * (pw (succ bb) j * succ c) := by
        ipra_ring
      exact le_congr hl.eqSymm hr (mul_le_mul_left (pw (succ bb) j) hswap)
    have hchain2 : Δ ⊢[PRAAx]
        le (bb * (pw (succ bb) j * succ c)) (pw bb (succ j) * bb) := by
      have hr : Δ ⊢[PRAAx] bb * (pw bb j * bb) ≐ pw bb (succ j) * bb :=
        (mul_assoc bb (pw bb j) bb).eqSymm.eqTrans
          (congrMul ((mul_comm bb (pw bb j)).eqTrans (pw_succ bb j).eqSymm) (.eqRefl bb))
      exact le_congr (.eqRefl _) hr (mul_le_mul_left bb hih')
    exact le_trans hchain1 hchain2
  have hQF : P.QF := ⟨trivial, trivial⟩
  exact ind P hQF h0 hstep

/-- Quantifier-free telescoping inequality: for all `X ≤ b`,
`(b + 1)^X · (b ∸ X) ≤ b^X · b`. -/
theorem telescoping_pow_succ_le (b X : PTm n) (hXb : Γ ⊢[PRAAx] le X b) :
    Γ ⊢[PRAAx] le (pw (succ b) X * monus b X) (pw b X * b) := by
  have hinst := inst (Γ := Γ) telescoping_pow_succ_closed ![X, b]
  simp only [Fm.subst_imp, subst_le, PTm.subst_mul, PTm.subst_monus, PTm.subst_succ,
    pw, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hinst
  exact hinst.impE hXb

/-- For all `1 ≤ X` and `2 · X ≤ b`, `(b + 1)^X ≤ 2 · b^X`. -/
theorem pow_succ_le_two_mul_pow {X b : PTm n}
    (hX : Γ ⊢[PRAAx] le one X) (hb : Γ ⊢[PRAAx] le (two * X) b) :
    Γ ⊢[PRAAx] le (pw (succ b) X) (two * pw b X) := by
  let r : PTm n := monus b X
  have hX_le_b : Γ ⊢[PRAAx] le X b :=
    le_trans (le_congr (one_mul X) (.eqRefl _) (mul_le_mul_right X Common.one_le_two)) hb
  have hrb : Γ ⊢[PRAAx] r + X ≐ b :=
    (add_comm r X).eqTrans (eq_add_of_le hX_le_b).eqSymm
  have hX_le_r : Γ ⊢[PRAAx] le X r := by
    have h2 : Γ ⊢[PRAAx] le (X + X) (r + X) :=
      le_congr (by ipra_ring) hrb.eqSymm hb
    exact le_of_add_le_add_right h2
  have hb_le_2r : Γ ⊢[PRAAx] le b (two * r) :=
    le_congr hrb (by ipra_ring) (add_le_add_left r hX_le_r)
  have hb1 : Γ ⊢[PRAAx] le one b := le_trans hX hX_le_b
  have htel : Γ ⊢[PRAAx] le (pw (succ b) X * r) (pw b X * b) :=
    telescoping_pow_succ_le b X hX_le_b
  have hmul : Γ ⊢[PRAAx] le (pw (succ b) X * (two * r)) (two * pw b X * b) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left two htel)
  exact Common.mul_cancel_le hb1
    (le_trans (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left (pw (succ b) X) hb_le_2r))
      (le_congr (.eqRefl _) (mul_comm _ _) hmul))

-- ============================================================================
-- Section 2: Window selected counts, products, and upper weight bounds
-- ============================================================================

/-- Indicator bit `[F = 0]` matching `WeightedSelection.selected`. -/
def selectedBit (F : PTm 2) : PTm 2 := eqb F zero

/-- Number of selected rows in the window `[N₀, N₁)`. -/
def windowSelectedCount (F : PTm 2) (N₀ N₁ z : PTm 1) : PTm 1 :=
  ap2 (sumF (offB (selectedBit F))) (monus N₁ N₀) (pairT N₀ z)

/-- Equals `succ (base U)` on selected rows (`F = 0`) and `1` elsewhere. -/
def selectedPrimeFactor (U F : PTm 2) : PTm 2 := one + eqb F zero * base U

/-- Product of `succ (base U)` over all selected rows in `[N₀, N₁)`. -/
def windowSelectedProduct (U F : PTm 2) (N₀ N₁ z : PTm 1) : PTm 1 :=
  ap2 (prodF (offB (selectedPrimeFactor U F))) (monus N₁ N₀) (pairT N₀ z)

private theorem inst2_mul_eq (F G : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (F * G) i z ≐ inst2 F i z * inst2 G i z := by
  simp only [inst2, PTm.subst_mul]; exact .eqRefl _

private theorem one_le_inst2_base (U : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 (base U) i z) := by
  simp only [base, inst2, ConciseIPRA.PTm.subst_succ]; exact Common.one_le_succ _

private theorem factor_eq_succ_of_bit {U G : PTm 2} {i z : PTm n}
    (hbit : Γ ⊢[PRAAx] eqb (inst2 G i z) zero ≐ one) :
    Γ ⊢[PRAAx] inst2 (WeightedSelection.factor U G) i z ≐ succ (inst2 (base U) i z) := by
  simp only [WeightedSelection.factor, inst2, PTm.subst_add, subst_eqb,
    ConciseIPRA.PTm.subst_zero]
  exact (congrAdd (.eqRefl _) hbit).eqTrans (succ_eq_add_one _).eqSymm

private theorem factor_eq_base_of_bit {U G : PTm 2} {i z : PTm n}
    (hbit : Γ ⊢[PRAAx] eqb (inst2 G i z) zero ≐ zero) :
    Γ ⊢[PRAAx] inst2 (WeightedSelection.factor U G) i z ≐ inst2 (base U) i z := by
  simp only [WeightedSelection.factor, inst2, PTm.subst_add, subst_eqb,
    ConciseIPRA.PTm.subst_zero]
  exact (congrAdd (.eqRefl _) hbit).eqTrans (add_zero _)

private theorem selectedPrimeFactor_eq_succ_of_bit {U G : PTm 2} {i z : PTm n}
    (hbit : Γ ⊢[PRAAx] eqb (inst2 G i z) zero ≐ one) :
    Γ ⊢[PRAAx] inst2 (selectedPrimeFactor U G) i z ≐ succ (inst2 (base U) i z) := by
  simp only [selectedPrimeFactor, inst2, PTm.subst_add, PTm.subst_mul, subst_eqb,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]
  exact (congrAdd (.eqRefl one) ((congrMul hbit (.eqRefl _)).eqTrans (one_mul _))).eqTrans
    ((add_comm one _).eqTrans (succ_eq_add_one _).eqSymm)

private theorem selectedPrimeFactor_eq_one_of_bit {U G : PTm 2} {i z : PTm n}
    (hbit : Γ ⊢[PRAAx] eqb (inst2 G i z) zero ≐ zero) :
    Γ ⊢[PRAAx] inst2 (selectedPrimeFactor U G) i z ≐ one := by
  simp only [selectedPrimeFactor, inst2, PTm.subst_add, PTm.subst_mul, subst_eqb,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]
  exact (congrAdd (.eqRefl one) ((congrMul hbit (.eqRefl _)).eqTrans (zero_mul _))).eqTrans
    (add_zero one)

/-- All-range bound: `windowWeight U G ≤ 2^{count} · windowDenominator U`
(holds for any window `[N₀, N₁)` without a lower bound on `base U`). -/
theorem windowWeight_le_two_pow_count {D : PRAModel} {x : D.V} (U G : PTm 2)
    (N₀ N₁ z : PTm 1) :
    le (windowWeight U G N₀ N₁ z)
      (pw two (windowSelectedCount G N₀ N₁ z) * windowDenominator U N₀ N₁ z) ∈ theory D x := by
  let bitOff : PTm 2 := offB (selectedBit G)
  let bitLift : PTm 2 := inst2 bitOff (var 0) (sndT (var 1))
  let pBody : PTm 2 := pw (fstT (var 1)) bitLift
  let dLift : PTm 2 := inst2 (offB (base U)) (var 0) (sndT (var 1))
  let wLift : PTm 2 := inst2 (offB (WeightedSelection.factor U G)) (var 0) (sndT (var 1))
  let param : PTm 1 := pairT two (pairT N₀ z)
  have hraw := product_le (D := D) (x := x)
    (F := wLift) (G := pBody * dLift)
    (N := monus N₁ N₀) (z := param) (fun j _ => by
      have hw_at : (inst2 wLift j param ≐
          inst2 (WeightedSelection.factor U G) (N₀ + j) z) ∈ theory D x := by
        ipra_derive []
        exact (inst2_snd_pair (offB (WeightedSelection.factor U G)) j two (pairT N₀ z)).eqTrans
          (inst2_offB_pair (WeightedSelection.factor U G) j N₀ z)
      have hd_at : (inst2 dLift j param ≐ inst2 (base U) (N₀ + j) z) ∈ theory D x := by
        ipra_derive []
        exact (inst2_snd_pair (offB (base U)) j two (pairT N₀ z)).eqTrans
          (inst2_offB_pair (base U) j N₀ z)
      have hp_at : (inst2 pBody j param ≐
          pw two (eqb (inst2 G (N₀ + j) z) zero)) ∈ theory D x := by
        ipra_derive []
        simp only [pBody, bitLift, bitOff, param, inst2, pw, subst_ap2, subst_fstT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact Combinatorics.BinomialTheorem.congrPw (fst_pair two (pairT N₀ z))
          (((inst2_snd_pair (offB (selectedBit G)) j two (pairT N₀ z)).eqTrans
            (inst2_offB_pair (selectedBit G) j N₀ z)).eqTrans (by
              simp only [selectedBit, inst2, subst_eqb, ConciseIPRA.PTm.subst_zero]
              exact .eqRefl _))
      by_cases hg : selected D x G (N₀ + j) z
      · ipra_derive [hg, hw_at, hd_at, hp_at]
        have hbit := eqb_of_eq hg
        have hl := hw_at.eqTrans (factor_eq_succ_of_bit hbit)
        have hr := (inst2_mul_eq pBody dLift j param).eqTrans
          (congrMul (hp_at.eqTrans
            ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hbit).eqTrans (pw_one two)))
            hd_at)
        exact le_congr hl.eqSymm hr.eqSymm
          (le_congr (succ_eq_add_one _).eqSymm (by ipra_ring)
            (add_le_add_left (inst2 (base U) (N₀ + j) z) (one_le_inst2_base U (N₀ + j) z)))
      · ipra_derive [miss := mem_neg_iff.mpr hg, hw_at, hd_at, hp_at]
        have hbit := eqb_of_ne miss
        have hl := hw_at.eqTrans (factor_eq_base_of_bit hbit)
        have hr := (inst2_mul_eq pBody dLift j param).eqTrans
          ((congrMul (hp_at.eqTrans
            ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hbit).eqTrans (pw_zero two)))
            hd_at).eqTrans (one_mul _))
        exact le_congr hl.eqSymm hr.eqSymm (le_refl _))
  have hw_eq : (ap2 (prodF wLift) (monus N₁ N₀) param ≐ windowWeight U G N₀ N₁ z) ∈ theory D x := by
    ipra_derive []
    refine prod_congr_bounded wLift (offB (WeightedSelection.factor U G)) param (pairT N₀ z)
      (monus N₁ N₀) (.allImpI ?_)
    simp only [wLift, param, inst2, shift_pairT]
    exact inst2_snd_pair (offB (WeightedSelection.factor U G)) (var 0) (Syn.shift two)
      (pairT (Syn.shift N₀) (Syn.shift z))
  have hd_eq : (ap2 (prodF dLift) (monus N₁ N₀) param ≐
      windowDenominator U N₀ N₁ z) ∈ theory D x := by
    ipra_derive []
    refine prod_congr_bounded dLift (offB (base U)) param (pairT N₀ z)
      (monus N₁ N₀) (.allImpI ?_)
    simp only [dLift, param, inst2, shift_pairT]
    exact inst2_snd_pair (offB (base U)) (var 0) (Syn.shift two)
      (pairT (Syn.shift N₀) (Syn.shift z))
  have hp_eq := of_derivation (M := D) (x := x) .nil
    (prod_pw_pair_eq_pw_sum (two : PTm 1) bitOff (monus N₁ N₀) (pairT N₀ z))
  ipra_derive [hraw, hw_eq, hd_eq, hp_eq]
  exact le_congr hw_eq ((prod_mul_body pBody dLift (monus N₁ N₀) param).eqTrans
    (congrMul hp_eq hd_eq)) hraw

/-- Sharp large-base bound: if `1 ≤ X` and `2 · X ≤ base U` on `[N₀, N₁)`, then
`(windowWeight U G)^X ≤ 2^{count} · (windowDenominator U)^X`. -/
theorem windowWeight_pow_le_two_pow_count {D : PRAModel} {x : D.V} (U G : PTm 2)
    {N₀ N₁ z X : PTm 1} (cut : le N₀ N₁ ∈ theory D x)
    (hX : le one X ∈ theory D x)
    (large_base : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      le (two * X) (inst2 (base U) i z) ∈ theory D x) :
    le (pw (windowWeight U G N₀ N₁ z) X)
      (pw two (windowSelectedCount G N₀ N₁ z) * pw (windowDenominator U N₀ N₁ z) X) ∈
      theory D x := by
  let bitOff : PTm 2 := offB (selectedBit G)
  let bitLift : PTm 2 := inst2 bitOff (var 0) (sndT (var 1))
  let pBody : PTm 2 := pw (fstT (var 1)) bitLift
  let wPowBody : PTm 2 :=
    pw (Syn.subst ![var 0, sndT (var 1)] (offB (WeightedSelection.factor U G))) (fstT (var 1))
  let dPowBody : PTm 2 :=
    pw (Syn.subst ![var 0, sndT (var 1)] (offB (base U))) (fstT (var 1))
  let pLift : PTm 2 := inst2 pBody (var 0) (pairT two (sndT (var 1)))
  let param : PTm 1 := pairT X (pairT N₀ z)
  have hpLift_at : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (j Xv N0v zv : PTm k),
      Δ ⊢[PRAAx] inst2 pLift j (pairT Xv (pairT N0v zv)) ≐
        inst2 pBody j (pairT two (pairT N0v zv)) := by
    intro k Δ j Xv N0v zv
    have harg : (fun i : Fin 2 =>
        Syn.subst ![j, pairT Xv (pairT N0v zv)] (![var 0, pairT two (sndT (var 1))] i)) =
        ![j, pairT two (sndT (pairT Xv (pairT N0v zv)))] := by
      funext i; fin_cases i <;> simp [subst_pairT]
    simp only [pLift, inst2, Syn.subst_subst]
    rw [harg]
    exact congrInst2 pBody (.eqRefl j) (congrPairT (.eqRefl two) (snd_pair Xv (pairT N0v zv)))
  have hraw := product_le (D := D) (x := x)
    (F := wPowBody) (G := pLift * dPowBody)
    (N := monus N₁ N₀) (z := param) (fun j hj => by
      have hlt : lt (N₀ + j) N₁ ∈ theory D x := by
        ipra_derive [cut, hj]
        exact lt_congr (.eqRefl _) (eq_add_of_le cut).eqSymm
          (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left N₀ hj))
      have hge : le N₀ (N₀ + j) ∈ theory D x := of_derivation .nil (le_add_right N₀ j)
      have hb := large_base (N₀ + j) hlt hge
      have hbody_w : (inst2 wPowBody j param ≐
          pw (inst2 (WeightedSelection.factor U G) (N₀ + j) z) X) ∈ theory D x := by
        ipra_derive []
        simp only [wPowBody, param, inst2, pw, subst_ap2, subst_fstT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact Combinatorics.BinomialTheorem.congrPw
          ((inst2_snd_pair (offB (WeightedSelection.factor U G)) j X (pairT N₀ z)).eqTrans
            (inst2_offB_pair (WeightedSelection.factor U G) j N₀ z))
          (fst_pair X (pairT N₀ z))
      have hbody_d : (inst2 dPowBody j param ≐
          pw (inst2 (base U) (N₀ + j) z) X) ∈ theory D x := by
        ipra_derive []
        simp only [dPowBody, param, inst2, pw, subst_ap2, subst_fstT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact Combinatorics.BinomialTheorem.congrPw
          ((inst2_snd_pair (offB (base U)) j X (pairT N₀ z)).eqTrans
            (inst2_offB_pair (base U) j N₀ z))
          (fst_pair X (pairT N₀ z))
      have hbody_p : (inst2 pLift j param ≐
          pw two (eqb (inst2 G (N₀ + j) z) zero)) ∈ theory D x := by
        ipra_derive []
        refine (hpLift_at j X N₀ z).eqTrans ?_
        simp only [pBody, bitLift, bitOff, inst2, pw, subst_ap2, subst_fstT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact Combinatorics.BinomialTheorem.congrPw (fst_pair two (pairT N₀ z))
          (((inst2_snd_pair (offB (selectedBit G)) j two (pairT N₀ z)).eqTrans
            (inst2_offB_pair (selectedBit G) j N₀ z)).eqTrans (by
              simp only [selectedBit, inst2, subst_eqb, ConciseIPRA.PTm.subst_zero]
              exact .eqRefl _))
      by_cases hg : selected D x G (N₀ + j) z
      · ipra_derive [hX, hb, hg, hbody_w, hbody_d, hbody_p]
        have hbit := eqb_of_eq hg
        have hw_eq := factor_eq_succ_of_bit (U := U) hbit
        have hl := hbody_w.eqTrans (Combinatorics.BinomialTheorem.congrPw hw_eq (.eqRefl X))
        have hr := (inst2_mul_eq pLift dPowBody j param).eqTrans
          (congrMul (hbody_p.eqTrans
            ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hbit).eqTrans (pw_one two)))
            hbody_d)
        exact le_congr hl.eqSymm hr.eqSymm (pow_succ_le_two_mul_pow hX hb)
      · ipra_derive [miss := mem_neg_iff.mpr hg, hbody_w, hbody_d, hbody_p]
        have hbit := eqb_of_ne miss
        have hw_eq := factor_eq_base_of_bit (U := U) hbit
        have hl := hbody_w.eqTrans (Combinatorics.BinomialTheorem.congrPw hw_eq (.eqRefl X))
        have hr := (inst2_mul_eq pLift dPowBody j param).eqTrans
          ((congrMul (hbody_p.eqTrans
            ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hbit).eqTrans (pw_zero two)))
            hbody_d).eqTrans (one_mul _))
        exact le_congr hl.eqSymm hr.eqSymm (le_refl _))
  have hw_pow := of_derivation (M := D) (x := x) .nil
    (prod_pw_const (offB (WeightedSelection.factor U G)) (monus N₁ N₀) (pairT N₀ z) X)
  have hd_pow := of_derivation (M := D) (x := x) .nil
    (prod_pw_const (offB (base U)) (monus N₁ N₀) (pairT N₀ z) X)
  have hp_eq := of_derivation (M := D) (x := x) .nil
    (prod_pw_pair_eq_pw_sum (two : PTm 1) bitOff (monus N₁ N₀) (pairT N₀ z))
  have hp_lift : (ap2 (prodF pLift) (monus N₁ N₀) param ≐
      ap2 (prodF pBody) (monus N₁ N₀) (pairT two (pairT N₀ z))) ∈ theory D x := by
    ipra_derive []
    refine prod_congr_bounded pLift pBody param (pairT two (pairT N₀ z)) (monus N₁ N₀)
      (.allImpI ?_)
    simp only [param, shift_pairT]
    have hs2 : Syn.shift (two : PTm 1) = (two : PTm 2) := by
      simp [two, Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    rw [hs2]
    exact hpLift_at (var 0) (Syn.shift X) (Syn.shift N₀) (Syn.shift z)
  ipra_derive [hraw, hw_pow, hd_pow, hp_eq, hp_lift]
  exact le_congr hw_pow.eqSymm
    ((prod_mul_body pLift dPowBody (monus N₁ N₀) param).eqTrans
      (congrMul (hp_lift.eqTrans hp_eq) hd_pow.eqSymm))
    hraw

/-- Product lower bound: if every row in `[N₀, N₁)` has `P ≤ succ (base U)`, then
`P^{windowSelectedCount G} ≤ windowSelectedProduct U G`. -/
theorem pow_count_le_windowSelectedProduct {D : PRAModel} {x : D.V} (U G : PTm 2)
    {N₀ N₁ z P : PTm 1} (cut : le N₀ N₁ ∈ theory D x)
    (hP : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      le P (succ (inst2 (base U) i z)) ∈ theory D x) :
    le (pw P (windowSelectedCount G N₀ N₁ z))
      (windowSelectedProduct U G N₀ N₁ z) ∈ theory D x := by
  let bitOff : PTm 2 := offB (selectedBit G)
  let bitLift : PTm 2 := inst2 bitOff (var 0) (sndT (var 1))
  let pBody : PTm 2 := pw (fstT (var 1)) bitLift
  let qLift : PTm 2 := inst2 (offB (selectedPrimeFactor U G)) (var 0) (sndT (var 1))
  let param : PTm 1 := pairT P (pairT N₀ z)
  have hraw := product_le (D := D) (x := x)
    (F := pBody) (G := qLift) (N := monus N₁ N₀) (z := param) (fun j hj => by
      have hlt : lt (N₀ + j) N₁ ∈ theory D x := by
        ipra_derive [cut, hj]
        exact lt_congr (.eqRefl _) (eq_add_of_le cut).eqSymm
          (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left N₀ hj))
      have hge : le N₀ (N₀ + j) ∈ theory D x := of_derivation .nil (le_add_right N₀ j)
      have hPj := hP (N₀ + j) hlt hge
      have hp_at : (inst2 pBody j param ≐
          pw P (eqb (inst2 G (N₀ + j) z) zero)) ∈ theory D x := by
        ipra_derive []
        simp only [pBody, bitLift, bitOff, param, inst2, pw, subst_ap2, subst_fstT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact Combinatorics.BinomialTheorem.congrPw (fst_pair P (pairT N₀ z))
          (((inst2_snd_pair (offB (selectedBit G)) j P (pairT N₀ z)).eqTrans
            (inst2_offB_pair (selectedBit G) j N₀ z)).eqTrans (by
              simp only [selectedBit, inst2, subst_eqb, ConciseIPRA.PTm.subst_zero]
              exact .eqRefl _))
      have hq_at : (inst2 qLift j param ≐
          inst2 (selectedPrimeFactor U G) (N₀ + j) z) ∈ theory D x := by
        ipra_derive []
        exact (inst2_snd_pair (offB (selectedPrimeFactor U G)) j P (pairT N₀ z)).eqTrans
          (inst2_offB_pair (selectedPrimeFactor U G) j N₀ z)
      by_cases hg : selected D x G (N₀ + j) z
      · ipra_derive [hg, hPj, hp_at, hq_at]
        have hbit := eqb_of_eq hg
        have hl := hp_at.eqTrans ((Combinatorics.BinomialTheorem.congrPw (.eqRefl P) hbit).eqTrans
          (pw_one P))
        have hr := hq_at.eqTrans (selectedPrimeFactor_eq_succ_of_bit hbit)
        exact le_congr hl.eqSymm hr.eqSymm hPj
      · ipra_derive [miss := mem_neg_iff.mpr hg, hp_at, hq_at]
        have hbit := eqb_of_ne miss
        have hl := hp_at.eqTrans ((Combinatorics.BinomialTheorem.congrPw (.eqRefl P) hbit).eqTrans
          (pw_zero P))
        have hr := hq_at.eqTrans (selectedPrimeFactor_eq_one_of_bit hbit)
        exact le_congr hl.eqSymm hr.eqSymm (le_refl one))
  have hp_eq := of_derivation (M := D) (x := x) .nil
    (prod_pw_pair_eq_pw_sum P bitOff (monus N₁ N₀) (pairT N₀ z))
  have hq_eq : (ap2 (prodF qLift) (monus N₁ N₀) param ≐
      windowSelectedProduct U G N₀ N₁ z) ∈ theory D x := by
    ipra_derive []
    refine prod_congr_bounded qLift (offB (selectedPrimeFactor U G)) param (pairT N₀ z)
      (monus N₁ N₀) (.allImpI ?_)
    simp only [qLift, param, inst2, shift_pairT]
    exact inst2_snd_pair (offB (selectedPrimeFactor U G)) (var 0) (Syn.shift P)
      (pairT (Syn.shift N₀) (Syn.shift z))
  ipra_derive [hraw, hp_eq, hq_eq]
  exact le_congr hp_eq hq_eq hraw

-- ============================================================================
-- Section 3: Complementary window prime-count lower bounds
-- ============================================================================

/-- All-range complementary window prime-count lower bound:
`L₁ ≤ (A₁² · B₀² · A₀ · B₁ · L₀) · 2^{2n · windowSelectedCount G}`. -/
theorem complementary_window_count_lower {D : PRAModel} {x : D.V} (U : PTm 2) {H S G : PTm 2}
    {N₀ N₁ z m L₀ L₁ A₀ A₁ B₀ B₁ : PTm 1} (cut : le N₀ N₁ ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (cover : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (low_H₁ : le (L₁ * pw (denominator U N₁ z) m) (A₁ * pw (weight U H N₁ z) m) ∈ theory D x)
    (up_H₀ : le (pw (weight U H N₀ z) m) (B₀ * L₀ * pw (denominator U N₀ z) m) ∈ theory D x)
    (up_S₁ : le (pw (weight U S N₁ z) (two * m))
      (B₁ * L₁ * pw (denominator U N₁ z) (two * m)) ∈ theory D x)
    (low_S₀ : le (L₀ * pw (denominator U N₀ z) (two * m))
      (A₀ * pw (weight U S N₀ z) (two * m)) ∈ theory D x) :
    le L₁
      ((A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) *
        pw two (two * m * windowSelectedCount G N₀ N₁ z)) ∈ theory D x := by
  have hwin := complementary_window_lower U cut hL₀ hL₁ cover low_H₁ up_H₀ up_S₁ low_S₀
  have hcnt := windowWeight_le_two_pow_count (D := D) (x := x) U G N₀ N₁ z
  have dpos := windowDenominator_pos (D := D) (x := x) U N₀ N₁ z
  ipra_derive [hwin, hcnt, dpos]
  have hcnt_pow : _ ⊢[PRAAx]
      le (pw (windowWeight U G N₀ N₁ z) (two * m))
         (pw two (two * m * windowSelectedCount G N₀ N₁ z) *
          pw (windowDenominator U N₀ N₁ z) (two * m)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (pw_le_pw (two * m) hcnt)
  have hchain := le_trans hwin (mul_le_mul_left _ hcnt_pow)
  exact Common.mul_cancel_le (pw_one_le dpos (two * m))
    (le_congr (by ipra_ring) (by ipra_ring) hchain)

/-- Sharp large-base complementary window prime-count lower bound:
under `1 ≤ X` and `2 · X ≤ base U` on `[N₀, N₁)`,
`L₁^X ≤ (A₁² · B₀² · A₀ · B₁ · L₀)^X · 2^{2n · windowSelectedCount G}`. -/
theorem complementary_window_sharp_count_lower {D : PRAModel} {x : D.V} (U : PTm 2)
    {H S G : PTm 2} {N₀ N₁ z m X L₀ L₁ A₀ A₁ B₀ B₁ : PTm 1}
    (cut : le N₀ N₁ ∈ theory D x) (hX : le one X ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (large_base : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      le (two * X) (inst2 (base U) i z) ∈ theory D x)
    (cover : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (low_H₁ : le (L₁ * pw (denominator U N₁ z) m) (A₁ * pw (weight U H N₁ z) m) ∈ theory D x)
    (up_H₀ : le (pw (weight U H N₀ z) m) (B₀ * L₀ * pw (denominator U N₀ z) m) ∈ theory D x)
    (up_S₁ : le (pw (weight U S N₁ z) (two * m))
      (B₁ * L₁ * pw (denominator U N₁ z) (two * m)) ∈ theory D x)
    (low_S₀ : le (L₀ * pw (denominator U N₀ z) (two * m))
      (A₀ * pw (weight U S N₀ z) (two * m)) ∈ theory D x) :
    le (pw L₁ X)
      (pw (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) X *
        pw two (two * m * windowSelectedCount G N₀ N₁ z)) ∈ theory D x := by
  have hwin := complementary_window_lower U cut hL₀ hL₁ cover low_H₁ up_H₀ up_S₁ low_S₀
  have hcnt := windowWeight_pow_le_two_pow_count (D := D) (x := x) U G cut hX large_base
  have dpos := windowDenominator_pos (D := D) (x := x) U N₀ N₁ z
  ipra_derive [hwin, hcnt, dpos]
  have hwin_pow : _ ⊢[PRAAx]
      le (pw L₁ X * pw (windowDenominator U N₀ N₁ z) (two * m * X))
         (pw (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) X *
          pw (windowWeight U G N₀ N₁ z) (X * (two * m))) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw X hwin)
  have hcnt_pow : _ ⊢[PRAAx]
      le (pw (windowWeight U G N₀ N₁ z) (X * (two * m)))
         (pw two (two * m * windowSelectedCount G N₀ N₁ z) *
          pw (windowDenominator U N₀ N₁ z) (two * m * X)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (two * m) hcnt)
  have hchain := le_trans hwin_pow (mul_le_mul_left _ hcnt_pow)
  exact Common.mul_cancel_le (pw_one_le dpos (two * m * X))
    (le_congr (by ipra_ring) (by ipra_ring) hchain)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
