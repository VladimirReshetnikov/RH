import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SquaringShellScheduleBounds

/-! # Multiplicative Abel summation by parts for Euler-product schedules

For any prefix-step family `A(k + 1) = A(k) · step(k)` and exponent stride
`E_k = E₀ + g · k`, establishes the exact division-free identity:

```
(∏_{k < S} step(k)^{E₀ + g · k}) · A(0)^{E₀} · (∏_{k < S} A(k + 1)^g)
  = A(S)^{E₀ + g · S}.
```

Specializes this identity to `WeightedSelection.weight` and
`WeightedSelection.denominator` along any step-monotone schedule `u : PTm 2`,
and proves the scale-invariant binomial exponential lower bound for linear
Mertens families `L_k = c · (E₀ + k)`:

```
2^S · (c · E₀)^{E₀} · ∏_{k < S} (c · (E₀ + k + 1)) ≤ (c · (E₀ + S))^{E₀ + S}.
```

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open WeightedSelection (base factor denominator weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Definitions and evaluation lemmas
-- ============================================================================

/-- Weighted step factor `step(k, z)^{E₀ + g · k}` at `(k, pairT (pairT E₀ g) z)`. -/
def abelWeightedStep (step : PTm 2) : PTm 2 :=
  pw (inst2 step (var 0) (sndT (var 1))) (fstT (fstT (var 1)) + sndT (fstT (var 1)) * var 0)

/-- Shifted prefix power `A(k + 1, z)^g` at `(k, pairT (pairT E₀ g) z)`. -/
def abelShiftedPrefixPow (A : PTm 2) : PTm 2 :=
  pw (inst2 A (succ (var 0)) (sndT (var 1))) (sndT (fstT (var 1)))

/-- Shifted linear sequence `E₀ + (k + 1)` at `(k, E₀)`. -/
def linearShiftSeq : PTm 2 :=
  var 1 + succ (var 0)

/-- Scaled shifted linear sequence `c · (E₀ + (k + 1))` at `(k, pairT c E₀)`. -/
def scaledLinearShiftSeq : PTm 2 :=
  fstT (var 1) * (sndT (var 1) + succ (var 0))

/-- Prefix Euler weight along schedule `u` at `(k, pairT z_u z)`. -/
def schedulePrefixWeight (U G u : PTm 2) : PTm 2 :=
  ap2 (prodF (factor U G)) (inst2 u (var 0) (fstT (var 1))) (sndT (var 1))

/-- Shell Euler weight on `[u(k), u(k + 1))` at `(k, pairT z_u z)`. -/
def scheduleStepWeight (U G u : PTm 2) : PTm 2 :=
  ap2 (prodF (offB (factor U G)))
    (monus (inst2 u (succ (var 0)) (fstT (var 1))) (inst2 u (var 0) (fstT (var 1))))
    (pairT (inst2 u (var 0) (fstT (var 1))) (sndT (var 1)))

/-- Prefix Euler denominator along schedule `u` at `(k, pairT z_u z)`. -/
def schedulePrefixDenom (U u : PTm 2) : PTm 2 :=
  ap2 (prodF (base U)) (inst2 u (var 0) (fstT (var 1))) (sndT (var 1))

/-- Shell Euler denominator on `[u(k), u(k + 1))` at `(k, pairT z_u z)`. -/
def scheduleStepDenom (U u : PTm 2) : PTm 2 :=
  ap2 (prodF (offB (base U)))
    (monus (inst2 u (succ (var 0)) (fstT (var 1))) (inst2 u (var 0) (fstT (var 1))))
    (pairT (inst2 u (var 0) (fstT (var 1))) (sndT (var 1)))

private theorem subst_inst2_args (f : PTm 2) (a b : PTm 2) (t zv : PTm n) :
    Syn.subst ![t, zv] (inst2 f a b) = inst2 f (Syn.subst ![t, zv] a) (Syn.subst ![t, zv] b) := by
  have harg : (fun i : Fin 2 => Syn.subst ![t, zv] (![a, b] i)) =
      ![Syn.subst ![t, zv] a, Syn.subst ![t, zv] b] := by
    funext i; fin_cases i <;> simp
  simp only [inst2, Syn.subst_subst]
  rw [harg]

private theorem unpack_egz (E₀ g z : PTm n) :
    (Γ ⊢[PRAAx] fstT (fstT (pairT (pairT E₀ g) z)) ≐ E₀) ∧
    (Γ ⊢[PRAAx] sndT (fstT (pairT (pairT E₀ g) z)) ≐ g) ∧
    (Γ ⊢[PRAAx] sndT (pairT (pairT E₀ g) z) ≐ z) :=
  ⟨(congrFst (fst_pair (pairT E₀ g) z)).eqTrans (fst_pair E₀ g),
   (congrSnd (fst_pair (pairT E₀ g) z)).eqTrans (snd_pair E₀ g),
   snd_pair (pairT E₀ g) z⟩

theorem abelWeightedStep_at (step : PTm 2) (k E₀ g z : PTm n) :
    Γ ⊢[PRAAx] inst2 (abelWeightedStep step) k (pairT (pairT E₀ g) z) ≐
      pw (inst2 step k z) (E₀ + g * k) := by
  obtain ⟨hE, hg, hz⟩ := unpack_egz (Γ := Γ) E₀ g z
  unfold abelWeightedStep
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT (pairT E₀ g) z] _ ≐ _
  simp only [pw, subst_ap2, PTm.subst_add, PTm.subst_mul, subst_inst2_args,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Combinatorics.BinomialTheorem.congrPw
    (congrInst2 step (.eqRefl k) hz)
    (congrAdd hE (congrMul hg (.eqRefl k)))

theorem abelShiftedPrefixPow_at (A : PTm 2) (k E₀ g z : PTm n) :
    Γ ⊢[PRAAx] inst2 (abelShiftedPrefixPow A) k (pairT (pairT E₀ g) z) ≐
      pw (inst2 A (succ k) z) g := by
  obtain ⟨_, hg, hz⟩ := unpack_egz (Γ := Γ) E₀ g z
  unfold abelShiftedPrefixPow
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT (pairT E₀ g) z] _ ≐ _
  simp only [pw, subst_ap2, PTm.subst_succ, subst_inst2_args,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Combinatorics.BinomialTheorem.congrPw
    (congrInst2 A (.eqRefl (succ k)) hz) hg

theorem linearShiftSeq_at (k E₀ : PTm n) :
    Γ ⊢[PRAAx] inst2 linearShiftSeq k E₀ ≐ E₀ + succ k := by
  simp only [linearShiftSeq, inst2, PTm.subst_add, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

theorem scaledLinearShiftSeq_at (k c E₀ : PTm n) :
    Γ ⊢[PRAAx] inst2 scaledLinearShiftSeq k (pairT c E₀) ≐ c * (E₀ + succ k) := by
  simp only [scaledLinearShiftSeq, inst2, PTm.subst_mul, PTm.subst_add, PTm.subst_succ,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (fst_pair c E₀) (congrAdd (snd_pair c E₀) (.eqRefl (succ k)))

theorem schedulePrefixWeight_at (U G u : PTm 2) (k z_u z : PTm n) :
    Γ ⊢[PRAAx] inst2 (schedulePrefixWeight U G u) k (pairT z_u z) ≐
      ap2 (prodF (factor U G)) (inst2 u k z_u) z := by
  unfold schedulePrefixWeight
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT z_u z] _ ≐ _
  simp only [subst_ap2, subst_inst2_args, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 (prodF (factor U G))
    (congrInst2 u (.eqRefl k) (fst_pair z_u z)) (snd_pair z_u z)

theorem scheduleStepWeight_at (U G u : PTm 2) (k z_u z : PTm n) :
    Γ ⊢[PRAAx] inst2 (scheduleStepWeight U G u) k (pairT z_u z) ≐
      ap2 (prodF (offB (factor U G)))
        (monus (inst2 u (succ k) z_u) (inst2 u k z_u)) (pairT (inst2 u k z_u) z) := by
  unfold scheduleStepWeight
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT z_u z] _ ≐ _
  simp only [subst_ap2, PTm.subst_monus, PTm.subst_succ, subst_pairT, subst_inst2_args,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 := congrInst2 (Γ := Γ) u (.eqRefl k) (fst_pair z_u z)
  have h1 := congrInst2 (Γ := Γ) u (.eqRefl (succ k)) (fst_pair z_u z)
  exact congrAp2 (prodF (offB (factor U G)))
    (congrMonus h1 h0) (congrPairT h0 (snd_pair z_u z))

theorem schedulePrefixDenom_at (U u : PTm 2) (k z_u z : PTm n) :
    Γ ⊢[PRAAx] inst2 (schedulePrefixDenom U u) k (pairT z_u z) ≐
      ap2 (prodF (base U)) (inst2 u k z_u) z := by
  unfold schedulePrefixDenom
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT z_u z] _ ≐ _
  simp only [subst_ap2, subst_inst2_args, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 (prodF (base U))
    (congrInst2 u (.eqRefl k) (fst_pair z_u z)) (snd_pair z_u z)

theorem scheduleStepDenom_at (U u : PTm 2) (k z_u z : PTm n) :
    Γ ⊢[PRAAx] inst2 (scheduleStepDenom U u) k (pairT z_u z) ≐
      ap2 (prodF (offB (base U)))
        (monus (inst2 u (succ k) z_u) (inst2 u k z_u)) (pairT (inst2 u k z_u) z) := by
  unfold scheduleStepDenom
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT z_u z] _ ≐ _
  simp only [subst_ap2, PTm.subst_monus, PTm.subst_succ, subst_pairT, subst_inst2_args,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 := congrInst2 (Γ := Γ) u (.eqRefl k) (fst_pair z_u z)
  have h1 := congrInst2 (Γ := Γ) u (.eqRefl (succ k)) (fst_pair z_u z)
  exact congrAp2 (prodF (offB (base U)))
    (congrMonus h1 h0) (congrPairT h0 (snd_pair z_u z))

-- ============================================================================
-- Section 2: Division-free multiplicative Abel summation by parts
-- ============================================================================

/-- **Multiplicative Abel summation by parts**: for any prefix-step family
`A(k + 1, z) = A(k, z) · step(k, z)` on `k < S` and stride `g`,
`(∏_{k < S} step(k)^{E₀ + g k}) · A(0)^{E₀} · (∏_{k < S} A(k + 1)^g) = A(S)^{E₀ + g S}`. -/
theorem abel_product_summation_by_parts {D : PRAModel} {x : D.V} (A step : PTm 2)
    {E₀ g S z : PTm 1}
    (hstep : ∀ k, lt k S ∈ theory D x →
      (inst2 A (succ k) z ≐ inst2 A k z * inst2 step k z) ∈ theory D x) :
    (ap2 (prodF (abelWeightedStep step)) S (pairT (pairT E₀ g) z) *
        pw (inst2 A zero z) E₀ *
        ap2 (prodF (abelShiftedPrefixPow A)) S (pairT (pairT E₀ g) z) ≐
      pw (inst2 A S z) (E₀ + g * S)) ∈ theory D x := by
  let P := pairT (pairT E₀ g) z
  let ψ : Fm PTm 2 :=
    (ap2 (prodF (abelWeightedStep step)) (var 0) (Syn.shift P) *
        Syn.shift (pw (inst2 A zero z) E₀) *
        ap2 (prodF (abelShiftedPrefixPow A)) (var 0) (Syn.shift P) ≐
      pw (inst2 A (var 0) (Syn.shift z)) (Syn.shift E₀ + Syn.shift g * var 0))
  have h := term_induction_upto D x ψ trivial S
    (by
      simp only [ψ, Fm.subst_eq, subst_ap2, PTm.subst_mul, PTm.subst_add, pw,
        subst_inst2, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
      ipra_derive []
      have hL : ([] : List (Fm PTm 1)) ⊢[PRAAx]
          ap2 (prodF (abelWeightedStep step)) zero P * pw (inst2 A zero z) E₀ *
            ap2 (prodF (abelShiftedPrefixPow A)) zero P ≐
          pw (inst2 A zero z) E₀ :=
        (congrMul (congrMul (prod_zero (abelWeightedStep step) P) (.eqRefl _))
          (prod_zero (abelShiftedPrefixPow A) P)).eqTrans (by ipra_ring)
      have hR : ([] : List (Fm PTm 1)) ⊢[PRAAx]
          pw (inst2 A zero z) (E₀ + g * zero) ≐ pw (inst2 A zero z) E₀ :=
        Combinatorics.BinomialTheorem.congrPw (.eqRefl _)
          ((congrAdd (.eqRefl E₀) (mul_zero g)).eqTrans (add_zero E₀))
      exact hL.eqTrans hR.eqSymm)
    (fun k hk ih => by
      simp only [ψ, Fm.subst_eq, subst_ap2, PTm.subst_mul, PTm.subst_add, pw,
        subst_inst2, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] at ih ⊢
      have hs := hstep k hk
      ipra_derive [ih, hs]
      let pS := ap2 (prodF (abelWeightedStep step)) k P
      let pA := ap2 (prodF (abelShiftedPrefixPow A)) k P
      let A0 := pw (inst2 A zero z) E₀
      let eK := E₀ + g * k
      exact (congrMul (congrMul (prod_succ' (abelWeightedStep step) k P) (.eqRefl A0))
          (prod_succ' (abelShiftedPrefixPow A) k P)).eqTrans
        ((congrMul (congrMul (congrMul (.eqRefl pS) (abelWeightedStep_at step k E₀ g z))
            (.eqRefl A0)) (congrMul (.eqRefl pA) (abelShiftedPrefixPow_at A k E₀ g z))).eqTrans
        ((by ipra_ring :
            [(ap2 (prodF (abelWeightedStep step)) k P * pw (inst2 A zero z) E₀ *
                ap2 (prodF (abelShiftedPrefixPow A)) k P ≐
              pw (inst2 A k z) (E₀ + g * k)),
              (inst2 A (succ k) z ≐ inst2 A k z * inst2 step k z)] ⊢[PRAAx]
            (pS * pw (inst2 step k z) eK) * A0 * (pA * pw (inst2 A (succ k) z) g) ≐
            (pS * A0 * pA) * pw (inst2 step k z) eK * pw (inst2 A (succ k) z) g).eqTrans
        ((congrMul (congrMul ih (.eqRefl _)) (.eqRefl _)).eqTrans
        ((congrMul ((pw_mul_bases (inst2 A k z) (inst2 step k z) eK).eqSymm.eqTrans
          (Combinatorics.BinomialTheorem.congrPw hs.eqSymm (.eqRefl eK))) (.eqRefl _)).eqTrans
        ((pw_add (inst2 A (succ k) z) eK g).eqSymm.eqTrans
          (Combinatorics.BinomialTheorem.congrPw (.eqRefl _)
            ((add_assoc E₀ (g * k) g).eqTrans
              (congrAdd (.eqRefl E₀) (mul_succ g k).eqSymm)))))))))
  simpa only [ψ, Fm.subst_eq, subst_ap2, PTm.subst_mul, PTm.subst_add, pw,
    subst_inst2, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h

/-- Unit-stride specialization (`g = 1`) of `abel_product_summation_by_parts`. -/
theorem abel_product_unit_stride {D : PRAModel} {x : D.V} (A step : PTm 2)
    {E₀ S z : PTm 1}
    (hstep : ∀ k, lt k S ∈ theory D x →
      (inst2 A (succ k) z ≐ inst2 A k z * inst2 step k z) ∈ theory D x) :
    (ap2 (prodF (abelWeightedStep step)) S (pairT (pairT E₀ one) z) *
        pw (inst2 A zero z) E₀ *
        ap2 (prodF (abelShiftedPrefixPow A)) S (pairT (pairT E₀ one) z) ≐
      pw (inst2 A S z) (E₀ + S)) ∈ theory D x := by
  have h := abel_product_summation_by_parts A step (E₀ := E₀) (g := one) (S := S) (z := z) hstep
  ipra_derive [h]
  exact h.eqTrans (Combinatorics.BinomialTheorem.congrPw (.eqRefl _)
    (congrAdd (.eqRefl E₀) (one_mul S)))

-- ============================================================================
-- Section 3: Specialization to `WeightedSelection.weight` and `denominator`
-- ============================================================================

/-- Multiplicative Abel identity for `WeightedSelection.weight` along a monotone schedule. -/
theorem schedule_weight_abel_identity {D : PRAModel} {x : D.V} (U G u : PTm 2)
    {E₀ g S z_u z : PTm 1}
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x) :
    (ap2 (prodF (abelWeightedStep (scheduleStepWeight U G u))) S
          (pairT (pairT E₀ g) (pairT z_u z)) *
        pw (weight U G (inst2 u zero z_u) z) E₀ *
        ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight U G u))) S
          (pairT (pairT E₀ g) (pairT z_u z)) ≐
      pw (weight U G (inst2 u S z_u) z) (E₀ + g * S)) ∈ theory D x := by
  have h := abel_product_summation_by_parts
    (schedulePrefixWeight U G u) (scheduleStepWeight U G u)
    (E₀ := E₀) (g := g) (S := S) (z := pairT z_u z)
    (fun k hk => by
      have hs := weight_split U G (z := z) (hmono k hk)
      ipra_derive [hs]
      exact (schedulePrefixWeight_at U G u (succ k) z_u z).eqTrans
        (hs.eqTrans (congrMul
          (schedulePrefixWeight_at U G u k z_u z).eqSymm
          (scheduleStepWeight_at U G u k z_u z).eqSymm)))
  ipra_derive [h]
  exact (congrMul (congrMul (.eqRefl _)
      (Combinatorics.BinomialTheorem.congrPw
        (schedulePrefixWeight_at U G u zero z_u z).eqSymm (.eqRefl E₀)))
    (.eqRefl _)).eqTrans
    (h.eqTrans (Combinatorics.BinomialTheorem.congrPw
      (schedulePrefixWeight_at U G u S z_u z) (.eqRefl _)))

/-- Multiplicative Abel identity for `WeightedSelection.denominator` along a monotone schedule. -/
theorem schedule_denom_abel_identity {D : PRAModel} {x : D.V} (U u : PTm 2)
    {E₀ g S z_u z : PTm 1}
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x) :
    (ap2 (prodF (abelWeightedStep (scheduleStepDenom U u))) S
          (pairT (pairT E₀ g) (pairT z_u z)) *
        pw (denominator U (inst2 u zero z_u) z) E₀ *
        ap2 (prodF (abelShiftedPrefixPow (schedulePrefixDenom U u))) S
          (pairT (pairT E₀ g) (pairT z_u z)) ≐
      pw (denominator U (inst2 u S z_u) z) (E₀ + g * S)) ∈ theory D x := by
  have h := abel_product_summation_by_parts
    (schedulePrefixDenom U u) (scheduleStepDenom U u)
    (E₀ := E₀) (g := g) (S := S) (z := pairT z_u z)
    (fun k hk => by
      have hs := denominator_split U (z := z) (hmono k hk)
      ipra_derive [hs]
      exact (schedulePrefixDenom_at U u (succ k) z_u z).eqTrans
        (hs.eqTrans (congrMul
          (schedulePrefixDenom_at U u k z_u z).eqSymm
          (scheduleStepDenom_at U u k z_u z).eqSymm)))
  ipra_derive [h]
  exact (congrMul (congrMul (.eqRefl _)
      (Combinatorics.BinomialTheorem.congrPw
        (schedulePrefixDenom_at U u zero z_u z).eqSymm (.eqRefl E₀)))
    (.eqRefl _)).eqTrans
    (h.eqTrans (Combinatorics.BinomialTheorem.congrPw
      (schedulePrefixDenom_at U u S z_u z) (.eqRefl _)))

-- ============================================================================
-- Section 4: Binomial bound and scale-invariant exponential Abel-Stirling bound
-- ============================================================================

/-- First two binomial terms: `m^{k+1} + k · m^k ≤ m · (m + 1)^k`. -/
theorem pow_succ_add_mul_le_mul_succ_pow (m k : PTm n) :
    Γ ⊢[PRAAx] le (pw m (succ k) + k * pw m k) (m * pw (succ m) k) := by
  ipra_induct k using [pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
    PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  · exact le_congr
      ((congrAdd (pw_one m) (zero_mul _)).eqTrans (add_zero m)).eqSymm
      ((congrMul (.eqRefl m) (pw_zero (succ m))).eqTrans (Common.mul_one_right m)).eqSymm
      (le_refl m)
  · ipra_step [ih] using [pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    ipra_scope j _ Δ shifting [m]
    have hsm := succ_eq_add_one (Γ := Δ) m'
    have hsj := succ_eq_add_one (Γ := Δ) j
    have h1 := mul_le_mul_right (succ m') ih
    have hR3 : Δ ⊢[PRAAx]
        (pw m' (succ j) + j * pw m' j) * succ m' ≐
        (pw m' (succ j) * m' + (j + one) * pw m' (succ j)) + j * pw m' j :=
      (congrMul (.eqRefl _) hsm).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx]
            (pw m' (succ j) + j * pw m' j) * (m' + one) ≐
            pw m' (succ j) * m' + pw m' (succ j) + j * (pw m' j * m') + j * pw m' j).eqTrans
          ((congrAdd (congrAdd (congrAdd (.eqRefl _) (.eqRefl _))
              (congrMul (.eqRefl j) (pw_succ m' j).eqSymm)) (.eqRefl _)).eqTrans
            (by ipra_ring)))
    have hL3 : Δ ⊢[PRAAx]
        pw m' (succ (succ j)) + succ j * pw m' (succ j) ≐
        pw m' (succ j) * m' + (j + one) * pw m' (succ j) :=
      congrAdd (pw_succ m' (succ j)) (congrMul hsj (.eqRefl _))
    have hd := le_congr hL3.eqSymm hR3.eqSymm (le_add_right _ (j * pw m' j))
    have hmr := le_congr (.eqRefl _)
      ((mul_assoc m' (pw (succ m') j) (succ m')).eqTrans
        (congrMul (.eqRefl m') (pw_succ (succ m') j).eqSymm)) h1
    exact le_trans hd hmr

/-- Elementary Euler inequality: `2 · m^m ≤ (m + 1)^m` for `m ≥ 1`. -/
theorem two_mul_pow_le_succ_pow {m : PTm n} (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (two * pw m m) (pw (succ m) m) := by
  have h := pow_succ_add_mul_le_mul_succ_pow (Γ := Γ) m m
  have hL : Γ ⊢[PRAAx] m * (two * pw m m) ≐ pw m (succ m) + m * pw m m :=
    (by ipra_ring : Γ ⊢[PRAAx] m * (two * pw m m) ≐ pw m m * m + m * pw m m).eqTrans
      (congrAdd (pw_succ m m).eqSymm (.eqRefl _))
  exact Common.mul_cancel_le hm (le_congr hL.eqSymm (.eqRefl _) h)

/-- Exponential Abel-Stirling lower bound for the linear sequence `E₀ + k`:
`2^S · E₀^{E₀} · ∏_{k < S} (E₀ + k + 1) ≤ (E₀ + S)^{E₀ + S}` for `E₀ ≥ 1`. -/
theorem abel_linear_ratio_exp_lower {E₀ : PTm n} (S : PTm n) (hE₀ : Γ ⊢[PRAAx] le one E₀) :
    Γ ⊢[PRAAx] le (pw two S * pw E₀ E₀ * ap2 (prodF linearShiftSeq) S E₀)
      (pw (E₀ + S) (E₀ + S)) := by
  have himp : Γ ⊢[PRAAx] le one E₀ ⟶
      le (pw two S * pw E₀ E₀ * ap2 (prodF linearShiftSeq) S E₀)
        (pw (E₀ + S) (E₀ + S)) := by
    ipra_induct S using [pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two, one]
    · refine .impI ?_
      have hL : (le one E₀ :: Γ) ⊢[PRAAx]
          pw two zero * pw E₀ E₀ * ap2 (prodF linearShiftSeq) zero E₀ ≐ pw E₀ E₀ :=
        (congrMul (congrMul (pw_zero two) (.eqRefl _)) (prod_zero linearShiftSeq E₀)).eqTrans
          (by ipra_ring)
      have hR : (le one E₀ :: Γ) ⊢[PRAAx] pw (E₀ + zero) (E₀ + zero) ≐ pw E₀ E₀ :=
        Combinatorics.BinomialTheorem.congrPw (add_zero E₀) (add_zero E₀)
      exact le_congr hL.eqSymm hR.eqSymm (le_refl _)
    · ipra_step [ih] using [pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
        PTm.subst_succ, ConciseIPRA.PTm.subst_zero, two, one]
      ipra_scope k _ Δ shifting [E₀]
      refine .impI ?_
      let Δ₀ := le one E₀' :: Δ
      have hih := ih.wk.impE Prf.hyp0
      have hm1 : Δ₀ ⊢[PRAAx] le one (E₀' + k) := le_trans Prf.hyp0 (le_add_right E₀' k)
      have hstep := two_mul_pow_le_succ_pow hm1
      have hL : Δ₀ ⊢[PRAAx]
          pw two (succ k) * pw E₀' E₀' * ap2 (prodF linearShiftSeq) (succ k) E₀' ≐
          (pw two k * pw E₀' E₀' * ap2 (prodF linearShiftSeq) k E₀') *
            (two * (E₀' + succ k)) :=
        (congrMul (congrMul (pw_succ two k) (.eqRefl _))
          ((prod_succ' linearShiftSeq k E₀').eqTrans
            (congrMul (.eqRefl _) (linearShiftSeq_at k E₀')))).eqTrans
          (by ipra_ring)
      have h1 := le_congr hL.eqSymm (.eqRefl _) (mul_le_mul_right (two * (E₀' + succ k)) hih)
      have h2 := le_congr
        (by ipra_ring : Δ₀ ⊢[PRAAx]
            (two * pw (E₀' + k) (E₀' + k)) * (E₀' + succ k) ≐
            pw (E₀' + k) (E₀' + k) * (two * (E₀' + succ k)))
        ((congrMul
          (Combinatorics.BinomialTheorem.congrPw (add_succ E₀' k).eqSymm (.eqRefl _))
          (.eqRefl _)).eqTrans
          ((pw_succ (E₀' + succ k) (E₀' + k)).eqSymm.eqTrans
            (Combinatorics.BinomialTheorem.congrPw (.eqRefl _) (add_succ E₀' k).eqSymm)))
        (mul_le_mul_right (E₀' + succ k) hstep)
      exact le_trans h1 h2
  exact himp.impE hE₀

/-- Factor the constant scale `c` out of `∏_{k < S} c · (E₀ + k + 1)`. -/
theorem prod_scaledLinearShiftSeq_eq (c E₀ S : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF scaledLinearShiftSeq) S (pairT c E₀) ≐
      pw c S * ap2 (prodF linearShiftSeq) S E₀ := by
  ipra_induct S using [pw, subst_ap2, subst_pairT, PTm.subst_mul, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · exact (prod_zero scaledLinearShiftSeq _).eqTrans
      ((congrMul (pw_zero c) (prod_zero linearShiftSeq E₀)).eqTrans (one_mul one)).eqSymm
  · ipra_step [ih] using [pw, subst_ap2, subst_pairT, PTm.subst_mul, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope k _ Δ shifting [c, E₀]
    exact (prod_succ' scaledLinearShiftSeq k (pairT c' E₀')).eqTrans
      ((congrMul ih (scaledLinearShiftSeq_at k c' E₀')).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx]
            (pw c' k * ap2 (prodF linearShiftSeq) k E₀') * (c' * (E₀' + succ k)) ≐
            (pw c' k * c') * (ap2 (prodF linearShiftSeq) k E₀' * (E₀' + succ k))).eqTrans
          (congrMul (pw_succ c' k).eqSymm
            ((prod_succ' linearShiftSeq k E₀').eqTrans
              (congrMul (.eqRefl _) (linearShiftSeq_at k E₀'))).eqSymm)))

/-- Scale-invariant exponential Abel-Stirling lower bound: for any `c` and `E₀ ≥ 1`,
`2^S · (c · E₀)^{E₀} · ∏_{k < S} (c · (E₀ + k + 1)) ≤ (c · (E₀ + S))^{E₀ + S}`. -/
theorem abel_scaled_linear_ratio_exp_lower {E₀ : PTm n} (c S : PTm n)
    (hE₀ : Γ ⊢[PRAAx] le one E₀) :
    Γ ⊢[PRAAx] le (pw two S * pw (c * E₀) E₀ *
        ap2 (prodF scaledLinearShiftSeq) S (pairT c E₀))
      (pw (c * (E₀ + S)) (E₀ + S)) := by
  have h := mul_le_mul_left (pw c (E₀ + S)) (abel_linear_ratio_exp_lower S hE₀)
  have hL : Γ ⊢[PRAAx]
      pw two S * pw (c * E₀) E₀ * ap2 (prodF scaledLinearShiftSeq) S (pairT c E₀) ≐
      pw c (E₀ + S) * (pw two S * pw E₀ E₀ * ap2 (prodF linearShiftSeq) S E₀) :=
    (congrMul (congrMul (.eqRefl _) (pw_mul_bases c E₀ E₀))
      (prod_scaledLinearShiftSeq_eq c E₀ S)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx]
          pw two S * (pw c E₀ * pw E₀ E₀) * (pw c S * ap2 (prodF linearShiftSeq) S E₀) ≐
          (pw c E₀ * pw c S) * (pw two S * pw E₀ E₀ * ap2 (prodF linearShiftSeq) S E₀)).eqTrans
        (congrMul (pw_add c E₀ S).eqSymm (.eqRefl _)))
  exact le_congr hL.eqSymm (pw_mul_bases c (E₀ + S) (E₀ + S)).eqSymm h

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
