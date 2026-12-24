import IPRADerivations.Probability.IndependentConcentrationAndNetSelection

/-!
# Perturbed-Mesh Midpoint Lift Expectation & Lipschitz Prime-Band Approximation in `Prf PRAAx`

General finite-probability and periodic-mesh derivations in embedded iPRA (`Γ ⊢[PRAAx] φ`),
placed in `IPRADerivations/Probability/` with **zero `GRH/` imports**, providing the constructive
probabilistic expectation and geometric cell-tiling layer for random perturbed periodic meshes
and independent midpoint lift selection (cf. `RH-PRIME-BANDS.md` §§"What Remains to Close",
"Separate all the prime samples at once"):

1. **Point-Spike Sums/Products & Single-Coordinate Product-Space Marginals**
   (`sum_point_spike`, `prod_point_spike`, `prod_unit_spike`, `nonid_single_coord_marginal`,
   `uniform_single_coord_count`):
   - Exact evaluation `∑_{j < r} [j = i₀] · val(j) ≐ val(i₀)` and
     `∏_{j < r} H(j) ≐ W^{r ∸ 1} · H(i₀)` when all `j ≠ i₀` evaluate to `W`.
   - Exact single-coordinate marginal expectation
     `∑_{t < M^r} P_r(t) · g(dg M i₀ t, x) ≐ W^{r ∸ 1} · ∑_{a < M} w(i₀, a, x) · g(a, x)`
     on any `r`-fold non-identical product space, plus uniform count `W = M`.

2. **Exact Integer Interval Point Count & Perturbed Mesh Geometry**
   (`sum_inBandInd_exact`, `sum_inBandInd_le_width`, `interval_ad_count_bound`,
   `perturbed_cell_width_bounds`, `trimmed_cell_nonempty_and_gap`,
   `cell_midpoint_bounds_and_distance`, `perturbed_cell_midpoint_distance`):
   - Exact closed form `∑_{u < D} [lo ≤ u ≤ hi] ≐ (D ∸ lo) ∸ (D ∸ (hi + 1))` for `lo ≤ hi`,
     yielding `∑_{u < D} [|C + u - V| ≤ r] ≤ 2 r + 1` unconditionally for all `C, V, r, D`.
   - Perturbed cut positions `cutPos O lam δ m u = (O + m · lam + u) ∸ δ`: cell width bounds
     `[lam ∸ 2 δ, lam + 2 δ]`, nonempty doubly-trimmed interior when `2 δ + 4 τ < lam`, `2 τ` gap
     creation between singly-trimmed cells, and cell-midpoint distance `≤ lam + 2 δ`.

3. **Periodic Circle Mesh & Dimension-Free Cut-Proximity Bad-Event Probability**
   (`nominal_lattice_unique_within_radius`, `periodic_mesh_cut_proximity_bound`):
   - When `2 δ + 2 r < lam`, at most **one** nominal lattice cut `O + m · lam` on the line can lie
     within `δ + r` of `v`, yielding `D · #{bad cut ω < D^{M_mesh}} ≤ (2 r + 1) · D^{M_mesh}`
     independently of the number of cells `M_mesh` and lifted cuts `M_tot`.

4. **Unique Periodic Cell Tiling, Conditional Midpoint Lift Expectation, & Lipschitz Enclosure**
   (`sequence_interval_search`, `periodic_good_cut_unique_doubly_trimmed`,
   `conditional_midpoint_lift_expectation`, `doubly_trimmed_inclusion_expectation_enclosure`,
   `weighted_prime_band_expectation_enclosure`, `expectation_slack_implies_mean_lower`):
   - Away from the cut-proximity bad event (`r = 2 τ`), bounded search locates the unique
     cell/lift pair `(i_⋆, k_⋆)` whose doubly-trimmed lifted band can contain `v`.
   - Conditional on any good cut configuration `ω_cut`, independent midpoint lift selection with
     partition-of-unity weights `∑_{ℓ < K_lift} W₀(mid_j + ℓ · B_per) ≐ W_tot` and Lipschitz
     modulus `L_lip` achieves mass `W_tot^{M_mesh ∸ 1} · W₀(mid_{i_⋆} + k_⋆ · B_per)`, within
     `W_tot^{M_mesh ∸ 1} · L_lip · (lam + 2 δ)` of `W_tot^{M_mesh ∸ 1} · W₀(v)`.
   - Unconditional joint `(cut, lift)` expectation enclosure (`Ω_rem = D^{M_mesh ∸ 1} · W_tot^{M_mesh ∸ 1}`):
     `ad (jointDoublyTrimmedMass(v)) (D · Ω_rem · W₀(v)) ≤ Ω_rem · ((4 τ + 1) · W_tot + D · L_lip · (lam + 2 δ))`,
     and weighted prime-sum expectation enclosure across `p < P_cnt`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Probability.PerturbedMeshBandExpectation

open_ipra exports
open LeanProofs.IPRA.Probability.ProductPower
open LeanProofs.IPRA.Probability.UnionUtility
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Probability.IndependentConcentration

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_succ_eq_shift {m : ℕ} (t : PTm m) :
    Syn.subst (fun i => var i.succ) t = Syn.shift t := rfl

private theorem ad_add_right (a b d : PTm n) :
    Γ ⊢[PRAAx] ad (a + d) (b + d) ≐ ad a b := by
  refine .orE (le_total a b) ?_ ?_
  · have hab : (le a b :: Γ) ⊢[PRAAx] le a b := Prf.hyp0
    have he : (le a b :: Γ) ⊢[PRAAx] b ≐ a + monus b a := eq_add_of_le hab
    have hed : (le a b :: Γ) ⊢[PRAAx] b + d ≐ monus b a + (a + d) := by
      ipra_lc natEq he
    have hm1 : (le a b :: Γ) ⊢[PRAAx] monus (a + d) (b + d) ≐ zero :=
      Common.add_le_add hab (le_refl d)
    have hm2 : (le a b :: Γ) ⊢[PRAAx] monus (b + d) (a + d) ≐ monus b a :=
      (congrMonus hed (.eqRefl _)).eqTrans (add_monus (monus b a) (a + d))
    unfold ad
    ipra_lc natEq hm1 + natEq hm2 - natEq hab
  · have hba : (le b a :: Γ) ⊢[PRAAx] le b a := Prf.hyp0
    have he : (le b a :: Γ) ⊢[PRAAx] a ≐ b + monus a b := eq_add_of_le hba
    have hed : (le b a :: Γ) ⊢[PRAAx] a + d ≐ monus a b + (b + d) := by
      ipra_lc natEq he
    have hm1 : (le b a :: Γ) ⊢[PRAAx] monus (b + d) (a + d) ≐ zero :=
      Common.add_le_add hba (le_refl d)
    have hm2 : (le b a :: Γ) ⊢[PRAAx] monus (a + d) (b + d) ≐ monus a b :=
      (congrMonus hed (.eqRefl _)).eqTrans (add_monus (monus a b) (b + d))
    unfold ad
    ipra_lc natEq hm2 + natEq hm1 - natEq hba

private theorem ad_symm (a b : PTm n) :
    Γ ⊢[PRAAx] ad a b ≐ ad b a := by
  unfold ad; ipra_ring

private theorem ad_triangle (a b c : PTm n) :
    Γ ⊢[PRAAx] le (ad a c) (ad a b + ad b c) := by
  unfold ad
  have h1 := Common.le_add_monus (Γ := Γ) b a
  have h2 := Common.le_add_monus (Γ := Γ) c b
  have h3 := Common.le_add_monus (Γ := Γ) a b
  have h4 := Common.le_add_monus (Γ := Γ) b c
  refine .orE (le_total a c) ?_ ?_
  · have hac : (le a c :: Γ) ⊢[PRAAx] monus a c ≐ zero := Prf.hyp0
    have hca : (le a c :: Γ) ⊢[PRAAx] c ≐ a + monus c a := eq_add_of_le Prf.hyp0
    ipra_le sl h1.wk + sl h2.wk + 𝔞 (monus a b) + 𝔞 (monus b c) with
      natEq hca - natEq hac
  · have hca : (le c a :: Γ) ⊢[PRAAx] monus c a ≐ zero := Prf.hyp0
    have hac : (le c a :: Γ) ⊢[PRAAx] a ≐ c + monus a c := eq_add_of_le Prf.hyp0
    ipra_le sl h3.wk + sl h4.wk + 𝔞 (monus b a) + 𝔞 (monus c b) with
      natEq hac - natEq hca

private theorem ad_add_subadd (a₁ b₁ a₂ b₂ : PTm n) :
    Γ ⊢[PRAAx] le (ad (a₁ + a₂) (b₁ + b₂)) (ad a₁ b₁ + ad a₂ b₂) := by
  unfold ad
  have h1 := Common.le_add_monus (Γ := Γ) b₁ a₁
  have h2 := Common.le_add_monus (Γ := Γ) b₂ a₂
  have h3 := Common.le_add_monus (Γ := Γ) a₁ b₁
  have h4 := Common.le_add_monus (Γ := Γ) a₂ b₂
  refine .orE (le_total (a₁ + a₂) (b₁ + b₂)) ?_ ?_
  · have hle : (le (a₁ + a₂) (b₁ + b₂) :: Γ) ⊢[PRAAx] le (a₁ + a₂) (b₁ + b₂) := Prf.hyp0
    have hm0 : (le (a₁ + a₂) (b₁ + b₂) :: Γ) ⊢[PRAAx] monus (a₁ + a₂) (b₁ + b₂) ≐ zero := hle
    have heb := eq_add_of_le hle
    ipra_le sl h1.wk + sl h2.wk + 𝔞 (monus a₁ b₁) + 𝔞 (monus a₂ b₂) with
      natEq heb - natEq hm0
  · have hle : (le (b₁ + b₂) (a₁ + a₂) :: Γ) ⊢[PRAAx] le (b₁ + b₂) (a₁ + a₂) := Prf.hyp0
    have hm0 : (le (b₁ + b₂) (a₁ + a₂) :: Γ) ⊢[PRAAx] monus (b₁ + b₂) (a₁ + a₂) ≐ zero := hle
    have hea := eq_add_of_le hle
    ipra_le sl h3.wk + sl h4.wk + 𝔞 (monus b₁ a₁) + 𝔞 (monus b₂ a₂) with
      natEq hea - natEq hm0

private theorem ad_le_of_bounds {a b M : PTm n}
    (ha : Γ ⊢[PRAAx] le a M) (hb : Γ ⊢[PRAAx] le b M) :
    Γ ⊢[PRAAx] le (ad a b) M := by
  unfold ad
  refine .orE (le_total a b) ?_ ?_
  · have hab : (le a b :: Γ) ⊢[PRAAx] monus a b ≐ zero := Prf.hyp0
    have heb : (le a b :: Γ) ⊢[PRAAx] b ≐ a + monus b a := eq_add_of_le Prf.hyp0
    ipra_le sl hb.wk + 𝔞 a with natEq heb - natEq hab
  · have hba : (le b a :: Γ) ⊢[PRAAx] monus b a ≐ zero := Prf.hyp0
    have hea : (le b a :: Γ) ⊢[PRAAx] a ≐ b + monus a b := eq_add_of_le Prf.hyp0
    ipra_le sl ha.wk + 𝔞 b with natEq hea - natEq hba

private theorem ad_mul_left (c a b : PTm n) :
    Γ ⊢[PRAAx] ad (c * a) (c * b) ≐ c * ad a b := by
  unfold ad
  refine .orE (le_total a b) ?_ ?_
  · have hab : (le a b :: Γ) ⊢[PRAAx] le a b := Prf.hyp0
    have hcab : (le a b :: Γ) ⊢[PRAAx] monus (c * a) (c * b) ≐ zero :=
      mul_le_mul_left c hab
    have heb : (le a b :: Γ) ⊢[PRAAx] b ≐ a + monus b a := eq_add_of_le hab
    have hecb : (le a b :: Γ) ⊢[PRAAx] c * b ≐ c * monus b a + c * a := by
      ipra_lc 𝔞 c * natEq heb
    have hm2 : (le a b :: Γ) ⊢[PRAAx] monus (c * b) (c * a) ≐ c * monus b a :=
      (congrMonus hecb (.eqRefl _)).eqTrans (add_monus (c * monus b a) (c * a))
    ipra_lc natEq hcab + natEq hm2 - 𝔞 c * natEq hab
  · have hba : (le b a :: Γ) ⊢[PRAAx] le b a := Prf.hyp0
    have hcba : (le b a :: Γ) ⊢[PRAAx] monus (c * b) (c * a) ≐ zero :=
      mul_le_mul_left c hba
    have hea : (le b a :: Γ) ⊢[PRAAx] a ≐ b + monus a b := eq_add_of_le hba
    have heca : (le b a :: Γ) ⊢[PRAAx] c * a ≐ c * monus a b + c * b := by
      ipra_lc 𝔞 c * natEq hea
    have hm1 : (le b a :: Γ) ⊢[PRAAx] monus (c * a) (c * b) ≐ c * monus a b :=
      (congrMonus heca (.eqRefl _)).eqTrans (add_monus (c * monus a b) (c * b))
    ipra_lc natEq hm1 + natEq hcba - 𝔞 c * natEq hba

/-- Subadditivity of `ad` across bounded finite sums:
if `ad (A(i, pA)) (B(i, pB)) ≤ E(i, pE)` for all `i < N`, then
`ad (∑_{i < N} A(i, pA)) (∑_{i < N} B(i, pB)) ≤ ∑_{i < N} E(i, pE)`. -/
private theorem ad_sum_le_bounded (A B E : PTm 2) (pA pB pE N : PTm n)
    (hpt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (ad (inst2 A (var 0) (Syn.shift pA)) (inst2 B (var 0) (Syn.shift pB)))
         (inst2 E (var 0) (Syn.shift pE)))) :
    Γ ⊢[PRAAx] le (ad (ap2 (sumF A) N pA) (ap2 (sumF B) N pB)) (ap2 (sumF E) N pE) := by
  let P : Fm PTm (n + 1) :=
    le (ad (ap2 (sumF A) (var 0) (Syn.shift pA)) (ap2 (sumF B) (var 0) (Syn.shift pB)))
       (ap2 (sumF E) (var 0) (Syn.shift pE))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
        ad, PTm.subst_add, PTm.subst_monus]
      have esA := sum_zero (Γ := Γ) A pA
      have esB := sum_zero (Γ := Γ) B pB
      have esE := sum_zero (Γ := Γ) E pE
      have ead0 : Γ ⊢[PRAAx]
          monus (ap2 (sumF A) zero pA) (ap2 (sumF B) zero pB) +
            monus (ap2 (sumF B) zero pB) (ap2 (sumF A) zero pA) ≐ zero :=
        (congrAdd ((congrMonus esA esB).eqTrans (monus_zero zero))
          ((congrMonus esB esA).eqTrans (monus_zero zero))).eqTrans (add_zero zero)
      exact le_congr ead0.eqSymm esE.eqSymm (le_refl zero)
    · simp only [P, subst_le, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift, ad, PTm.subst_add, PTm.subst_monus]
      refine .impI ?_
      let k := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt k (Syn.shift N) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hk : Δ ⊢[PRAAx]
          le (ad (inst2 A k (Syn.shift pA)) (inst2 B k (Syn.shift pB)))
             (inst2 E k (Syn.shift pE)) :=
        (hpt.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
      have esA := sum_succ' (Γ := Δ) A k (Syn.shift pA)
      have esB := sum_succ' (Γ := Δ) B k (Syn.shift pB)
      have esE := sum_succ' (Γ := Δ) E k (Syn.shift pE)
      have ead_succ : Δ ⊢[PRAAx]
          ad (ap2 (sumF A) (succ k) (Syn.shift pA)) (ap2 (sumF B) (succ k) (Syn.shift pB)) ≐
          ad (ap2 (sumF A) k (Syn.shift pA) + inst2 A k (Syn.shift pA))
             (ap2 (sumF B) k (Syn.shift pB) + inst2 B k (Syn.shift pB)) :=
        congrAdd (congrMonus esA esB) (congrMonus esB esA)
      have hsub := ad_add_subadd (Γ := Δ)
        (ap2 (sumF A) k (Syn.shift pA)) (ap2 (sumF B) k (Syn.shift pB))
        (inst2 A k (Syn.shift pA)) (inst2 B k (Syn.shift pB))
      dsimp only [P] at ih
      unfold ad at ih hk hsub ead_succ
      ipra_le sl hsub + sl ih + sl hk with -natEq ead_succ + natEq esE
  simp only [P, subst_le, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ad, PTm.subst_add, PTm.subst_monus] at main
  exact main

/-! ## Section 1: Point-Spike Sums/Products & Single-Coordinate Product-Space Marginals -/

section SingleCoordMarginal

/-- **Point-spike sum identity**:
if `i₀ < r` and `H(j, x) ≐ 0` for all `j < r` with `j ≠ i₀`, then
`∑_{j < r} H(j, x) ≐ H(i₀, x)`. -/
theorem sum_point_spike (H : PTm 2) (r i₀ x : PTm n)
    (hi₀ : Γ ⊢[PRAAx] lt i₀ r)
    (hoff : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      neg (var 0 ≐ Syn.shift i₀) ⟶
      (inst2 H (var 0) (Syn.shift x) ≐ zero))) :
    Γ ⊢[PRAAx] ap2 (sumF H) r x ≐ inst2 H i₀ x := by
  let P : Fm PTm (n + 1) :=
    (le (var 0) (Syn.shift i₀) ⟶ ap2 (sumF H) (var 0) (Syn.shift x) ≐ zero) ⋏
    (lt (Syn.shift i₀) (var 0) ⟶ ap2 (sumF H) (var 0) (Syn.shift x) ≐ Syn.shift (inst2 H i₀ x))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst r) := by
    refine qfIndUpTo r ⟨⟨le_QF _ _, trivial⟩, ⟨lt_QF _ _, trivial⟩⟩ ?_ ?_
    · simp only [P, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, Fm.subst_eq, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      refine .andI (.impI (sum_zero H x)) (.impI (lt_zero_absurd _ Prf.hyp0))
    · simp only [P, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, Fm.subst_eq, subst_ap2,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt k (Syn.shift r) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have hk : Δ ⊢[PRAAx] lt k (Syn.shift r) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have es := sum_succ' (Γ := Δ) H k (Syn.shift x)
      refine .andI (.impI ?_) (.impI ?_)
      · let Δ1 : List (Fm PTm (n + 1)) := le (succ k) (Syn.shift i₀) :: Δ
        change Δ1 ⊢[PRAAx] _
        have hsk : Δ1 ⊢[PRAAx] le (succ k) (Syn.shift i₀) := Prf.hyp0
        have ih1 : Δ1 ⊢[PRAAx] ap2 (sumF H) k (Syn.shift x) ≐ zero :=
          ih.andE₁.wk.impE (le_of_lt hsk)
        have hHk : Δ1 ⊢[PRAAx] inst2 H k (Syn.shift x) ≐ zero :=
          ((hoff.allOpen.wk.wk.wk : Δ1 ⊢[PRAAx] _).impE hk.wk).impE (Common.ne_of_lt hsk)
        ipra_lc natEq es.wk + natEq ih1 + natEq hHk
      · let Δ2 : List (Fm PTm (n + 1)) := lt (Syn.shift i₀) (succ k) :: Δ
        change Δ2 ⊢[PRAAx] _
        have hik : Δ2 ⊢[PRAAx] le (Syn.shift i₀) k := Order.le_of_lt_succ Prf.hyp0
        have hk2 : Δ2 ⊢[PRAAx] lt k (Syn.shift r) := hk.wk
        have ih2_base : Δ2 ⊢[PRAAx] P := ih.wk
        have es2 : Δ2 ⊢[PRAAx] _ := es.wk
        ipra_cases (eq_or_ne k (Syn.shift i₀)) as [heq, hne] with [hk2, ih2_base, es2, hik]
        · let Δe : List (Fm PTm (n + 1)) := (k ≐ Syn.shift i₀) :: Δ2
          change Δe ⊢[PRAAx] _
          have ih1 : Δe ⊢[PRAAx] ap2 (sumF H) k (Syn.shift x) ≐ zero :=
            ih2_base.andE₁.impE (le_congr (.eqRefl k) heq (le_refl k))
          have hHi : Δe ⊢[PRAAx] inst2 H k (Syn.shift x) ≐ Syn.shift (inst2 H i₀ x) := by
            rw [ProductPower.shift_inst2' H i₀ x]
            exact congrInst2 H heq (.eqRefl _)
          ipra_lc natEq es2 + natEq ih1 + natEq hHi
        · let Δn : List (Fm PTm (n + 1)) := neg (k ≐ Syn.shift i₀) :: Δ2
          change Δn ⊢[PRAAx] _
          have hik_lt : Δn ⊢[PRAAx] lt (Syn.shift i₀) k :=
            Order.lt_of_le_of_ne hik (.impI (hne.wk.impE Prf.hyp0.eqSymm))
          have ih2 : Δn ⊢[PRAAx] ap2 (sumF H) k (Syn.shift x) ≐ Syn.shift (inst2 H i₀ x) :=
            ih2_base.andE₂.impE hik_lt
          have hHk : Δn ⊢[PRAAx] inst2 H k (Syn.shift x) ≐ zero :=
            ((hoff.allOpen.wk.wk.wk.wk : Δn ⊢[PRAAx] _).impE hk2).impE hne
          ipra_lc natEq es2 + natEq ih2 + natEq hHk
  simp only [P, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, Fm.subst_eq, subst_ap2,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main.andE₂.impE hi₀

/-- **Point-spike product identity**:
if `i₀ < r` and every factor `j < r` with `j ≠ i₀` equals `W`, then
`∏_{j < r} H(j, x) ≐ W^{r ∸ 1} · H(i₀, x)`. -/
theorem prod_point_spike (H : PTm 2) (r i₀ W x : PTm n)
    (hi₀ : Γ ⊢[PRAAx] lt i₀ r)
    (hoff : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      neg (var 0 ≐ Syn.shift i₀) ⟶
      (inst2 H (var 0) (Syn.shift x) ≐ Syn.shift W))) :
    Γ ⊢[PRAAx] ap2 (prodF H) r x ≐ pw W (pred r) * inst2 H i₀ x := by
  let P : Fm PTm (n + 1) :=
    (le (var 0) (Syn.shift i₀) ⟶ ap2 (prodF H) (var 0) (Syn.shift x) ≐ pw (Syn.shift W) (var 0)) ⋏
    (lt (Syn.shift i₀) (var 0) ⟶
      ap2 (prodF H) (var 0) (Syn.shift x) ≐
        pw (Syn.shift W) (pred (var 0)) * Syn.shift (inst2 H i₀ x))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst r) := by
    refine qfIndUpTo r ⟨⟨le_QF _ _, trivial⟩, ⟨lt_QF _ _, trivial⟩⟩ ?_ ?_
    · simp only [P, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, Fm.subst_eq, subst_ap2,
        PTm.subst_mul, PTm.subst_pred, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      refine .andI (.impI ?_) (.impI ?_)
      · exact (prod_zero H x).eqTrans (pw_zero W).eqSymm
      · exact lt_zero_absurd _ Prf.hyp0
    · simp only [P, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, Fm.subst_eq, subst_ap2,
        PTm.subst_mul, PTm.subst_pred, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt k (Syn.shift r) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have hk : Δ ⊢[PRAAx] lt k (Syn.shift r) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have ep := Probability.ProductReplacement.prod_succ' (Γ := Δ) H k (Syn.shift x)
      refine .andI (.impI ?_) (.impI ?_)
      · let Δ1 : List (Fm PTm (n + 1)) := le (succ k) (Syn.shift i₀) :: Δ
        change Δ1 ⊢[PRAAx] _
        have hsk : Δ1 ⊢[PRAAx] le (succ k) (Syn.shift i₀) := Prf.hyp0
        have hkle : Δ1 ⊢[PRAAx] le k (Syn.shift i₀) := le_of_lt hsk
        have hkne : Δ1 ⊢[PRAAx] neg (k ≐ Syn.shift i₀) := Common.ne_of_lt hsk
        have ih1 : Δ1 ⊢[PRAAx] ap2 (prodF H) k (Syn.shift x) ≐ pw (Syn.shift W) k :=
          ih.andE₁.wk.impE hkle
        have hHk : Δ1 ⊢[PRAAx] inst2 H k (Syn.shift x) ≐ Syn.shift W :=
          ((hoff.allOpen.wk.wk.wk : Δ1 ⊢[PRAAx] _).impE hk.wk).impE hkne
        have epw : Δ1 ⊢[PRAAx] pw (Syn.shift W) (succ k) ≐ pw (Syn.shift W) k * Syn.shift W :=
          pw_succ _ _
        ipra_lc natEq ep.wk + natEq ih1 * 𝔞 (inst2 H k (Syn.shift x)) +
          𝔞 (pw (Syn.shift W) k) * natEq hHk - natEq epw
      · let Δ2 : List (Fm PTm (n + 1)) := lt (Syn.shift i₀) (succ k) :: Δ
        change Δ2 ⊢[PRAAx] _
        have hik : Δ2 ⊢[PRAAx] le (Syn.shift i₀) k := Order.le_of_lt_succ Prf.hyp0
        have epred : Δ2 ⊢[PRAAx] pw (Syn.shift W) (pred (succ k)) ≐ pw (Syn.shift W) k :=
          congrAp2 powF (pred_succ k) (.eqRefl _)
        have hk2 : Δ2 ⊢[PRAAx] lt k (Syn.shift r) := hk.wk
        have ih2_base : Δ2 ⊢[PRAAx] P := ih.wk
        have ep2 : Δ2 ⊢[PRAAx] _ := ep.wk
        ipra_cases (eq_or_ne k (Syn.shift i₀)) as [heq, hne] with
          [hk2, ih2_base, ep2, hik, epred]
        · let Δe : List (Fm PTm (n + 1)) := (k ≐ Syn.shift i₀) :: Δ2
          change Δe ⊢[PRAAx] _
          have hkle : Δe ⊢[PRAAx] le k (Syn.shift i₀) :=
            le_congr (.eqRefl k) heq (le_refl k)
          have ih1 : Δe ⊢[PRAAx] ap2 (prodF H) k (Syn.shift x) ≐ pw (Syn.shift W) k :=
            ih2_base.andE₁.impE hkle
          have hHi : Δe ⊢[PRAAx] inst2 H k (Syn.shift x) ≐ Syn.shift (inst2 H i₀ x) := by
            rw [ProductPower.shift_inst2' H i₀ x]
            exact congrInst2 H heq (.eqRefl _)
          ipra_lc natEq ep2 + natEq ih1 * 𝔞 (inst2 H k (Syn.shift x)) +
            𝔞 (pw (Syn.shift W) k) * natEq hHi -
            natEq epred * 𝔞 (Syn.shift (inst2 H i₀ x))
        · let Δn : List (Fm PTm (n + 1)) := neg (k ≐ Syn.shift i₀) :: Δ2
          change Δn ⊢[PRAAx] _
          have hik_lt : Δn ⊢[PRAAx] lt (Syn.shift i₀) k :=
            Order.lt_of_le_of_ne hik (.impI (hne.wk.impE Prf.hyp0.eqSymm))
          have hk1 : Δn ⊢[PRAAx] le one k := by
            ipra_le sl hik_lt + 𝔞 (Syn.shift i₀)
          have hks : Δn ⊢[PRAAx] k ≐ succ (pred k) := Common.pos_of_one_le hk1
          have ih2 : Δn ⊢[PRAAx] ap2 (prodF H) k (Syn.shift x) ≐
              pw (Syn.shift W) (pred k) * Syn.shift (inst2 H i₀ x) :=
            ih2_base.andE₂.impE hik_lt
          have hHk : Δn ⊢[PRAAx] inst2 H k (Syn.shift x) ≐ Syn.shift W :=
            ((hoff.allOpen.wk.wk.wk.wk : Δn ⊢[PRAAx] _).impE hk2).impE hne
          have epw : Δn ⊢[PRAAx] pw (Syn.shift W) k ≐ pw (Syn.shift W) (pred k) * Syn.shift W :=
            (congrAp2 powF hks (.eqRefl _)).eqTrans (pw_succ _ _)
          ipra_lc natEq ep2 + natEq ih2 * 𝔞 (inst2 H k (Syn.shift x)) +
            (𝔞 (pw (Syn.shift W) (pred k)) * 𝔞 (Syn.shift (inst2 H i₀ x))) * natEq hHk -
            natEq epw * 𝔞 (Syn.shift (inst2 H i₀ x)) -
            natEq epred * 𝔞 (Syn.shift (inst2 H i₀ x))
  simp only [P, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, Fm.subst_eq, subst_ap2,
    PTm.subst_mul, PTm.subst_pred, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main.andE₂.impE hi₀

/-- Unit-background point-spike product identity (`W = 1`):
`∏_{j < r} H(j, x) ≐ H(i₀, x)` when `i₀ < r` and `H(j, x) ≐ 1` for all `j ≠ i₀`. -/
theorem prod_unit_spike (H : PTm 2) (r i₀ x : PTm n)
    (hi₀ : Γ ⊢[PRAAx] lt i₀ r)
    (hoff : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      neg (var 0 ≐ Syn.shift i₀) ⟶
      (inst2 H (var 0) (Syn.shift x) ≐ one))) :
    Γ ⊢[PRAAx] ap2 (prodF H) r x ≐ inst2 H i₀ x := by
  have hone_s : Syn.shift (one : PTm n) = one := by simp [Syn.shift, one]
  have hoff' : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      neg (var 0 ≐ Syn.shift i₀) ⟶
      (inst2 H (var 0) (Syn.shift x) ≐ Syn.shift one)) := by
    rw [hone_s]; exact hoff
  have h1 := prod_point_spike H r i₀ one x hi₀ hoff'
  have h2 : Γ ⊢[PRAAx] pw one (pred r) ≐ one := pw_base_one (pred r)
  ipra_lc natEq h1 + natEq h2 * 𝔞 (inst2 H i₀ x)

/-- Coordinate-spike 3-variable observable `F(j, a, ⟨i₀, x⟩) = eqb j i₀ · g(a, x) + (1 ∸ eqb j i₀)`. -/
def singleCoordSpike3 (g : PTm 2) : PTm 3 :=
  eqb (var 0) (fstT (var 2)) * Syn.subst ![var 1, sndT (var 2)] g +
    monus one (eqb (var 0) (fstT (var 2)))

theorem singleCoordSpike3_at (g : PTm 2) (j a i₀ x : PTm n) :
    Γ ⊢[PRAAx] inst3 (singleCoordSpike3 g) j a (pairT i₀ x) ≐
      eqb j i₀ * inst2 g a x + monus one (eqb j i₀) := by
  have hg : Syn.subst ![j, a, pairT i₀ x] (Syn.subst ![var 1, sndT (var 2)] g) =
      inst2 g a (sndT (pairT i₀ x)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst3 (singleCoordSpike3 g) j a (pairT i₀ x) =
      eqb j (fstT (pairT i₀ x)) * inst2 g a (sndT (pairT i₀ x)) +
        monus one (eqb j (fstT (pairT i₀ x))) := by
    simp only [singleCoordSpike3, inst3, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
      subst_eqb, subst_fstT, Syn.subst_var, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, hg]
    rfl
  rw [hrw]
  have ei : Γ ⊢[PRAAx] eqb j (fstT (pairT i₀ x)) ≐ eqb j i₀ :=
    Common.congrEqb (.eqRefl j) (fst_pair i₀ x)
  have ex : Γ ⊢[PRAAx] inst2 g a (sndT (pairT i₀ x)) ≐ inst2 g a x :=
    congrInst2 g (.eqRefl a) (snd_pair i₀ x)
  exact congrAdd (congrMul ei ex) (congrMonus (.eqRefl one) ei)

/-- Lift a 3-variable weight `w(j, a, x)` to ignore `i₀` in `⟨i₀, x⟩`. -/
def liftWeightSpike3 (w : PTm 3) : PTm 3 :=
  Syn.subst ![var 0, var 1, sndT (var 2)] w

theorem liftWeightSpike3_at (w : PTm 3) (j a i₀ x : PTm n) :
    Γ ⊢[PRAAx] inst3 (liftWeightSpike3 w) j a (pairT i₀ x) ≐ inst3 w j a x := by
  have hrw : inst3 (liftWeightSpike3 w) j a (pairT i₀ x) =
      inst3 w j a (sndT (pairT i₀ x)) := by
    simp only [liftWeightSpike3, inst3, Syn.subst_subst]
    congr 1; funext k; fin_cases k <;> simp
  rw [hrw]
  exact congrInst3 w (.eqRefl j) (.eqRefl a) (snd_pair i₀ x)

/-- Outcome-level single-coordinate weighted observable
`P_r(t) · g(dg M i₀ t, x)` over `0 = t`, `1 = ⟨⟨i₀, r⟩, ⟨M, x⟩⟩`. -/
def nonidSingleCoordWeightedBody (w : PTm 3) (g : PTm 2) : PTm 2 :=
  let ir := fstT (var 1)
  let mx := sndT (var 1)
  let i₀ := fstT ir
  let r := sndT ir
  let M := fstT mx
  let x := sndT mx
  ap2 (prodF (nonidDigitBody w)) r (pairT (var 0) mx) *
    Syn.subst ![dg M i₀ (var 0), x] g

theorem nonidSingleCoordWeightedBody_at (w : PTm 3) (g : PTm 2) (t i₀ r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (nonidSingleCoordWeightedBody w g) t
        (pairT (pairT i₀ r) (pairT M x)) ≐
      nonidWeight w r t M x * inst2 g (dg M i₀ t) x := by
  let par := pairT (pairT i₀ r) (pairT M x)
  have hg : Syn.subst ![t, par]
      (Syn.subst ![dg (fstT (sndT (var 1))) (fstT (fstT (var 1))) (var 0), sndT (sndT (var 1))] g) =
      inst2 g (dg (fstT (sndT par)) (fstT (fstT par)) t) (sndT (sndT par)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 (nonidSingleCoordWeightedBody w g) t par =
      ap2 (prodF (nonidDigitBody w)) (sndT (fstT par)) (pairT t (sndT par)) *
        inst2 g (dg (fstT (sndT par)) (fstT (fstT par)) t) (sndT (sndT par)) := by
    simp only [nonidSingleCoordWeightedBody, inst2, PTm.subst_mul, subst_ap2, subst_pairT,
      subst_fstT, subst_sndT, Syn.subst_var, hg]
    rfl
  rw [hrw]
  have ei : Γ ⊢[PRAAx] fstT (fstT par) ≐ i₀ := (fst_pair _ _).fstE
  have er : Γ ⊢[PRAAx] sndT (fstT par) ≐ r := (fst_pair _ _).sndE
  have eM : Γ ⊢[PRAAx] fstT (sndT par) ≐ M := (snd_pair _ _).fstE
  have ex : Γ ⊢[PRAAx] sndT (sndT par) ≐ x := (snd_pair _ _).sndE
  have emx : Γ ⊢[PRAAx] sndT par ≐ pairT M x := snd_pair _ _
  exact congrMul
    (congrAp2 (prodF (nonidDigitBody w)) er (congrPairT (.eqRefl t) emx))
    (congrInst2 g (congrAp2 remF (congrAp2 quoF (.eqRefl t) (congrAp2 powF ei eM)) eM) ex)

/-- Lift a 2-variable observable `g(a, x)` (`0 = a`, `1 = x`) to `0 = a`, `1 = ⟨i₀, x⟩`. -/
def liftCoordObs2 (g : PTm 2) : PTm 2 :=
  Syn.subst ![var 0, sndT (var 1)] g

theorem liftCoordObs2_at (g : PTm 2) (a i₀ x : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftCoordObs2 g) a (pairT i₀ x) ≐ inst2 g a x := by
  have hrw : inst2 (liftCoordObs2 g) a (pairT i₀ x) = inst2 g a (sndT (pairT i₀ x)) := by
    simp only [liftCoordObs2, inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  rw [hrw]
  exact congrInst2 g (.eqRefl a) (snd_pair i₀ x)

/-- **Single-Coordinate Marginal Expectation on a Non-Identical `r`-Fold Product Space**:
for `1 ≤ M`, `i₀ < r`, and `∑_{a < M} w(j, a, x) ≐ W` for all `j < r` with `j ≠ i₀`,
`∑_{t < M^r} P_r(t) · g(dg M i₀ t, x) ≐ W^{r ∸ 1} · ∑_{a < M} w(i₀, a, x) · g(a, x)`. -/
theorem nonid_single_coord_marginal (w : PTm 3) (g : PTm 2) (r M W i₀ x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M)
    (hi₀ : Γ ⊢[PRAAx] lt i₀ r)
    (hW_off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      neg (var 0 ≐ Syn.shift i₀) ⟶
      (ap2 (sumF (coordOutcomeBody w)) (Syn.shift M) (pairT (var 0) (Syn.shift x)) ≐ Syn.shift W))) :
    Γ ⊢[PRAAx] ap2 (sumF (nonidSingleCoordWeightedBody w g)) (pw M r)
        (pairT (pairT i₀ r) (pairT M x)) ≐
      pw W (pred r) *
        ap2 (sumF (mulBody (coordOutcomeBody w) (liftCoordObs2 g))) M (pairT i₀ x) := by
  let wL := liftWeightSpike3 w
  let FL := singleCoordSpike3 g
  let parL := pairT i₀ x
  have hexp := nonid_product_expect_prod wL FL r M parL hM1
  have hLHS : Γ ⊢[PRAAx]
      ap2 (sumF (nonidSingleCoordWeightedBody w g)) (pw M r) (pairT (pairT i₀ r) (pairT M x)) ≐
      ap2 (sumF (nonidWeightedProdBody wL FL)) (pw M r) (pairT r (pairT M parL)) := by
    refine sum_congr_bounded _ _ _ _ (pw M r) (.allI (.impI ?_))
    let t := (var 0 : PTm (n + 1))
    let Δt : List (Fm PTm (n + 1)) := lt t (Syn.shift (pw M r)) :: Γ.map Fm.shift
    change Δt ⊢[PRAAx] _
    simp only [shift_pairT]
    have hparL_s : Syn.shift parL = pairT (Syn.shift i₀) (Syn.shift x) := by simp [parL, Syn.shift]
    rw [hparL_s]
    have e1 := nonidSingleCoordWeightedBody_at (Γ := Δt) w g t (Syn.shift i₀) (Syn.shift r) (Syn.shift M) (Syn.shift x)
    have e2 := nonidWeightedProdBody_at (Γ := Δt) wL FL t (Syn.shift r) (Syn.shift M) (pairT (Syn.shift i₀) (Syn.shift x))
    have eW : Δt ⊢[PRAAx]
        nonidWeight wL (Syn.shift r) t (Syn.shift M) (pairT (Syn.shift i₀) (Syn.shift x)) ≐
        nonidWeight w (Syn.shift r) t (Syn.shift M) (Syn.shift x) := by
      unfold nonidWeight
      refine prod_congr_bounded _ _ _ _ (Syn.shift r) (.allI (.impI ?_))
      let Δj : List (Fm PTm (n + 1 + 1)) := lt (var 0) (Syn.shift (Syn.shift r)) :: Δt.map Fm.shift
      change Δj ⊢[PRAAx] _
      simp only [shift_pairT]
      exact (nonidDigitBody_at wL (var 0) (Syn.shift t) (Syn.shift (Syn.shift M)) _).eqTrans
        ((liftWeightSpike3_at w (var 0) _ (Syn.shift (Syn.shift i₀)) (Syn.shift (Syn.shift x))).eqTrans
          (nonidDigitBody_at w (var 0) (Syn.shift t) (Syn.shift (Syn.shift M)) _).eqSymm)
    have hi₀' : Δt ⊢[PRAAx] lt (Syn.shift i₀) (Syn.shift r) := by
      have hs := hi₀.shift; simp only [Fm.shift, subst_lt] at hs; exact (hs.wk : Δt ⊢[PRAAx] _)
    have eF : Δt ⊢[PRAAx]
        nonidProdObs FL (Syn.shift r) t (Syn.shift M) (pairT (Syn.shift i₀) (Syn.shift x)) ≐
        inst2 g (dg (Syn.shift M) (Syn.shift i₀) t) (Syn.shift x) := by
      unfold nonidProdObs
      have hsp := prod_unit_spike (Γ := Δt) (nonidDigitBody FL) (Syn.shift r) (Syn.shift i₀)
        (pairT t (pairT (Syn.shift M) (pairT (Syn.shift i₀) (Syn.shift x)))) hi₀' (.allI (.impI (.impI ?_)))
      · refine hsp.eqTrans ?_
        have eat := nonidDigitBody_at (Γ := Δt) FL (Syn.shift i₀) t (Syn.shift M) (pairT (Syn.shift i₀) (Syn.shift x))
        have esp := singleCoordSpike3_at (Γ := Δt) g (Syn.shift i₀) (dg (Syn.shift M) (Syn.shift i₀) t) (Syn.shift i₀) (Syn.shift x)
        have heqb1 : Δt ⊢[PRAAx] eqb (Syn.shift i₀) (Syn.shift i₀) ≐ one := eqb_of_eq (.eqRefl _)
        have hmon0 : Δt ⊢[PRAAx] monus one (eqb (Syn.shift i₀) (Syn.shift i₀)) ≐ zero :=
          (congrMonus (.eqRefl one) heqb1).eqTrans (monus_self one)
        ipra_lc natEq eat + natEq esp +
          natEq heqb1 * 𝔞 (inst2 g (dg (Syn.shift M) (Syn.shift i₀) t) (Syn.shift x)) +
          natEq hmon0
      · let j := (var 0 : PTm (n + 1 + 1))
        let Δj : List (Fm PTm (n + 1 + 1)) :=
          neg (j ≐ Syn.shift (Syn.shift i₀)) :: lt j (Syn.shift (Syn.shift r)) :: Δt.map Fm.shift
        change Δj ⊢[PRAAx] _
        have hjne : Δj ⊢[PRAAx] neg (j ≐ Syn.shift (Syn.shift i₀)) := Prf.hyp0
        simp only [shift_pairT]
        have eat := nonidDigitBody_at (Γ := Δj) FL j (Syn.shift t) (Syn.shift (Syn.shift M))
          (pairT (Syn.shift (Syn.shift i₀)) (Syn.shift (Syn.shift x)))
        have esp := singleCoordSpike3_at (Γ := Δj) g j (dg (Syn.shift (Syn.shift M)) j (Syn.shift t))
          (Syn.shift (Syn.shift i₀)) (Syn.shift (Syn.shift x))
        have heqb0 : Δj ⊢[PRAAx] eqb j (Syn.shift (Syn.shift i₀)) ≐ zero := eqb_of_ne hjne
        have hmon1 : Δj ⊢[PRAAx] monus one (eqb j (Syn.shift (Syn.shift i₀))) ≐ one :=
          (congrMonus (.eqRefl one) heqb0).eqTrans (monus_zero one)
        ipra_lc natEq eat + natEq esp +
          natEq heqb0 * 𝔞 (inst2 g (dg (Syn.shift (Syn.shift M)) j (Syn.shift t)) (Syn.shift (Syn.shift x))) +
          natEq hmon1
    ipra_lc natEq e1 - natEq e2 -
      natEq eW * 𝔞 (nonidProdObs FL (Syn.shift r) t (Syn.shift M) (pairT (Syn.shift i₀) (Syn.shift x))) -
      𝔞 (nonidWeight w (Syn.shift r) t (Syn.shift M) (Syn.shift x)) * natEq eF
  have hRHS : Γ ⊢[PRAAx]
      ap2 (prodF (coordSumBody (wL * FL))) r (pairT M parL) ≐
      pw W (pred r) *
        ap2 (sumF (mulBody (coordOutcomeBody w) (liftCoordObs2 g))) M (pairT i₀ x) := by
    have hsp := prod_point_spike (Γ := Γ) (coordSumBody (wL * FL)) r i₀ W (pairT M parL) hi₀
      (.allI (.impI (.impI ?_)))
    · have hat : Γ ⊢[PRAAx] inst2 (coordSumBody (wL * FL)) i₀ (pairT M parL) ≐
          ap2 (sumF (mulBody (coordOutcomeBody w) (liftCoordObs2 g))) M (pairT i₀ x) := by
        refine (coordSumBody_at (wL * FL) i₀ M parL).eqTrans ?_
        refine sum_congr_bounded _ _ _ _ M (.allI (.impI ?_))
        let a := (var 0 : PTm (n + 1))
        let Δa : List (Fm PTm (n + 1)) := lt a (Syn.shift M) :: Γ.map Fm.shift
        change Δa ⊢[PRAAx] _
        have hparL_s : Syn.shift parL = pairT (Syn.shift i₀) (Syn.shift x) := by simp [parL, Syn.shift]
        simp only [shift_pairT, hparL_s, inst2_mulBody]
        have eL := coordOutcomeBody_at (Γ := Δa) (wL * FL) a (Syn.shift i₀) (pairT (Syn.shift i₀) (Syn.shift x))
        have hmul3 : inst3 (wL * FL) (Syn.shift i₀) a (pairT (Syn.shift i₀) (Syn.shift x)) =
            inst3 wL (Syn.shift i₀) a (pairT (Syn.shift i₀) (Syn.shift x)) *
            inst3 FL (Syn.shift i₀) a (pairT (Syn.shift i₀) (Syn.shift x)) := by
          simp [inst3]
        rw [hmul3] at eL
        have ew := liftWeightSpike3_at (Γ := Δa) w (Syn.shift i₀) a (Syn.shift i₀) (Syn.shift x)
        have ef := singleCoordSpike3_at (Γ := Δa) g (Syn.shift i₀) a (Syn.shift i₀) (Syn.shift x)
        have heqb1 : Δa ⊢[PRAAx] eqb (Syn.shift i₀) (Syn.shift i₀) ≐ one := eqb_of_eq (.eqRefl _)
        have hmon0 : Δa ⊢[PRAAx] monus one (eqb (Syn.shift i₀) (Syn.shift i₀)) ≐ zero :=
          (congrMonus (.eqRefl one) heqb1).eqTrans (monus_self one)
        have eRw := coordOutcomeBody_at (Γ := Δa) w a (Syn.shift i₀) (Syn.shift x)
        have eRg := liftCoordObs2_at (Γ := Δa) g a (Syn.shift i₀) (Syn.shift x)
        ipra_lc natEq eL +
          natEq ew * 𝔞 (inst3 FL (Syn.shift i₀) a (pairT (Syn.shift i₀) (Syn.shift x))) +
          𝔞 (inst3 w (Syn.shift i₀) a (Syn.shift x)) *
            (natEq ef + natEq heqb1 * 𝔞 (inst2 g a (Syn.shift x)) + natEq hmon0) -
          natEq eRw * 𝔞 (inst2 (liftCoordObs2 g) a (pairT (Syn.shift i₀) (Syn.shift x))) -
          𝔞 (inst3 w (Syn.shift i₀) a (Syn.shift x)) * natEq eRg
      ipra_lc natEq hsp + 𝔞 (pw W (pred r)) * natEq hat
    · let j := (var 0 : PTm (n + 1))
      let Δj : List (Fm PTm (n + 1)) :=
        neg (j ≐ Syn.shift i₀) :: lt j (Syn.shift r) :: Γ.map Fm.shift
      change Δj ⊢[PRAAx] _
      have hjne : Δj ⊢[PRAAx] neg (j ≐ Syn.shift i₀) := Prf.hyp0
      have hjlt : Δj ⊢[PRAAx] lt j (Syn.shift r) := Prf.hyp1
      have hWj : Δj ⊢[PRAAx]
          ap2 (sumF (coordOutcomeBody w)) (Syn.shift M) (pairT j (Syn.shift x)) ≐ Syn.shift W :=
        ((hW_off.allOpen.wk.wk : Δj ⊢[PRAAx] _).impE hjlt).impE hjne
      have hparL_s : Syn.shift parL = pairT (Syn.shift i₀) (Syn.shift x) := by simp [parL, Syn.shift]
      simp only [shift_pairT, hparL_s]
      refine (coordSumBody_at (wL * FL) j (Syn.shift M) (pairT (Syn.shift i₀) (Syn.shift x))).eqTrans ?_
      refine (.eqTrans ?_ hWj)
      refine sum_congr_bounded _ _ _ _ (Syn.shift M) (.allI (.impI ?_))
      let a := (var 0 : PTm (n + 1 + 1))
      let Δa : List (Fm PTm (n + 1 + 1)) := lt a (Syn.shift (Syn.shift M)) :: Δj.map Fm.shift
      change Δa ⊢[PRAAx] _
      simp only [shift_pairT]
      have hjne' : Δa ⊢[PRAAx] neg (Syn.shift j ≐ Syn.shift (Syn.shift i₀)) := by
        have hs := hjne.shift; simp only [Fm.shift, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot] at hs
        exact (hs.wk : Δa ⊢[PRAAx] _)
      have eL := coordOutcomeBody_at (Γ := Δa) (wL * FL) a (Syn.shift j)
        (pairT (Syn.shift (Syn.shift i₀)) (Syn.shift (Syn.shift x)))
      have hmul3 : inst3 (wL * FL) (Syn.shift j) a (pairT (Syn.shift (Syn.shift i₀)) (Syn.shift (Syn.shift x))) =
          inst3 wL (Syn.shift j) a (pairT (Syn.shift (Syn.shift i₀)) (Syn.shift (Syn.shift x))) *
          inst3 FL (Syn.shift j) a (pairT (Syn.shift (Syn.shift i₀)) (Syn.shift (Syn.shift x))) := by
        simp [inst3]
      rw [hmul3] at eL
      have ew := liftWeightSpike3_at (Γ := Δa) w (Syn.shift j) a (Syn.shift (Syn.shift i₀)) (Syn.shift (Syn.shift x))
      have ef := singleCoordSpike3_at (Γ := Δa) g (Syn.shift j) a (Syn.shift (Syn.shift i₀)) (Syn.shift (Syn.shift x))
      have heqb0 : Δa ⊢[PRAAx] eqb (Syn.shift j) (Syn.shift (Syn.shift i₀)) ≐ zero := eqb_of_ne hjne'
      have hmon1 : Δa ⊢[PRAAx] monus one (eqb (Syn.shift j) (Syn.shift (Syn.shift i₀))) ≐ one :=
        (congrMonus (.eqRefl one) heqb0).eqTrans (monus_zero one)
      have eRw := coordOutcomeBody_at (Γ := Δa) w a (Syn.shift j) (Syn.shift (Syn.shift x))
      ipra_lc natEq eL +
        natEq ew * 𝔞 (inst3 FL (Syn.shift j) a (pairT (Syn.shift (Syn.shift i₀)) (Syn.shift (Syn.shift x)))) +
        𝔞 (inst3 w (Syn.shift j) a (Syn.shift (Syn.shift x))) *
          (natEq ef + natEq heqb0 * 𝔞 (inst2 g a (Syn.shift (Syn.shift x))) + natEq hmon1) -
        natEq eRw
  exact hLHS.eqTrans (hexp.eqTrans hRHS)

/-- Uniform single-coordinate observable `g(dg M i₀ t, x)` over `0 = t`, `1 = ⟨i₀, ⟨M, x⟩⟩`. -/
def uniformSingleCoordBody (g : PTm 2) : PTm 2 :=
  let i₀ := fstT (var 1)
  let mx := sndT (var 1)
  let M := fstT mx
  let x := sndT mx
  Syn.subst ![dg M i₀ (var 0), x] g

theorem uniformSingleCoordBody_at (g : PTm 2) (t i₀ M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (uniformSingleCoordBody g) t (pairT i₀ (pairT M x)) ≐
      inst2 g (dg M i₀ t) x := by
  let par := pairT i₀ (pairT M x)
  have hrw : inst2 (uniformSingleCoordBody g) t par =
      inst2 g (dg (fstT (sndT par)) (fstT par) t) (sndT (sndT par)) := by
    simp only [uniformSingleCoordBody, inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  rw [hrw]
  exact congrInst2 g
    (congrAp2 remF (congrAp2 quoF (.eqRefl t) (congrAp2 powF (fst_pair _ _) (snd_pair _ _).fstE))
      (snd_pair _ _).fstE)
    (snd_pair _ _).sndE

/-- **Uniform Single-Coordinate Count on `M^r`**:
for `1 ≤ M` and `i₀ < r`, `∑_{t < M^r} g(dg M i₀ t, x) ≐ M^{r ∸ 1} · ∑_{a < M} g(a, x)`. -/
theorem uniform_single_coord_count (g : PTm 2) (r M i₀ x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M)
    (hi₀ : Γ ⊢[PRAAx] lt i₀ r) :
    Γ ⊢[PRAAx] ap2 (sumF (uniformSingleCoordBody g)) (pw M r) (pairT i₀ (pairT M x)) ≐
      pw M (pred r) * ap2 (sumF g) M x := by
  have hW_off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      neg (var 0 ≐ Syn.shift i₀) ⟶
      (ap2 (sumF (coordOutcomeBody one)) (Syn.shift M) (pairT (var 0) (Syn.shift x)) ≐ Syn.shift M)) := by
    refine .allI (.impI (.impI ?_))
    let Δj : List (Fm PTm (n + 1)) :=
      neg (var 0 ≐ Syn.shift i₀) :: lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
    change Δj ⊢[PRAAx] _
    refine (Probability.Variance.sum_const_of (coordOutcomeBody one) (Syn.shift M) one _ (.allI (.impI ?_))).eqTrans
      (by ipra_ring)
    let Δa : List (Fm PTm (n + 1 + 1)) := lt (var 0) (Syn.shift (Syn.shift M)) :: Δj.map Fm.shift
    change Δa ⊢[PRAAx] _
    simp only [shift_pairT]
    have hs1 : Syn.shift (one : PTm (n + 1)) = one := by simp [Syn.shift, one]
    rw [hs1]
    have e1 := coordOutcomeBody_at (Γ := Δa) (one : PTm 3) (var 0) (Syn.shift (var 0)) (Syn.shift (Syn.shift x))
    have h1 : inst3 (one : PTm 3) (Syn.shift (var 0)) (var 0) (Syn.shift (Syn.shift x)) = one := by
      simp [inst3, one]
    rw [h1] at e1
    exact e1
  have hmarg := nonid_single_coord_marginal (one : PTm 3) g r M M i₀ x hM1 hi₀ hW_off
  have hL : Γ ⊢[PRAAx]
      ap2 (sumF (uniformSingleCoordBody g)) (pw M r) (pairT i₀ (pairT M x)) ≐
      ap2 (sumF (nonidSingleCoordWeightedBody one g)) (pw M r) (pairT (pairT i₀ r) (pairT M x)) := by
    refine sum_congr_bounded _ _ _ _ (pw M r) (.allI (.impI ?_))
    let t := (var 0 : PTm (n + 1))
    let Δt : List (Fm PTm (n + 1)) := lt t (Syn.shift (pw M r)) :: Γ.map Fm.shift
    change Δt ⊢[PRAAx] _
    simp only [shift_pairT]
    have e1 := uniformSingleCoordBody_at (Γ := Δt) g t (Syn.shift i₀) (Syn.shift M) (Syn.shift x)
    have e2 := nonidSingleCoordWeightedBody_at (Γ := Δt) one g t (Syn.shift i₀) (Syn.shift r) (Syn.shift M) (Syn.shift x)
    have eW1 : Δt ⊢[PRAAx] nonidWeight one (Syn.shift r) t (Syn.shift M) (Syn.shift x) ≐ one := by
      unfold nonidWeight
      refine (prod_const_of (nonidDigitBody one) (Syn.shift r) one _ (.allI (.impI ?_))).eqTrans
        (pw_base_one (Syn.shift r))
      let Δj : List (Fm PTm (n + 1 + 1)) := lt (var 0) (Syn.shift (Syn.shift r)) :: Δt.map Fm.shift
      change Δj ⊢[PRAAx] _
      simp only [shift_pairT]
      have hs1 : Syn.shift (one : PTm (n + 1)) = one := by simp [Syn.shift, one]
      rw [hs1]
      have ed := nonidDigitBody_at (Γ := Δj) one (var 0) (Syn.shift t) (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift x))
      have h1 : inst3 (one : PTm 3) (var 0) (dg (Syn.shift (Syn.shift M)) (var 0) (Syn.shift t)) (Syn.shift (Syn.shift x)) = one := by
        simp [inst3, one]
      rw [h1] at ed
      exact ed
    ipra_lc natEq e1 - natEq e2 -
      natEq eW1 * 𝔞 (inst2 g (dg (Syn.shift M) (Syn.shift i₀) t) (Syn.shift x))
  have hR : Γ ⊢[PRAAx]
      ap2 (sumF (mulBody (coordOutcomeBody one) (liftCoordObs2 g))) M (pairT i₀ x) ≐
      ap2 (sumF g) M x := by
    refine sum_congr_bounded _ _ _ _ M (.allI (.impI ?_))
    let a := (var 0 : PTm (n + 1))
    let Δa : List (Fm PTm (n + 1)) := lt a (Syn.shift M) :: Γ.map Fm.shift
    change Δa ⊢[PRAAx] _
    simp only [shift_pairT, inst2_mulBody]
    have ew := coordOutcomeBody_at (Γ := Δa) (one : PTm 3) a (Syn.shift i₀) (Syn.shift x)
    have h1 : inst3 (one : PTm 3) (Syn.shift i₀) a (Syn.shift x) = one := by simp [inst3, one]
    rw [h1] at ew
    have eg := liftCoordObs2_at (Γ := Δa) g a (Syn.shift i₀) (Syn.shift x)
    ipra_lc natEq ew * 𝔞 (inst2 (liftCoordObs2 g) a (pairT (Syn.shift i₀) (Syn.shift x))) + natEq eg
  ipra_lc natEq hL + natEq hmarg + 𝔞 (pw M (pred r)) * natEq hR

end SingleCoordMarginal

/-! ## Section 2: Exact Integer Interval Count & Perturbed Mesh Geometry -/

section IntervalCountAndMeshGeometry

/-- Unit interval membership body `inBandInd lo hi u` over `0 = u`, `1 = ⟨lo, hi⟩`. -/
def inBandUnitBody : PTm 2 :=
  inBandInd (fstT (var 1)) (sndT (var 1)) (var 0)

theorem inBandUnitBody_at (u lo hi : PTm n) :
    Γ ⊢[PRAAx] inst2 inBandUnitBody u (pairT lo hi) ≐ inBandInd lo hi u := by
  have hrw : inst2 inBandUnitBody u (pairT lo hi) =
      inBandInd (fstT (pairT lo hi)) (sndT (pairT lo hi)) u := by
    simp [inBandUnitBody, inBandInd, leInd, sg, inst2]
  rw [hrw]
  exact congrMul
    (congrMonus (.eqRefl one) (Common.congrSg (congrMonus (fst_pair lo hi) (.eqRefl u))))
    (congrMonus (.eqRefl one) (Common.congrSg (congrMonus (.eqRefl u) (snd_pair lo hi))))

/-- **Exact Integer Interval Count**:
for `lo ≤ hi` and all `D`, `∑_{u < D} inBandInd lo hi u ≐ (D ∸ lo) ∸ (D ∸ succ hi)`. -/
theorem sum_inBandInd_exact (lo hi D : PTm n) (hlh : Γ ⊢[PRAAx] le lo hi) :
    Γ ⊢[PRAAx] ap2 (sumF inBandUnitBody) D (pairT lo hi) ≐
      monus (monus D lo) (monus D (succ hi)) := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF inBandUnitBody) (var 0) (pairT (Syn.shift lo) (Syn.shift hi)) ≐
      monus (monus (var 0) (Syn.shift lo)) (monus (var 0) (succ (Syn.shift hi)))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst D) := by
    refine qfIndUpTo D trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_monus,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have es := sum_zero (Γ := Γ) inBandUnitBody (pairT lo hi)
      have em1 : Γ ⊢[PRAAx] monus zero lo ≐ zero := zero_le lo
      have em2 : Γ ⊢[PRAAx] monus zero (succ hi) ≐ zero := zero_le (succ hi)
      have em : Γ ⊢[PRAAx] monus (monus zero lo) (monus zero (succ hi)) ≐ zero :=
        (congrMonus em1 em2).eqTrans (monus_zero zero)
      exact es.eqTrans em.eqSymm
    · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_monus,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k := (var 0 : PTm (n + 1))
      let lo' := Syn.shift lo
      let hi' := Syn.shift hi
      let Δ : List (Fm PTm (n + 1)) := lt k (Syn.shift D) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hlh' : Δ ⊢[PRAAx] le lo' hi' := by
        have hs := hlh.shift; simp only [Fm.shift, subst_le] at hs; exact (hs.wk.wk : Δ ⊢[PRAAx] _)
      have es := sum_succ' (Γ := Δ) inBandUnitBody k (pairT lo' hi')
      have eat := inBandUnitBody_at (Γ := Δ) k lo' hi'
      ipra_cases (lt_or_le k lo') as [hk_lt, hk_ge] with [ih, hlh', es, eat]
      · let Δ1 : List (Fm PTm (n + 1)) := lt k lo' :: Δ
        change Δ1 ⊢[PRAAx] _
        have eind : Δ1 ⊢[PRAAx] inBandInd lo' hi' k ≐ zero :=
          (congrMul (leInd_of_gt hk_lt) (.eqRefl _)).eqTrans (zero_mul _)
        have em_k_lo : Δ1 ⊢[PRAAx] monus k lo' ≐ zero := le_of_lt hk_lt
        have em_sk_lo : Δ1 ⊢[PRAAx] monus (succ k) lo' ≐ zero := hk_lt
        have hsk_shi : Δ1 ⊢[PRAAx] le (succ k) (succ hi') := by
          ipra_le sl hk_lt + sl hlh' + 1
        have em_k_shi : Δ1 ⊢[PRAAx] monus k (succ hi') ≐ zero := le_of_lt hsk_shi
        have em_sk_shi : Δ1 ⊢[PRAAx] monus (succ k) (succ hi') ≐ zero := hsk_shi
        have ecap0 : Δ1 ⊢[PRAAx] monus (monus k lo') (monus k (succ hi')) ≐ zero :=
          (congrMonus em_k_lo em_k_shi).eqTrans (monus_zero zero)
        have ecap1 : Δ1 ⊢[PRAAx] monus (monus (succ k) lo') (monus (succ k) (succ hi')) ≐ zero :=
          (congrMonus em_sk_lo em_sk_shi).eqTrans (monus_zero zero)
        ipra_lc natEq es + natEq ih + natEq ecap0 + natEq eat + natEq eind - natEq ecap1
      · let Δ2 : List (Fm PTm (n + 1)) := le lo' k :: Δ
        change Δ2 ⊢[PRAAx] _
        have ek_lo : Δ2 ⊢[PRAAx] succ k ≐ succ (monus k lo') + lo' := by
          have e0 := eq_add_of_le hk_ge
          ipra_lc natEq e0
        have em_sk_lo : Δ2 ⊢[PRAAx] monus (succ k) lo' ≐ succ (monus k lo') :=
          (congrMonus ek_lo (.eqRefl _)).eqTrans (add_monus _ lo')
        ipra_cases (lt_or_le hi' k) as [hk_gt, hk_le] with
          [ih, es, eat, hk_ge, em_sk_lo]
        · let Δ3 : List (Fm PTm (n + 1)) := lt hi' k :: Δ2
          change Δ3 ⊢[PRAAx] _
          have eind : Δ3 ⊢[PRAAx] inBandInd lo' hi' k ≐ zero :=
            (congrMul (.eqRefl _) (leInd_of_gt hk_gt)).eqTrans (mul_zero _)
          have ek_shi : Δ3 ⊢[PRAAx] succ k ≐ succ (monus k (succ hi')) + succ hi' := by
            have e0 := eq_add_of_le hk_gt
            ipra_lc natEq e0
          have em_sk_shi : Δ3 ⊢[PRAAx] monus (succ k) (succ hi') ≐ succ (monus k (succ hi')) :=
            (congrMonus ek_shi (.eqRefl _)).eqTrans (add_monus _ (succ hi'))
          have ecap_eq : Δ3 ⊢[PRAAx]
              monus (monus (succ k) lo') (monus (succ k) (succ hi')) ≐
              monus (monus k lo') (monus k (succ hi')) :=
            (congrMonus em_sk_lo em_sk_shi).eqTrans (succ_monus_succ _ _)
          ipra_lc natEq es + natEq ih + natEq eat + natEq eind - natEq ecap_eq
        · let Δ4 : List (Fm PTm (n + 1)) := le k hi' :: Δ2
          change Δ4 ⊢[PRAAx] _
          have eind : Δ4 ⊢[PRAAx] inBandInd lo' hi' k ≐ one :=
            (congrMul (leInd_of_le hk_ge) (leInd_of_le hk_le)).eqTrans (one_mul one)
          have hsk_shi : Δ4 ⊢[PRAAx] le (succ k) (succ hi') := by ipra_le sl hk_le
          have em_k_shi : Δ4 ⊢[PRAAx] monus k (succ hi') ≐ zero := le_of_lt hsk_shi
          have em_sk_shi : Δ4 ⊢[PRAAx] monus (succ k) (succ hi') ≐ zero := hsk_shi
          have ecap0 : Δ4 ⊢[PRAAx] monus (monus k lo') (monus k (succ hi')) ≐ monus k lo' :=
            (congrMonus (.eqRefl _) em_k_shi).eqTrans (monus_zero _)
          have ecap1 : Δ4 ⊢[PRAAx]
              monus (monus (succ k) lo') (monus (succ k) (succ hi')) ≐ succ (monus k lo') :=
            (congrMonus em_sk_lo em_sk_shi).eqTrans (monus_zero _)
          ipra_lc natEq es + natEq ih + natEq ecap0 + natEq eat + natEq eind - natEq ecap1
  simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main

/-- For `lo ≤ hi`, `∑_{u < D} inBandInd lo hi u ≤ succ hi ∸ lo`. -/
theorem sum_inBandInd_le_width (lo hi D : PTm n) (hlh : Γ ⊢[PRAAx] le lo hi) :
    Γ ⊢[PRAAx] le (ap2 (sumF inBandUnitBody) D (pairT lo hi)) (monus (succ hi) lo) := by
  have hex := sum_inBandInd_exact lo hi D hlh
  have h1 := Common.le_add_monus (Γ := Γ) D (succ hi)
  have h2 := Common.le_add_monus (Γ := Γ) (succ hi) lo
  have h3 : Γ ⊢[PRAAx] le D (lo + monus (succ hi) lo + monus D (succ hi)) := by
    ipra_le sl h1 + sl h2
  have h4 : Γ ⊢[PRAAx] le (monus D lo) (monus (succ hi) lo + monus D (succ hi)) := by
    refine .orE (le_total D lo) ?_ ?_
    · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
    · have hle : (le lo D :: Γ) ⊢[PRAAx] le lo D := Prf.hyp0
      have he := eq_add_of_le hle
      ipra_le sl h3.wk with natEq he
  have h5 : Γ ⊢[PRAAx] le (monus (monus D lo) (monus D (succ hi))) (monus (succ hi) lo) := by
    refine .orE (le_total (monus D lo) (monus D (succ hi))) ?_ ?_
    · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
    · have hle : (le (monus D (succ hi)) (monus D lo) :: Γ) ⊢[PRAAx] le (monus D (succ hi)) (monus D lo) := Prf.hyp0
      have he := eq_add_of_le hle
      ipra_le sl h4.wk with natEq he
  exact le_congr hex.eqSymm (.eqRefl _) h5

/-- Unit cut-proximity indicator body `leInd (ad (C + u) V) r` over `0 = u`, `1 = ⟨C, ⟨V, r⟩⟩`. -/
def cutProxUnitBody : PTm 2 :=
  let C := fstT (var 1)
  let vr := sndT (var 1)
  let V := fstT vr
  let r := sndT vr
  leInd (ad (C + var 0) V) r

theorem cutProxUnitBody_at (u C V r : PTm n) :
    Γ ⊢[PRAAx] inst2 cutProxUnitBody u (pairT C (pairT V r)) ≐ leInd (ad (C + u) V) r := by
  let par := pairT C (pairT V r)
  have hrw : inst2 cutProxUnitBody u par =
      leInd (ad (fstT par + u) (fstT (sndT par))) (sndT (sndT par)) := by
    simp [cutProxUnitBody, leInd, sg, ad, inst2]
  rw [hrw]
  have eC : Γ ⊢[PRAAx] fstT par ≐ C := fst_pair _ _
  have eV : Γ ⊢[PRAAx] fstT (sndT par) ≐ V := (snd_pair _ _).fstE
  have er : Γ ⊢[PRAAx] sndT (sndT par) ≐ r := (snd_pair _ _).sndE
  exact congrMonus (.eqRefl one) (Common.congrSg (congrMonus
    (congrAdd (congrMonus (congrAdd eC (.eqRefl u)) eV) (congrMonus eV (congrAdd eC (.eqRefl u))))
    er))

/-- **Unconditional Integer Interval Proximity Count Bound**:
for all `C, V, r, D`, `∑_{u < D} [|C + u - V| ≤ r] ≤ 2 r + 1`. -/
theorem interval_ad_count_bound (C V r D : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF cutProxUnitBody) D (pairT C (pairT V r))) (two * r + one) := by
  ipra_cases (lt_or_le (V + r) C) as [hfar, hnear]
  · let Δ0 : List (Fm PTm n) := lt (V + r) C :: Γ
    change Δ0 ⊢[PRAAx] _
    have hzero : Δ0 ⊢[PRAAx] ap2 (sumF cutProxUnitBody) D (pairT C (pairT V r)) ≐ zero := by
      refine sum_zero_of_bounded cutProxUnitBody (pairT C (pairT V r)) D (.allI (.impI ?_))
      let u := (var 0 : PTm (n + 1))
      let Δu : List (Fm PTm (n + 1)) := lt u (Syn.shift D) :: Δ0.map Fm.shift
      change Δu ⊢[PRAAx] _
      have hfar' : Δu ⊢[PRAAx] lt (Syn.shift V + Syn.shift r) (Syn.shift C) := by
        have hs := hfar.shift; simp only [Fm.shift, subst_lt, PTm.subst_add] at hs
        exact (hs.wk : Δu ⊢[PRAAx] _)
      have hV_le : Δu ⊢[PRAAx] le (Syn.shift V) (Syn.shift C + u) := by
        ipra_le sl hfar' + 𝔞 (Syn.shift r) + 𝔞 u + 1
      have heV := eq_add_of_le hV_le
      have had_gt : Δu ⊢[PRAAx] lt (Syn.shift r) (ad (Syn.shift C + u) (Syn.shift V)) := by
        unfold ad
        ipra_le sl hfar' + 𝔞 u + 𝔞 (monus (Syn.shift V) (Syn.shift C + u)) with -natEq heV
      simp only [shift_pairT]
      exact (cutProxUnitBody_at u (Syn.shift C) (Syn.shift V) (Syn.shift r)).eqTrans
        (leInd_of_gt had_gt)
    exact le_congr hzero.eqSymm (.eqRefl _) (zero_le _)
  · let Δ : List (Fm PTm n) := le C (V + r) :: Γ
    change Δ ⊢[PRAAx] _
    let lo := monus V (C + r)
    let hi := monus (V + r) C
    have he_hi : Δ ⊢[PRAAx] V + r ≐ C + hi := eq_add_of_le hnear
    have hwidth : Δ ⊢[PRAAx] le lo hi ⋏ le (monus (succ hi) lo) (two * r + one) := by
      ipra_cases (le_total V (C + r)) as [hVle, hVge] with [he_hi]
      · let Δa : List (Fm PTm n) := le V (C + r) :: Δ
        change Δa ⊢[PRAAx] _
        have hlo0 : Δa ⊢[PRAAx] lo ≐ zero := hVle
        have hhi_bd : Δa ⊢[PRAAx] le hi (two * r) := by
          ipra_le sl hVle with natEq he_hi
        have em0 : Δa ⊢[PRAAx] monus (succ hi) lo ≐ succ hi :=
          (congrMonus (.eqRefl _) hlo0).eqTrans (monus_zero _)
        refine .andI (le_congr hlo0.eqSymm (.eqRefl _) (zero_le hi)) ?_
        ipra_le sl hhi_bd with -natEq em0
      · let Δb : List (Fm PTm n) := le (C + r) V :: Δ
        change Δb ⊢[PRAAx] _
        have he_lo : Δb ⊢[PRAAx] V ≐ (C + r) + lo := eq_add_of_le hVge
        have e_hi_lo : Δb ⊢[PRAAx] succ hi ≐ (two * r + one) + lo := by
          have h1 : Δb ⊢[PRAAx] C + succ hi ≐ C + ((two * r + one) + lo) := by
            ipra_lc -natEq he_hi + natEq he_lo
          exact add_left_cancel h1
        have hlh : Δb ⊢[PRAAx] le lo hi := by
          ipra_le 2 * 𝔞 r with natEq e_hi_lo
        have em_eq : Δb ⊢[PRAAx] monus (succ hi) lo ≐ two * r + one :=
          (congrMonus e_hi_lo (.eqRefl lo)).eqTrans (add_monus (two * r + one) lo)
        exact .andI hlh (le_congr em_eq.eqSymm (.eqRefl _) (le_refl _))
    have hpt_sum : Δ ⊢[PRAAx]
        le (ap2 (sumF cutProxUnitBody) D (pairT C (pairT V r)))
           (ap2 (sumF inBandUnitBody) D (pairT lo hi)) := by
      refine sum_le_params cutProxUnitBody inBandUnitBody
        (pairT C (pairT V r)) (pairT lo hi) D (.allI (.impI ?_))
      let u := (var 0 : PTm (n + 1))
      let Δu : List (Fm PTm (n + 1)) := lt u (Syn.shift D) :: Δ.map Fm.shift
      change Δu ⊢[PRAAx] _
      simp only [shift_pairT]
      have eL := cutProxUnitBody_at (Γ := Δu) u (Syn.shift C) (Syn.shift V) (Syn.shift r)
      have eR := inBandUnitBody_at (Γ := Δu) u (Syn.shift lo) (Syn.shift hi)
      have he_hi' : Δu ⊢[PRAAx] Syn.shift V + Syn.shift r ≐ Syn.shift C + Syn.shift hi := by
        have hs := he_hi.shift; simp only [Fm.shift, Fm.subst_eq, PTm.subst_add] at hs
        exact (hs.wk : Δu ⊢[PRAAx] _)
      ipra_cases (lt_or_le (Syn.shift r) (ad (Syn.shift C + u) (Syn.shift V))) as [hmiss, hhit]
        with [eL, eR, he_hi']
      · have e0 : (lt (Syn.shift r) (ad (Syn.shift C + u) (Syn.shift V)) :: Δu) ⊢[PRAAx]
            inst2 cutProxUnitBody u (pairT (Syn.shift C) (pairT (Syn.shift V) (Syn.shift r))) ≐ zero :=
          eL.eqTrans (leInd_of_gt hmiss)
        exact le_congr e0.eqSymm (.eqRefl _) (zero_le _)
      · let Δh : List (Fm PTm (n + 1)) := le (ad (Syn.shift C + u) (Syn.shift V)) (Syn.shift r) :: Δu
        change Δh ⊢[PRAAx] _
        have hlo_s : Syn.shift lo = monus (Syn.shift V) (Syn.shift C + Syn.shift r) := by
          simp [lo, Syn.shift]
        have hhit_u : Δh ⊢[PRAAx]
            le (monus (Syn.shift C + u) (Syn.shift V) + monus (Syn.shift V) (Syn.shift C + u)) (Syn.shift r) := hhit
        have hu_hi : Δh ⊢[PRAAx] le u (Syn.shift hi) := by
          have hm1 := Common.le_add_monus (Γ := Δh) (Syn.shift C + u) (Syn.shift V)
          ipra_le sl hm1 + sl hhit_u + 𝔞 (monus (Syn.shift V) (Syn.shift C + u)) with -natEq he_hi'
        have hlo_u : Δh ⊢[PRAAx] le (Syn.shift lo) u := by
          rw [hlo_s]
          have hm2 := Common.le_add_monus (Γ := Δh) (Syn.shift V) (Syn.shift C + u)
          have hV_bd : Δh ⊢[PRAAx] le (Syn.shift V) ((Syn.shift C + Syn.shift r) + u) := by
            ipra_le sl hm2 + sl hhit_u + 𝔞 (monus (Syn.shift C + u) (Syn.shift V))
          refine .orE (le_total (Syn.shift V) (Syn.shift C + Syn.shift r)) ?_ ?_
          · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
          · have hle : (le (Syn.shift C + Syn.shift r) (Syn.shift V) :: Δh) ⊢[PRAAx]
                le (Syn.shift C + Syn.shift r) (Syn.shift V) := Prf.hyp0
            have he := eq_add_of_le hle
            ipra_le sl hV_bd.wk with natEq he
        have eL1 : Δh ⊢[PRAAx]
            inst2 cutProxUnitBody u (pairT (Syn.shift C) (pairT (Syn.shift V) (Syn.shift r))) ≐ one :=
          eL.eqTrans (leInd_of_le hhit)
        have eR1 : Δh ⊢[PRAAx]
            inst2 inBandUnitBody u (pairT (Syn.shift lo) (Syn.shift hi)) ≐ one :=
          eR.eqTrans ((congrMul (leInd_of_le hlo_u) (leInd_of_le hu_hi)).eqTrans (one_mul one))
        exact le_congr eL1.eqSymm eR1.eqSymm (le_refl one)
    exact le_trans hpt_sum (le_trans (sum_inBandInd_le_width lo hi D hwidth.andE₁) hwidth.andE₂)

/-- Perturbed lattice cut position `cutPos O lam δ m u = (O + m · lam + u) ∸ δ`. -/
def cutPos (O lam δ m u : PTm n) : PTm n :=
  monus (O + m * lam + u) δ

theorem cutPos_add_delta {O lam δ m u : PTm n} (hO : Γ ⊢[PRAAx] le δ O) :
    Γ ⊢[PRAAx] cutPos O lam δ m u + δ ≐ O + m * lam + u := by
  have hle : Γ ⊢[PRAAx] le δ (O + m * lam + u) := by
    ipra_le sl hO + 𝔞 m * 𝔞 lam + 𝔞 u
  have he := eq_add_of_le hle
  unfold cutPos
  ipra_lc -natEq he

/-- **Perturbed Cell Width Enclosure**:
when `δ ≤ O`, `u₀ ≤ 2 δ`, `u₁ ≤ 2 δ`, and `2 δ ≤ lam`,
`c_m + (lam ∸ 2 δ) ≤ c_{m+1}` and `c_{m+1} ≤ c_m + lam + 2 δ`. -/
theorem perturbed_cell_width_bounds (O lam δ m u₀ u₁ : PTm n)
    (hO : Γ ⊢[PRAAx] le δ O)
    (hu₀ : Γ ⊢[PRAAx] le u₀ (two * δ))
    (hu₁ : Γ ⊢[PRAAx] le u₁ (two * δ))
    (hsep : Γ ⊢[PRAAx] le (two * δ) lam) :
    let c₀ := cutPos O lam δ m u₀
    let c₁ := cutPos O lam δ (succ m) u₁
    Γ ⊢[PRAAx] le (c₀ + monus lam (two * δ)) c₁ ⋏ le c₁ (c₀ + lam + two * δ) := by
  intro c₀ c₁
  have e₀ : Γ ⊢[PRAAx] c₀ + δ ≐ O + m * lam + u₀ := cutPos_add_delta hO
  have e₁ : Γ ⊢[PRAAx] c₁ + δ ≐ O + succ m * lam + u₁ := cutPos_add_delta hO
  have em : Γ ⊢[PRAAx] lam ≐ two * δ + monus lam (two * δ) := eq_add_of_le hsep
  refine .andI ?_ ?_
  · ipra_le sl hu₀ + 𝔞 u₁ with natEq e₁ - natEq e₀ + natEq em
  · ipra_le sl hu₁ + 𝔞 u₀ with natEq e₀ - natEq e₁

/-- **Nonempty Doubly-Trimmed Cell Interior & `2 τ` Singly-Trimmed Gap Creation**:
when `δ ≤ O`, `u₀ ≤ 2 δ`, `u₁ ≤ 2 δ`, and `2 δ + 4 τ < lam`:
1. `c_m + 2 τ < c_{m+1} ∸ 2 τ` (nonempty doubly-trimmed cell interior), and
2. `(c_{m+1} ∸ τ) + 2 τ ≐ c_{m+1} + τ` (adjacent singly-trimmed cells are separated by `2 τ`). -/
theorem trimmed_cell_nonempty_and_gap (O lam δ τ m u₀ u₁ : PTm n)
    (hO : Γ ⊢[PRAAx] le δ O)
    (hu₀ : Γ ⊢[PRAAx] le u₀ (two * δ))
    (_hu₁ : Γ ⊢[PRAAx] le u₁ (two * δ))
    (hmesh : Γ ⊢[PRAAx] lt (two * δ + two * (two * τ)) lam) :
    let c₀ := cutPos O lam δ m u₀
    let c₁ := cutPos O lam δ (succ m) u₁
    Γ ⊢[PRAAx] lt (c₀ + two * τ) (monus c₁ (two * τ)) ⋏
      (monus c₁ τ + two * τ ≐ c₁ + τ) := by
  intro c₀ c₁
  have e₀ : Γ ⊢[PRAAx] c₀ + δ ≐ O + m * lam + u₀ := cutPos_add_delta hO
  have e₁ : Γ ⊢[PRAAx] c₁ + δ ≐ O + succ m * lam + u₁ := cutPos_add_delta hO
  have h2τ_c₁ : Γ ⊢[PRAAx] le (two * τ) c₁ := by
    ipra_le sl hO + sl hmesh + 𝔞 m * 𝔞 lam + 𝔞 u₁ + 2 * 𝔞 δ + 2 * 𝔞 τ + 1 with natEq e₁
  have hτ_c₁ : Γ ⊢[PRAAx] le τ c₁ := by
    ipra_le sl h2τ_c₁ + 𝔞 τ
  have ec₁_2τ := eq_add_of_le h2τ_c₁
  have ec₁_τ := eq_add_of_le hτ_c₁
  refine .andI ?_ ?_
  · ipra_le sl hmesh + sl hu₀ + 𝔞 u₁ with natEq e₁ - natEq e₀ - natEq ec₁_2τ
  · ipra_lc -natEq ec₁_τ

/-- **Cell Midpoint Enclosure & Distance Bound**:
for `a ≤ v ≤ b` and `mid = quo (a + b) 2`, `a ≤ mid`, `mid ≤ b`, and `ad v mid ≤ b ∸ a`. -/
theorem cell_midpoint_bounds_and_distance (a b v : PTm n)
    (hav : Γ ⊢[PRAAx] le a v) (hvb : Γ ⊢[PRAAx] le v b) :
    let mid := quo (a + b) two
    Γ ⊢[PRAAx] le a mid ⋏ le mid b ⋏ le (ad v mid) (monus b a) := by
  intro mid
  have h2pos : Γ ⊢[PRAAx] two ≐ succ one := .eqRefl two
  have hab : Γ ⊢[PRAAx] le a b := le_trans hav hvb
  have h2a : Γ ⊢[PRAAx] le (two * a) (a + b) := by ipra_le sl hab
  have ha_mid : Γ ⊢[PRAAx] le a mid := Division.le_quo_of_mul_le h2pos h2a
  have hlt_2sb : Γ ⊢[PRAAx] lt (a + b) (two * succ b) := by ipra_le sl hab + 1
  have hmid_b : Γ ⊢[PRAAx] le mid b :=
    Order.le_of_lt_succ (Division.quo_lt_of_lt_mul h2pos hlt_2sb)
  have heba := eq_add_of_le hab
  have heva := eq_add_of_le hav
  have hema := eq_add_of_le ha_mid
  have hmv_le : Γ ⊢[PRAAx] le (monus v a) (monus b a) := by
    ipra_le sl hvb with -natEq heva + natEq heba
  have hmm_le : Γ ⊢[PRAAx] le (monus mid a) (monus b a) := by
    ipra_le sl hmid_b with -natEq hema + natEq heba
  have had_eq : Γ ⊢[PRAAx] ad v mid ≐ ad (monus v a) (monus mid a) := by
    have e1 : Γ ⊢[PRAAx] v ≐ monus v a + a := by ipra_lc natEq heva
    have e2 : Γ ⊢[PRAAx] mid ≐ monus mid a + a := by ipra_lc natEq hema
    have e3 : Γ ⊢[PRAAx] ad v mid ≐ ad (monus v a + a) (monus mid a + a) :=
      congrAdd (congrMonus e1 e2) (congrMonus e2 e1)
    exact e3.eqTrans (ad_add_right (monus v a) (monus mid a) a)
  exact .andI ha_mid (.andI hmid_b
    (le_congr had_eq.eqSymm (.eqRefl _) (ad_le_of_bounds hmv_le hmm_le)))

/-- **Perturbed Cell Midpoint Distance Bound**:
for `v` in `[c_m, c_{m+1}]`, `ad v (quo (c_m + c_{m+1}) 2) ≤ lam + 2 δ`. -/
theorem perturbed_cell_midpoint_distance (O lam δ m u₀ u₁ v : PTm n)
    (hO : Γ ⊢[PRAAx] le δ O)
    (hu₀ : Γ ⊢[PRAAx] le u₀ (two * δ))
    (hu₁ : Γ ⊢[PRAAx] le u₁ (two * δ))
    (hsep : Γ ⊢[PRAAx] le (two * δ) lam)
    (hlo : Γ ⊢[PRAAx] le (cutPos O lam δ m u₀) v)
    (hhi : Γ ⊢[PRAAx] le v (cutPos O lam δ (succ m) u₁)) :
    let c₀ := cutPos O lam δ m u₀
    let c₁ := cutPos O lam δ (succ m) u₁
    Γ ⊢[PRAAx] le (ad v (quo (c₀ + c₁) two)) (lam + two * δ) := by
  intro c₀ c₁
  have hmid := cell_midpoint_bounds_and_distance c₀ c₁ v hlo hhi
  have hw := perturbed_cell_width_bounds O lam δ m u₀ u₁ hO hu₀ hu₁ hsep
  have hc₀₁ : Γ ⊢[PRAAx] le c₀ c₁ := le_trans hlo hhi
  have he := eq_add_of_le hc₀₁
  have hdiff : Γ ⊢[PRAAx] le (monus c₁ c₀) (lam + two * δ) := by
    ipra_le sl hw.andE₂ with natEq he
  exact le_trans hmid.andE₂.andE₂ hdiff

end IntervalCountAndMeshGeometry

/-! ## Section 3: Periodic Circle Mesh & Dimension-Free Cut-Proximity Probability -/

section PeriodicCutProximity

/-- **Uniqueness of Nearby Nominal Lattice Cut**:
when `2 R < lam`, at most one lattice point `O + m · lam` can lie within `R` of `v`. -/
theorem nominal_lattice_unique_within_radius (O lam R v m₁ m₂ : PTm n)
    (hsep : Γ ⊢[PRAAx] lt (two * R) lam)
    (h₁ : Γ ⊢[PRAAx] le (ad (O + m₁ * lam) v) R)
    (h₂ : Γ ⊢[PRAAx] le (ad (O + m₂ * lam) v) R) :
    Γ ⊢[PRAAx] m₁ ≐ m₂ := by
  have htri : Γ ⊢[PRAAx] le (ad (O + m₁ * lam) (O + m₂ * lam)) (two * R) := by
    have ht := ad_triangle (Γ := Γ) (O + m₁ * lam) v (O + m₂ * lam)
    have hs := ad_symm (Γ := Γ) v (O + m₂ * lam)
    ipra_le sl ht + sl h₁ + sl h₂ with natEq hs
  ipra_cases (lt_or_le m₁ m₂) as [hlt12, hge12] with [hsep, htri]
  · have he := eq_add_of_le hlt12
    have hm0 : (lt m₁ m₂ :: Γ) ⊢[PRAAx] monus (O + m₁ * lam) (O + m₂ * lam) ≐ zero :=
      Common.add_le_add (le_refl O) (mul_le_mul_right lam (le_of_lt hlt12))
    have he2 : (lt m₁ m₂ :: Γ) ⊢[PRAAx]
        O + m₂ * lam ≐ (lam + monus m₂ (succ m₁) * lam) + (O + m₁ * lam) := by
      ipra_lc natEq he * 𝔞 lam
    have hm2 : (lt m₁ m₂ :: Γ) ⊢[PRAAx]
        monus (O + m₂ * lam) (O + m₁ * lam) ≐ lam + monus m₂ (succ m₁) * lam :=
      (congrMonus he2 (.eqRefl _)).eqTrans (add_monus _ (O + m₁ * lam))
    unfold ad at htri
    refine .botE _ (not_succ_le_self zero _ ?_)
    ipra_le sl htri + sl hsep + 𝔞 (monus m₂ (succ m₁)) * 𝔞 lam with
      -natEq hm0 - natEq hm2
  · ipra_cases (lt_or_le m₂ m₁) as [hlt21, hge21] with [hsep, htri, hge12]
    · have he := eq_add_of_le hlt21
      have hm0 : (lt m₂ m₁ :: le m₂ m₁ :: Γ) ⊢[PRAAx] monus (O + m₂ * lam) (O + m₁ * lam) ≐ zero :=
        Common.add_le_add (le_refl O) (mul_le_mul_right lam (le_of_lt hlt21))
      have he1 : (lt m₂ m₁ :: le m₂ m₁ :: Γ) ⊢[PRAAx]
          O + m₁ * lam ≐ (lam + monus m₁ (succ m₂) * lam) + (O + m₂ * lam) := by
        ipra_lc natEq he * 𝔞 lam
      have hm1 : (lt m₂ m₁ :: le m₂ m₁ :: Γ) ⊢[PRAAx]
          monus (O + m₁ * lam) (O + m₂ * lam) ≐ lam + monus m₁ (succ m₂) * lam :=
        (congrMonus he1 (.eqRefl _)).eqTrans (add_monus _ (O + m₂ * lam))
      unfold ad at htri
      refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le sl htri + sl hsep + 𝔞 (monus m₁ (succ m₂)) * 𝔞 lam with
        -natEq hm1 - natEq hm0
    · exact le_antisymm hge21 hge12

/-- If a perturbed cut `cutPos O lam δ m u` (`δ ≤ O`, `u ≤ 2 δ`) is within `r` of `v`,
then its nominal center `O + m · lam` is within `δ + r` of `v`. -/
theorem cutPos_proximity_implies_nominal {O lam δ m u v r : PTm n}
    (hO : Γ ⊢[PRAAx] le δ O)
    (hu : Γ ⊢[PRAAx] le u (two * δ))
    (hprox : Γ ⊢[PRAAx] le (ad (cutPos O lam δ m u) v) r) :
    Γ ⊢[PRAAx] le (ad (O + m * lam) v) (δ + r) := by
  have ec : Γ ⊢[PRAAx] cutPos O lam δ m u + δ ≐ O + m * lam + u := cutPos_add_delta hO
  have had_c : Γ ⊢[PRAAx] le (ad (O + m * lam) (cutPos O lam δ m u)) δ := by
    have hsh : Γ ⊢[PRAAx] ad (O + m * lam) (cutPos O lam δ m u) ≐
        ad ((O + m * lam) + δ) (cutPos O lam δ m u + δ) :=
      (ad_add_right (O + m * lam) (cutPos O lam δ m u) δ).eqSymm
    have hsh2 : Γ ⊢[PRAAx] ad ((O + m * lam) + δ) (cutPos O lam δ m u + δ) ≐
        ad (δ + (O + m * lam)) (u + (O + m * lam)) := by
      have e1 : Γ ⊢[PRAAx] (O + m * lam) + δ ≐ δ + (O + m * lam) := add_comm _ _
      have e2 : Γ ⊢[PRAAx] cutPos O lam δ m u + δ ≐ u + (O + m * lam) := by ipra_lc natEq ec
      exact congrAdd (congrMonus e1 e2) (congrMonus e2 e1)
    have hsh3 : Γ ⊢[PRAAx] ad (δ + (O + m * lam)) (u + (O + m * lam)) ≐ ad δ u :=
      ad_add_right δ u (O + m * lam)
    have had_δu : Γ ⊢[PRAAx] le (ad δ u) δ := by
      unfold ad
      refine .orE (le_total δ u) ?_ ?_
      · have hle : (le δ u :: Γ) ⊢[PRAAx] le δ u := Prf.hyp0
        have h1 : (le δ u :: Γ) ⊢[PRAAx] monus δ u ≐ zero := hle
        have h2 := eq_add_of_le hle
        ipra_le sl hu.wk with natEq h2 - natEq h1
      · have hle : (le u δ :: Γ) ⊢[PRAAx] le u δ := Prf.hyp0
        have h1 : (le u δ :: Γ) ⊢[PRAAx] monus u δ ≐ zero := hle
        have h2 := eq_add_of_le hle
        ipra_le 𝔞 u with natEq h2 - natEq h1
    exact le_congr (hsh.eqTrans (hsh2.eqTrans hsh3)).eqSymm (.eqRefl δ) had_δu
  have htri := ad_triangle (Γ := Γ) (O + m * lam) (cutPos O lam δ m u) v
  ipra_le sl htri + sl had_c + sl hprox

/-- 3-variable periodic cut-proximity event `periodicCutBad3(ω, m, par)` over
`0 = ω`, `1 = m`, `2 = ⟨⟨O, lam⟩, ⟨⟨δ, r⟩, ⟨M_mesh, v⟩⟩⟩`. -/
def periodicCutBad3 : PTm 3 :=
  let ol := fstT (var 2)
  let rest := sndT (var 2)
  let dr := fstT rest
  let mv := sndT rest
  let O := fstT ol
  let lam := sndT ol
  let δ := fstT dr
  let r := sndT dr
  let M_mesh := fstT mv
  let v := sndT mv
  let D := two * δ + one
  leInd (ad (cutPos O lam δ (var 1) (dg D (rem (var 1) M_mesh) (var 0))) v) r

theorem periodicCutBad3_at (ω m O lam δ r M_mesh v : PTm n) :
    let par := pairT (pairT O lam) (pairT (pairT δ r) (pairT M_mesh v))
    let D := two * δ + one
    Γ ⊢[PRAAx] inst3 periodicCutBad3 ω m par ≐
      leInd (ad (cutPos O lam δ m (dg D (rem m M_mesh) ω)) v) r := by
  intro par D
  have hrw : inst3 periodicCutBad3 ω m par =
      leInd (ad (cutPos (fstT (fstT par)) (sndT (fstT par)) (fstT (fstT (sndT par))) m
        (dg (two * fstT (fstT (sndT par)) + one) (rem m (fstT (sndT (sndT par)))) ω))
        (sndT (sndT (sndT par)))) (sndT (fstT (sndT par))) := by
    simp [periodicCutBad3, cutPos, leInd, sg, ad, dg, inst3, two, one]
  rw [hrw]
  have eO : Γ ⊢[PRAAx] fstT (fstT par) ≐ O := (fst_pair _ _).fstE
  have elam : Γ ⊢[PRAAx] sndT (fstT par) ≐ lam := (fst_pair _ _).sndE
  have eδ : Γ ⊢[PRAAx] fstT (fstT (sndT par)) ≐ δ := (snd_pair _ _).fstE.fstE
  have er : Γ ⊢[PRAAx] sndT (fstT (sndT par)) ≐ r := (snd_pair _ _).fstE.sndE
  have eM : Γ ⊢[PRAAx] fstT (sndT (sndT par)) ≐ M_mesh := (snd_pair _ _).sndE.fstE
  have ev : Γ ⊢[PRAAx] sndT (sndT (sndT par)) ≐ v := (snd_pair _ _).sndE.sndE
  have eD : Γ ⊢[PRAAx] two * fstT (fstT (sndT par)) + one ≐ D :=
    congrAdd (congrMul (.eqRefl two) eδ) (.eqRefl one)
  have edg : Γ ⊢[PRAAx]
      dg (two * fstT (fstT (sndT par)) + one) (rem m (fstT (sndT (sndT par)))) ω ≐
      dg D (rem m M_mesh) ω :=
    congrAp2 remF (congrAp2 quoF (.eqRefl ω) (congrAp2 powF (congrAp2 remF (.eqRefl m) eM) eD)) eD
  have ecut : Γ ⊢[PRAAx]
      cutPos (fstT (fstT par)) (sndT (fstT par)) (fstT (fstT (sndT par))) m
        (dg (two * fstT (fstT (sndT par)) + one) (rem m (fstT (sndT (sndT par)))) ω) ≐
      cutPos O lam δ m (dg D (rem m M_mesh) ω) :=
    congrMonus (congrAdd (congrAdd eO (congrMul (.eqRefl m) elam)) edg) eδ
  exact congrMonus (.eqRefl one) (Common.congrSg (congrMonus
    (congrAdd (congrMonus ecut ev) (congrMonus ev ecut)) er))

/-- Constant unit probability weight `P_unit(ω, x) = 1`. -/
def constOne2 : PTm 2 := one

theorem inst2_constOne2 (ω x : PTm n) : inst2 constOne2 ω x = one := by
  simp [constOne2, inst2, one]

/-- Nominal lattice proximity indicator `leInd (ad (O + m * lam) v) R` over `0 = m`, `1 = ⟨⟨O, lam⟩, ⟨v, R⟩⟩`. -/
def nomLatticeProxBody : PTm 2 :=
  let ol := fstT (var 1)
  let vr := sndT (var 1)
  leInd (ad (fstT ol + var 0 * sndT ol) (fstT vr)) (sndT vr)

theorem nomLatticeProxBody_at (m O lam v R : PTm n) :
    Γ ⊢[PRAAx] inst2 nomLatticeProxBody m (pairT (pairT O lam) (pairT v R)) ≐
      leInd (ad (O + m * lam) v) R := by
  let par := pairT (pairT O lam) (pairT v R)
  have hrw : inst2 nomLatticeProxBody m par =
      leInd (ad (fstT (fstT par) + m * sndT (fstT par)) (fstT (sndT par))) (sndT (sndT par)) := by
    simp [nomLatticeProxBody, leInd, sg, ad, inst2]
  rw [hrw]
  have eO : Γ ⊢[PRAAx] fstT (fstT par) ≐ O := (fst_pair _ _).fstE
  have elam : Γ ⊢[PRAAx] sndT (fstT par) ≐ lam := (fst_pair _ _).sndE
  have ev : Γ ⊢[PRAAx] fstT (sndT par) ≐ v := (snd_pair _ _).fstE
  have eR : Γ ⊢[PRAAx] sndT (sndT par) ≐ R := (snd_pair _ _).sndE
  have ec : Γ ⊢[PRAAx] fstT (fstT par) + m * sndT (fstT par) ≐ O + m * lam :=
    congrAdd eO (congrMul (.eqRefl m) elam)
  exact congrMonus (.eqRefl one) (Common.congrSg (congrMonus
    (congrAdd (congrMonus ec ev) (congrMonus ev ec)) eR))

/-- **Dimension-Free Periodic Mesh Cut-Proximity Bad-Event Bound**:
for `1 ≤ M_mesh`, `δ ≤ O`, `2 δ + 2 r < lam`, and `D = 2 δ + 1`, across ALL `M_tot` periodic
lattice cuts `m < M_tot`, the number of configurations `ω < D^{M_mesh}` in which *any* cut `m`
lands within `r` of `v` (`UB constOne2 periodicCutBad3`) is at most `(2 r + 1) · D^{M_mesh ∸ 1}`,
so cleared by `D`:
`D · ∑_{ω < D^{M_mesh}} [∃ m < M_tot, ad (cut_m(ω)) v ≤ r] ≤ (2 r + 1) · D^{M_mesh}`. -/
theorem periodic_mesh_cut_proximity_bound (O lam δ r M_mesh M_tot v : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M_mesh)
    (hO : Γ ⊢[PRAAx] le δ O)
    (hsep : Γ ⊢[PRAAx] lt (two * δ + two * r) lam) :
    let D := two * δ + one
    let par := pairT (pairT O lam) (pairT (pairT δ r) (pairT M_mesh v))
    let badCount := ap2 (sumF (UB constOne2 periodicCutBad3)) (pw D M_mesh) (pairT M_tot par)
    Γ ⊢[PRAAx] le badCount ((two * r + one) * pw D (pred M_mesh)) ⋏
      le (D * badCount) ((two * r + one) * pw D M_mesh) := by
  intro D par badCount
  have hD1 : Γ ⊢[PRAAx] le one D := by dsimp only [D]; exact le_add_left one (two * δ)
  have hMs : Γ ⊢[PRAAx] M_mesh ≐ succ (pred M_mesh) := Common.pos_of_one_le hM1
  have hunion : Γ ⊢[PRAAx] le badCount
      (ap2 (sumF (pB (aw constOne2 periodicCutBad3))) M_tot (pairT (pw D M_mesh) par)) :=
    union_bound constOne2 periodicCutBad3 (pw D M_mesh) M_tot par
  let nomPar := pairT (pairT O lam) (pairT v (δ + r))
  have hsep_nom : Γ ⊢[PRAAx] lt (two * (δ + r)) lam := by ipra_le sl hsep
  have hnom_le1 : Γ ⊢[PRAAx] le (ap2 (sumF nomLatticeProxBody) M_tot nomPar) one := by
    let Q : Fm PTm (n + 1) :=
      le (ap2 (sumF nomLatticeProxBody) (var 0) (Syn.shift nomPar)) one
    have main : Γ ⊢[PRAAx] Q.subst (Syn.inst M_tot) := by
      refine qfIndUpTo M_tot (le_QF _ _) ?_ ?_
      · simp only [Q, subst_le, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
          one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        ipra_rw [sum_zero nomLatticeProxBody nomPar]
        ipra_le 1
      · simp only [Q, subst_le, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, one,
          subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let k := (var 0 : PTm (n + 1))
        let Δ : List (Fm PTm (n + 1)) := lt k (Syn.shift M_tot) :: Q :: Γ.map Fm.shift
        change Δ ⊢[PRAAx] _
        have ih : Δ ⊢[PRAAx] Q := Prf.hyp1
        have es := sum_succ' (Γ := Δ) nomLatticeProxBody k (Syn.shift nomPar)
        have hnp_s : Syn.shift nomPar =
            pairT (pairT (Syn.shift O) (Syn.shift lam))
              (pairT (Syn.shift v) (Syn.shift δ + Syn.shift r)) := by
          simp [nomPar, Syn.shift]
        have eat : Δ ⊢[PRAAx] inst2 nomLatticeProxBody k (Syn.shift nomPar) ≐
            leInd (ad (Syn.shift O + k * Syn.shift lam) (Syn.shift v)) (Syn.shift δ + Syn.shift r) := by
          rw [hnp_s]; exact nomLatticeProxBody_at k _ _ _ _
        have hsep' : Δ ⊢[PRAAx] lt (two * (Syn.shift δ + Syn.shift r)) (Syn.shift lam) := by
          have hs := hsep_nom.shift
          simp only [Fm.shift, subst_lt, PTm.subst_mul, PTm.subst_add, two, one,
            ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
          exact (hs.wk.wk : Δ ⊢[PRAAx] _)
        ipra_cases (lt_or_le (Syn.shift δ + Syn.shift r)
            (ad (Syn.shift O + k * Syn.shift lam) (Syn.shift v))) as [hmiss, hhit]
          with [ih, es, eat, hsep']
        · have e0 := eat.eqTrans (leInd_of_gt hmiss)
          ipra_le sl ih with -natEq es - natEq e0
        · let Δh : List (Fm PTm (n + 1)) :=
            le (ad (Syn.shift O + k * Syn.shift lam) (Syn.shift v)) (Syn.shift δ + Syn.shift r) :: Δ
          change Δh ⊢[PRAAx] _
          have e1 : Δh ⊢[PRAAx] inst2 nomLatticeProxBody k (Syn.shift nomPar) ≐ one :=
            eat.eqTrans (leInd_of_le hhit)
          have hprev0 : Δh ⊢[PRAAx] ap2 (sumF nomLatticeProxBody) k (Syn.shift nomPar) ≐ zero := by
            refine sum_zero_of_bounded nomLatticeProxBody (Syn.shift nomPar) k (.allI (.impI ?_))
            let m := (var 0 : PTm (n + 1 + 1))
            let Δm : List (Fm PTm (n + 1 + 1)) := lt m (Syn.shift k) :: Δh.map Fm.shift
            change Δm ⊢[PRAAx] _
            have hnp_s2 : Syn.shift (Syn.shift nomPar) =
                pairT (pairT (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam)))
                  (pairT (Syn.shift (Syn.shift v)) (Syn.shift (Syn.shift δ) + Syn.shift (Syn.shift r))) := by
              simp [nomPar, Syn.shift]
            rw [hnp_s2]
            refine (nomLatticeProxBody_at m _ _ _ _).eqTrans ?_
            have hhit' : Δm ⊢[PRAAx]
                le (ad (Syn.shift (Syn.shift O) + Syn.shift k * Syn.shift (Syn.shift lam))
                  (Syn.shift (Syn.shift v)))
                  (Syn.shift (Syn.shift δ) + Syn.shift (Syn.shift r)) := by
              have hs : Δm ⊢[PRAAx]
                  (le (ad (Syn.shift O + k * Syn.shift lam) (Syn.shift v))
                    (Syn.shift δ + Syn.shift r)).shift := hhit.shift.wk
              unfold ad at hs ⊢
              simp only [Fm.shift, subst_le, PTm.subst_add, PTm.subst_monus, PTm.subst_mul] at hs
              exact hs
            have hsep'' : Δm ⊢[PRAAx]
                lt (two * (Syn.shift (Syn.shift δ) + Syn.shift (Syn.shift r)))
                  (Syn.shift (Syn.shift lam)) := by
              have hs := hsep'.shift
              simp only [Fm.shift, subst_lt, PTm.subst_mul, PTm.subst_add, two, one,
                ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
              exact (hs.wk : Δm ⊢[PRAAx] _)
            have hlt_mk : Δm ⊢[PRAAx] lt m (Syn.shift k) := Prf.hyp0
            ipra_cases (lt_or_le (Syn.shift (Syn.shift δ) + Syn.shift (Syn.shift r))
                (ad (Syn.shift (Syn.shift O) + m * Syn.shift (Syn.shift lam)) (Syn.shift (Syn.shift v))))
              as [hm_miss, hm_hit] with [hhit', hsep'', hlt_mk]
            · exact leInd_of_gt hm_miss
            · have heq := nominal_lattice_unique_within_radius
                (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam))
                (Syn.shift (Syn.shift δ) + Syn.shift (Syn.shift r))
                (Syn.shift (Syn.shift v)) m (Syn.shift k) hsep'' hm_hit hhit'
              exact .botE _ ((Common.ne_of_lt hlt_mk).impE heq)
          ipra_le 0 with -natEq es - natEq hprev0 - natEq e1
    simp only [Q, subst_le, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at main
    exact main
  let capM := (two * r + one) * pw D (pred M_mesh)
  have hsum_m : Γ ⊢[PRAAx]
      le (ap2 (sumF (pB (aw constOne2 periodicCutBad3))) M_tot (pairT (pw D M_mesh) par))
         (capM * ap2 (sumF nomLatticeProxBody) M_tot nomPar) := by
    let Qm : Fm PTm (n + 1) :=
      le (ap2 (sumF (pB (aw constOne2 periodicCutBad3))) (var 0)
            (pairT (Syn.shift (pw D M_mesh)) (Syn.shift par)))
         (Syn.shift capM * ap2 (sumF nomLatticeProxBody) (var 0) (Syn.shift nomPar))
    have mn : Γ ⊢[PRAAx] Qm.subst (Syn.inst M_tot) := by
      refine qfIndUpTo M_tot (le_QF _ _) ?_ ?_
      · simp only [Qm, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift]
        ipra_rw [sum_zero (pB (aw constOne2 periodicCutBad3)) (pairT (pw D M_mesh) par),
          sum_zero nomLatticeProxBody nomPar]
        ipra_le 0
      · simp only [Qm, subst_le, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, subst_ap2,
          subst_pairT, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let m := (var 0 : PTm (n + 1))
        let Δ : List (Fm PTm (n + 1)) := lt m (Syn.shift M_tot) :: Qm :: Γ.map Fm.shift
        change Δ ⊢[PRAAx] _
        have ih : Δ ⊢[PRAAx] Qm := Prf.hyp1
        have esL := sum_succ' (Γ := Δ) (pB (aw constOne2 periodicCutBad3)) m
          (pairT (Syn.shift (pw D M_mesh)) (Syn.shift par))
        have esR := sum_succ' (Γ := Δ) nomLatticeProxBody m (Syn.shift nomPar)
        have hpt : Δ ⊢[PRAAx]
            le (inst2 (pB (aw constOne2 periodicCutBad3)) m
                  (pairT (Syn.shift (pw D M_mesh)) (Syn.shift par)))
               (Syn.shift capM * inst2 nomLatticeProxBody m (Syn.shift nomPar)) := by
          have hnp_s : Syn.shift nomPar =
              pairT (pairT (Syn.shift O) (Syn.shift lam))
                (pairT (Syn.shift v) (Syn.shift δ + Syn.shift r)) := by
            simp [nomPar, Syn.shift]
          have hD_s : Syn.shift D = two * Syn.shift δ + one := by simp [D, Syn.shift, two, one]
          have hpw_s : Syn.shift (pw D M_mesh) = pw (Syn.shift D) (Syn.shift M_mesh) := by
            simp [pw, Syn.shift]
          have hO' : Δ ⊢[PRAAx] le (Syn.shift δ) (Syn.shift O) := by
            have hs := hO.shift; simp only [Fm.shift, subst_le] at hs; exact (hs.wk.wk : Δ ⊢[PRAAx] _)
          have hD1' : Δ ⊢[PRAAx] le one (Syn.shift D) := by
            have hs := hD1.shift
            simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
            exact (hs.wk.wk : Δ ⊢[PRAAx] _)
          have hM1' : Δ ⊢[PRAAx] le one (Syn.shift M_mesh) := by
            have hs := hM1.shift
            simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
            exact (hs.wk.wk : Δ ⊢[PRAAx] _)
          have hMs' : Δ ⊢[PRAAx] Syn.shift M_mesh ≐ succ (pred (Syn.shift M_mesh)) :=
            Common.pos_of_one_le hM1'
          have enom_at : Δ ⊢[PRAAx] inst2 nomLatticeProxBody m (Syn.shift nomPar) ≐
              leInd (ad (Syn.shift O + m * Syn.shift lam) (Syn.shift v)) (Syn.shift δ + Syn.shift r) := by
            rw [hnp_s]; exact nomLatticeProxBody_at m _ _ _ _
          have epB : Δ ⊢[PRAAx]
              inst2 (pB (aw constOne2 periodicCutBad3)) m
                (pairT (Syn.shift (pw D M_mesh)) (Syn.shift par)) ≐
              ap2 (sumF (colB (aw constOne2 periodicCutBad3))) (pw (Syn.shift D) (Syn.shift M_mesh))
                (pairT m (Syn.shift par)) := by
            rw [inst2_pB, hpw_s]
            exact congrAp2 (sumF _) (fst_pair _ _) (congrPairT (.eqRefl m) (snd_pair _ _))
          ipra_cases (lt_or_le (Syn.shift δ + Syn.shift r)
              (ad (Syn.shift O + m * Syn.shift lam) (Syn.shift v))) as [hmiss, hhit]
            with [hO', hD1', hMs', enom_at, epB]
          · let Δ0 : List (Fm PTm (n + 1)) :=
              lt (Syn.shift δ + Syn.shift r) (ad (Syn.shift O + m * Syn.shift lam) (Syn.shift v)) :: Δ
            change Δ0 ⊢[PRAAx] _
            have hcol0 : Δ0 ⊢[PRAAx]
                ap2 (sumF (colB (aw constOne2 periodicCutBad3))) (pw (Syn.shift D) (Syn.shift M_mesh))
                  (pairT m (Syn.shift par)) ≐ zero := by
              refine sum_zero_of_bounded _ _ (pw (Syn.shift D) (Syn.shift M_mesh)) (.allI (.impI ?_))
              let ω := (var 0 : PTm (n + 1 + 1))
              let Δω : List (Fm PTm (n + 1 + 1)) :=
                lt ω (Syn.shift (pw (Syn.shift D) (Syn.shift M_mesh))) :: Δ0.map Fm.shift
              change Δω ⊢[PRAAx] _
              rw [inst2_colB, UnionUtility.inst3_aw]
              simp only [shift_pairT, inst2_constOne2]
              have efst : Δω ⊢[PRAAx] fstT (pairT (Syn.shift m) (Syn.shift (Syn.shift par))) ≐ Syn.shift m :=
                fst_pair _ _
              have esnd : Δω ⊢[PRAAx] sndT (pairT (Syn.shift m) (Syn.shift (Syn.shift par))) ≐
                  Syn.shift (Syn.shift par) := snd_pair _ _
              have hpar_s2 : Syn.shift (Syn.shift par) =
                  pairT (pairT (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam)))
                    (pairT (pairT (Syn.shift (Syn.shift δ)) (Syn.shift (Syn.shift r)))
                      (pairT (Syn.shift (Syn.shift M_mesh)) (Syn.shift (Syn.shift v)))) := by
                simp [par, Syn.shift]
              have ebad1 : Δω ⊢[PRAAx]
                  inst3 periodicCutBad3 ω (fstT (pairT (Syn.shift m) (Syn.shift (Syn.shift par))))
                    (sndT (pairT (Syn.shift m) (Syn.shift (Syn.shift par)))) ≐
                  inst3 periodicCutBad3 ω (Syn.shift m) (Syn.shift (Syn.shift par)) :=
                congrInst3 periodicCutBad3 (.eqRefl ω) efst esnd
              have ebad2 : Δω ⊢[PRAAx]
                  inst3 periodicCutBad3 ω (Syn.shift m) (Syn.shift (Syn.shift par)) ≐
                  leInd (ad (cutPos (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam))
                    (Syn.shift (Syn.shift δ)) (Syn.shift m)
                    (dg (two * Syn.shift (Syn.shift δ) + one)
                      (rem (Syn.shift m) (Syn.shift (Syn.shift M_mesh))) ω))
                    (Syn.shift (Syn.shift v))) (Syn.shift (Syn.shift r)) := by
                rw [hpar_s2]; exact periodicCutBad3_at ω (Syn.shift m) _ _ _ _ _ _
              let D2 := two * Syn.shift (Syn.shift δ) + one
              let uω := dg D2 (rem (Syn.shift m) (Syn.shift (Syn.shift M_mesh))) ω
              have hD2s : Δω ⊢[PRAAx] D2 ≐ succ (two * Syn.shift (Syn.shift δ)) := by
                dsimp only [D2]; ipra_ring
              have hD2s' : Δω ⊢[PRAAx] D2 ≐ succ (pred D2) :=
                Common.pos_of_one_le (by dsimp only [D2]; exact le_add_left one _)
              have hu_lt : Δω ⊢[PRAAx] lt uω D2 := ProductPower.rem_lt'' hD2s' _
              have hu_le : Δω ⊢[PRAAx] le uω (two * Syn.shift (Syn.shift δ)) :=
                Order.le_of_lt_succ (lt_congr (.eqRefl uω) hD2s hu_lt)
              have hO'' : Δω ⊢[PRAAx] le (Syn.shift (Syn.shift δ)) (Syn.shift (Syn.shift O)) := by
                have hs := hO'.shift; simp only [Fm.shift, subst_le] at hs
                exact (hs.wk : Δω ⊢[PRAAx] _)
              have hmiss' : Δω ⊢[PRAAx]
                  lt (Syn.shift (Syn.shift δ) + Syn.shift (Syn.shift r))
                    (ad (Syn.shift (Syn.shift O) + Syn.shift m * Syn.shift (Syn.shift lam))
                      (Syn.shift (Syn.shift v))) := by
                have hs : Δω ⊢[PRAAx]
                    (lt (Syn.shift δ + Syn.shift r)
                      (ad (Syn.shift O + m * Syn.shift lam) (Syn.shift v))).shift := hmiss.shift.wk
                unfold ad at hs ⊢
                simp only [Fm.shift, subst_lt, PTm.subst_add, PTm.subst_monus, PTm.subst_mul] at hs
                exact hs
              have hcut_gt : Δω ⊢[PRAAx]
                  lt (Syn.shift (Syn.shift r))
                    (ad (cutPos (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam))
                      (Syn.shift (Syn.shift δ)) (Syn.shift m) uω) (Syn.shift (Syn.shift v))) := by
                ipra_cases (lt_or_le (Syn.shift (Syn.shift r))
                    (ad (cutPos (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam))
                      (Syn.shift (Syn.shift δ)) (Syn.shift m) uω) (Syn.shift (Syn.shift v))))
                  as [hok, hle_r] with [hu_le, hO'', hmiss']
                · exact hok
                · have hnom := cutPos_proximity_implies_nominal hO'' hu_le hle_r
                  exact .botE _ (le_lt_absurd _ hnom hmiss')
              have eind0 := leInd_of_gt hcut_gt
              ipra_lc natEq ebad1 + natEq ebad2 + natEq eind0
            exact le_congr (epB.eqTrans hcol0).eqSymm (.eqRefl _) (zero_le _)
          · let Δ1 : List (Fm PTm (n + 1)) :=
              le (ad (Syn.shift O + m * Syn.shift lam) (Syn.shift v)) (Syn.shift δ + Syn.shift r) :: Δ
            change Δ1 ⊢[PRAAx] _
            have enom1 : Δ1 ⊢[PRAAx] inst2 nomLatticeProxBody m (Syn.shift nomPar) ≐ one :=
              enom_at.eqTrans (leInd_of_le hhit)
            let i₀ := rem m (Syn.shift M_mesh)
            have hi₀_lt : Δ1 ⊢[PRAAx] lt i₀ (Syn.shift M_mesh) :=
              (div_mod_at (x := m) hMs').andE₂
            let innerPar := pairT (Syn.shift O + m * Syn.shift lam)
              (pairT (Syn.shift v + Syn.shift δ) (Syn.shift r))
            have ecol_eq : Δ1 ⊢[PRAAx]
                ap2 (sumF (colB (aw constOne2 periodicCutBad3))) (pw (Syn.shift D) (Syn.shift M_mesh))
                  (pairT m (Syn.shift par)) ≐
                ap2 (sumF (uniformSingleCoordBody cutProxUnitBody))
                  (pw (Syn.shift D) (Syn.shift M_mesh))
                  (pairT i₀ (pairT (Syn.shift D) innerPar)) := by
              refine sum_congr_bounded _ _ _ _ (pw (Syn.shift D) (Syn.shift M_mesh)) (.allI (.impI ?_))
              let ω := (var 0 : PTm (n + 1 + 1))
              let Δω : List (Fm PTm (n + 1 + 1)) :=
                lt ω (Syn.shift (pw (Syn.shift D) (Syn.shift M_mesh))) :: Δ1.map Fm.shift
              change Δω ⊢[PRAAx] _
              rw [inst2_colB, UnionUtility.inst3_aw]
              simp only [shift_pairT, inst2_constOne2]
              have efst : Δω ⊢[PRAAx] fstT (pairT (Syn.shift m) (Syn.shift (Syn.shift par))) ≐ Syn.shift m :=
                fst_pair _ _
              have esnd : Δω ⊢[PRAAx] sndT (pairT (Syn.shift m) (Syn.shift (Syn.shift par))) ≐
                  Syn.shift (Syn.shift par) := snd_pair _ _
              have hpar_s2 : Syn.shift (Syn.shift par) =
                  pairT (pairT (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam)))
                    (pairT (pairT (Syn.shift (Syn.shift δ)) (Syn.shift (Syn.shift r)))
                      (pairT (Syn.shift (Syn.shift M_mesh)) (Syn.shift (Syn.shift v)))) := by
                simp [par, Syn.shift]
              have eL1 : Δω ⊢[PRAAx]
                  inst3 periodicCutBad3 ω (fstT (pairT (Syn.shift m) (Syn.shift (Syn.shift par))))
                    (sndT (pairT (Syn.shift m) (Syn.shift (Syn.shift par)))) ≐
                  inst3 periodicCutBad3 ω (Syn.shift m) (Syn.shift (Syn.shift par)) :=
                congrInst3 periodicCutBad3 (.eqRefl ω) efst esnd
              have eL2 : Δω ⊢[PRAAx]
                  inst3 periodicCutBad3 ω (Syn.shift m) (Syn.shift (Syn.shift par)) ≐
                  leInd (ad (cutPos (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam))
                    (Syn.shift (Syn.shift δ)) (Syn.shift m)
                    (dg (two * Syn.shift (Syn.shift δ) + one)
                      (rem (Syn.shift m) (Syn.shift (Syn.shift M_mesh))) ω))
                    (Syn.shift (Syn.shift v))) (Syn.shift (Syn.shift r)) := by
                rw [hpar_s2]; exact periodicCutBad3_at ω (Syn.shift m) _ _ _ _ _ _
              have hi₀_s : Syn.shift i₀ = rem (Syn.shift m) (Syn.shift (Syn.shift M_mesh)) := by
                simp [i₀, Syn.shift]
              have hD_s2 : Syn.shift (Syn.shift D) = two * Syn.shift (Syn.shift δ) + one := by
                simp [D, Syn.shift, two, one]
              have hip_s : Syn.shift innerPar =
                  pairT (Syn.shift (Syn.shift O) + Syn.shift m * Syn.shift (Syn.shift lam))
                    (pairT (Syn.shift (Syn.shift v) + Syn.shift (Syn.shift δ))
                      (Syn.shift (Syn.shift r))) := by
                simp [innerPar, Syn.shift]
              have eR1 := uniformSingleCoordBody_at (Γ := Δω) cutProxUnitBody ω
                (Syn.shift i₀) (Syn.shift (Syn.shift D)) (Syn.shift innerPar)
              rw [hi₀_s, hD_s2, hip_s] at eR1
              have eR2 := cutProxUnitBody_at (Γ := Δω)
                (dg (two * Syn.shift (Syn.shift δ) + one) (rem (Syn.shift m) (Syn.shift (Syn.shift M_mesh))) ω)
                (Syn.shift (Syn.shift O) + Syn.shift m * Syn.shift (Syn.shift lam))
                (Syn.shift (Syn.shift v) + Syn.shift (Syn.shift δ))
                (Syn.shift (Syn.shift r))
              have hO'' : Δω ⊢[PRAAx] le (Syn.shift (Syn.shift δ)) (Syn.shift (Syn.shift O)) := by
                have hs := hO'.shift; simp only [Fm.shift, subst_le] at hs
                exact (hs.wk : Δω ⊢[PRAAx] _)
              let uω := dg (two * Syn.shift (Syn.shift δ) + one)
                (rem (Syn.shift m) (Syn.shift (Syn.shift M_mesh))) ω
              have ec_add := cutPos_add_delta (Γ := Δω)
                (lam := Syn.shift (Syn.shift lam)) (m := Syn.shift m) (u := uω) hO''
              have ead_eq : Δω ⊢[PRAAx]
                  ad (cutPos (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam))
                    (Syn.shift (Syn.shift δ)) (Syn.shift m) uω) (Syn.shift (Syn.shift v)) ≐
                  ad ((Syn.shift (Syn.shift O) + Syn.shift m * Syn.shift (Syn.shift lam)) + uω)
                    (Syn.shift (Syn.shift v) + Syn.shift (Syn.shift δ)) :=
                (ad_add_right _ _ (Syn.shift (Syn.shift δ))).eqSymm.eqTrans
                  (congrAdd (congrMonus ec_add (.eqRefl _)) (congrMonus (.eqRefl _) ec_add))
              have ele_eq : Δω ⊢[PRAAx]
                  leInd (ad (cutPos (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam))
                    (Syn.shift (Syn.shift δ)) (Syn.shift m) uω) (Syn.shift (Syn.shift v)))
                    (Syn.shift (Syn.shift r)) ≐
                  leInd (ad ((Syn.shift (Syn.shift O) + Syn.shift m * Syn.shift (Syn.shift lam)) + uω)
                    (Syn.shift (Syn.shift v) + Syn.shift (Syn.shift δ)))
                    (Syn.shift (Syn.shift r)) :=
                congrMonus (.eqRefl one) (Common.congrSg (congrMonus ead_eq (.eqRefl _)))
              rw [hi₀_s, hD_s2, hip_s]
              ipra_lc natEq eL1 + natEq eL2 + natEq ele_eq - natEq eR1 - natEq eR2
            have hunif := uniform_single_coord_count (Γ := Δ1) cutProxUnitBody
              (Syn.shift M_mesh) (Syn.shift D) i₀ innerPar hD1' hi₀_lt
            have hint := interval_ad_count_bound (Γ := Δ1)
              (Syn.shift O + m * Syn.shift lam) (Syn.shift v + Syn.shift δ) (Syn.shift r) (Syn.shift D)
            have hcap_s : Syn.shift capM =
                (two * Syn.shift r + one) * pw (Syn.shift D) (pred (Syn.shift M_mesh)) := by
              simp [capM, pw, Syn.shift, two, one]
            rw [hcap_s]
            ipra_le 𝔞 (pw (Syn.shift D) (pred (Syn.shift M_mesh))) * sl hint with
              -natEq epB - natEq ecol_eq - natEq hunif +
              ((2 * 𝔞 (Syn.shift r) + 1) * 𝔞 (pw (Syn.shift D) (pred (Syn.shift M_mesh)))) * natEq enom1
        ipra_le sl ih + sl hpt with
          -natEq esL + 𝔞 (Syn.shift capM) * natEq esR
    simp only [Qm, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] at mn
    exact mn
  have h1 : Γ ⊢[PRAAx] le badCount ((two * r + one) * pw D (pred M_mesh)) := by
    dsimp only [capM] at hsum_m
    ipra_le sl hunion + sl hsum_m +
      ((2 * 𝔞 r + 1) * 𝔞 (pw D (pred M_mesh))) * sl hnom_le1
  have epwD : Γ ⊢[PRAAx] pw D M_mesh ≐ pw D (pred M_mesh) * D :=
    (congrAp2 powF hMs (.eqRefl D)).eqTrans (pw_succ D (pred M_mesh))
  have h2 : Γ ⊢[PRAAx] le (D * badCount) ((two * r + one) * pw D M_mesh) := by
    ipra_le 𝔞 D * sl h1 with (2 * 𝔞 r + 1) * natEq epwD
  exact .andI h1 h2

end PeriodicCutProximity

/-! ## Section 4: Periodic Cell Tiling, Conditional Midpoint Lift Selection, & Lipschitz Expectation Enclosure -/

section ConditionalAndJointExpectation

/-- Step test `[c(succ i, x) ≤ v] = leInd (c(succ i, x)) v` over `0 = i`, `1 = ⟨v, x⟩`. -/
def seqStepTest (c : PTm 2) : PTm 2 :=
  leInd (Syn.subst ![succ (var 0), sndT (var 1)] c) (fstT (var 1))

theorem seqStepTest_at (c : PTm 2) (i v x : PTm n) :
    Γ ⊢[PRAAx] inst2 (seqStepTest c) i (pairT v x) ≐ leInd (inst2 c (succ i) x) v := by
  have hc : Syn.subst ![i, pairT v x] (Syn.subst ![succ (var 0), sndT (var 1)] c) =
      inst2 c (succ i) (sndT (pairT v x)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 (seqStepTest c) i (pairT v x) =
      leInd (inst2 c (succ i) (sndT (pairT v x))) (fstT (pairT v x)) := by
    simp only [seqStepTest, leInd, sg, inst2, PTm.subst_monus, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_fstT, hc]
    rfl
  rw [hrw]
  exact congrMonus (.eqRefl one) (Common.congrSg (congrMonus
    (congrInst2 c (.eqRefl _) (snd_pair v x)) (fst_pair v x)))

/-- Explicit primitive-recursive interval index `i_⋆ < M` with `c(i_⋆, x) ≤ v < c(succ i_⋆, x)`. -/
def seqCellIdx (c : PTm 2) (M v x : PTm n) : PTm n :=
  Search.mu (seqStepTest c) M (pairT v x)

/-- **Discrete Intermediate-Interval Search**:
for any sequence `c(i, x)` with `1 ≤ M`, `c(0, x) ≤ v`, and `v < c(M, x)`,
`i_⋆ = seqCellIdx c M v x` satisfies `i_⋆ < M`, `c(i_⋆, x) ≤ v`, and `v < c(succ i_⋆, x)`. -/
theorem sequence_interval_search (c : PTm 2) (M v x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M)
    (h0 : Γ ⊢[PRAAx] le (inst2 c zero x) v)
    (hM : Γ ⊢[PRAAx] lt v (inst2 c M x)) :
    let i_s := seqCellIdx c M v x
    Γ ⊢[PRAAx] lt i_s M ⋏ le (inst2 c i_s x) v ⋏ lt v (inst2 c (succ i_s) x) := by
  intro i_s
  have hMs : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le hM1
  have hpred_lt : Γ ⊢[PRAAx] lt (pred M) M :=
    lt_congr (.eqRefl _) hMs.eqSymm (le_refl (succ (pred M)))
  have htest_last : Γ ⊢[PRAAx] inst2 (seqStepTest c) (pred M) (pairT v x) ≐ zero := by
    have eat := seqStepTest_at (Γ := Γ) c (pred M) v x
    have ecM : Γ ⊢[PRAAx] inst2 c (succ (pred M)) x ≐ inst2 c M x :=
      congrInst2 c hMs.eqSymm (.eqRefl x)
    have hgt : Γ ⊢[PRAAx] lt v (inst2 c (succ (pred M)) x) :=
      lt_congr (.eqRefl v) ecM.eqSymm hM
    exact eat.eqTrans (leInd_of_gt hgt)
  have hspec := Search.search_spec (Γ := Γ) (f := seqStepTest c) M zero (pairT v x)
  have hi_lt : Γ ⊢[PRAAx] lt i_s M := by
    ipra_cases (lt_or_le i_s M) as [hok, hge] with [hpred_lt, htest_last]
    · exact hok
    · have hp_lt_i : (le M i_s :: Γ) ⊢[PRAAx] lt (pred M) i_s :=
        lt_of_lt_of_le hpred_lt hge
      have hne := Search.search_minimal hp_lt_i
      exact .botE _ (hne.impE htest_last)
  have htest0 : Γ ⊢[PRAAx] inst2 (seqStepTest c) i_s (pairT v x) ≐ zero :=
    hspec.andE₂.andE₁.impE hi_lt
  have hlt_succ : Γ ⊢[PRAAx] lt v (inst2 c (succ i_s) x) := by
    have eat := seqStepTest_at (Γ := Γ) c i_s v x
    have hle0 : Γ ⊢[PRAAx] leInd (inst2 c (succ i_s) x) v ≐ zero := eat.eqSymm.eqTrans htest0
    ipra_cases (lt_or_le v (inst2 c (succ i_s) x)) as [hok, hle] with [hle0]
    · exact hok
    · have h1 := (leInd_of_le hle).eqSymm.eqTrans hle0
      exact .botE _ (succ_ne_zero (a := zero) h1)
  have hle_curr : Γ ⊢[PRAAx] le (inst2 c i_s x) v := by
    ipra_cases (zero_or_succ i_s) as [hi0, his] with [h0]
    · exact le_congr (congrInst2 c hi0.eqSymm (.eqRefl x)) (.eqRefl v) h0
    · let Δs : List (Fm PTm n) := (i_s ≐ succ (pred i_s)) :: Γ
      change Δs ⊢[PRAAx] _
      have hp_lt : Δs ⊢[PRAAx] lt (pred i_s) i_s :=
        lt_congr (.eqRefl _) his.eqSymm (le_refl (succ (pred i_s)))
      have hne : Δs ⊢[PRAAx] neg (inst2 (seqStepTest c) (pred i_s) (pairT v x) ≐ zero) :=
        Search.search_minimal hp_lt
      have eat := seqStepTest_at (Γ := Δs) c (pred i_s) v x
      have ec_eq : Δs ⊢[PRAAx] inst2 c (succ (pred i_s)) x ≐ inst2 c i_s x :=
        congrInst2 c his.eqSymm (.eqRefl x)
      ipra_cases (lt_or_le v (inst2 c i_s x)) as [hbad, hok] with [hne, eat, ec_eq]
      · have hbad' := lt_congr (.eqRefl v) ec_eq.eqSymm hbad
        have h0' := eat.eqTrans (leInd_of_gt hbad')
        exact .botE _ (hne.impE h0')
      · exact hok
  exact .andI hi_lt (.andI hle_curr hlt_succ)

/-- Periodic cut position `m` on configuration `ω_cut`. -/
def periodicCutAt (O lam δ M_mesh ω_cut m : PTm n) : PTm n :=
  cutPos O lam δ m (dg (two * δ + one) (rem m M_mesh) ω_cut)

/-- 2-variable body `periodicCutBody` over `0 = m`, `1 = ⟨⟨O, lam⟩, ⟨δ, ⟨M_mesh, ω_cut⟩⟩⟩`. -/
def periodicCutBody : PTm 2 :=
  let ol := fstT (var 1)
  let rest := sndT (var 1)
  let mw := sndT rest
  periodicCutAt (fstT ol) (sndT ol) (fstT rest) (fstT mw) (sndT mw) (var 0)

theorem periodicCutBody_at (m O lam δ M_mesh ω_cut : PTm n) :
    let cpar := pairT (pairT O lam) (pairT δ (pairT M_mesh ω_cut))
    Γ ⊢[PRAAx] inst2 periodicCutBody m cpar ≐ periodicCutAt O lam δ M_mesh ω_cut m := by
  intro cpar
  have hrw : inst2 periodicCutBody m cpar =
      periodicCutAt (fstT (fstT cpar)) (sndT (fstT cpar)) (fstT (sndT cpar))
        (fstT (sndT (sndT cpar))) (sndT (sndT (sndT cpar))) m := by
    simp [periodicCutBody, periodicCutAt, cutPos, dg, inst2, two, one]
  rw [hrw]
  have eO : Γ ⊢[PRAAx] fstT (fstT cpar) ≐ O := (fst_pair _ _).fstE
  have elam : Γ ⊢[PRAAx] sndT (fstT cpar) ≐ lam := (fst_pair _ _).sndE
  have eδ : Γ ⊢[PRAAx] fstT (sndT cpar) ≐ δ := (snd_pair _ _).fstE
  have eM : Γ ⊢[PRAAx] fstT (sndT (sndT cpar)) ≐ M_mesh := (snd_pair _ _).sndE.fstE
  have eω : Γ ⊢[PRAAx] sndT (sndT (sndT cpar)) ≐ ω_cut := (snd_pair _ _).sndE.sndE
  have eD : Γ ⊢[PRAAx] two * fstT (sndT cpar) + one ≐ two * δ + one :=
    congrAdd (congrMul (.eqRefl two) eδ) (.eqRefl one)
  have edg : Γ ⊢[PRAAx]
      dg (two * fstT (sndT cpar) + one) (rem m (fstT (sndT (sndT cpar)))) (sndT (sndT (sndT cpar))) ≐
      dg (two * δ + one) (rem m M_mesh) ω_cut :=
    congrAp2 remF (congrAp2 quoF eω (congrAp2 powF (congrAp2 remF (.eqRefl m) eM) eD)) eD
  exact congrMonus (congrAdd (congrAdd eO (congrMul (.eqRefl m) elam)) edg) eδ

/-- Exact periodic shift identity:
`periodicCutAt O lam δ M_mesh ω_cut (j + M_mesh * k) ≐ periodicCutAt O lam δ M_mesh ω_cut j + k * (M_mesh * lam)`. -/
theorem periodicCutAt_add_period (O lam δ M_mesh ω_cut j k : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M_mesh)
    (hO : Γ ⊢[PRAAx] le δ O) :
    Γ ⊢[PRAAx] periodicCutAt O lam δ M_mesh ω_cut (j + M_mesh * k) ≐
      periodicCutAt O lam δ M_mesh ω_cut j + k * (M_mesh * lam) := by
  have hMs : Γ ⊢[PRAAx] M_mesh ≐ succ (pred M_mesh) := Common.pos_of_one_le hM1
  have erem : Γ ⊢[PRAAx] rem (j + M_mesh * k) M_mesh ≐ rem j M_mesh :=
    (Division.div_mod_add_mul (x := j) (k := k) hMs).andE₂
  let D := two * δ + one
  have edg : Γ ⊢[PRAAx] dg D (rem (j + M_mesh * k) M_mesh) ω_cut ≐ dg D (rem j M_mesh) ω_cut :=
    congrAp2 remF (congrAp2 quoF (.eqRefl ω_cut) (congrAp2 powF erem (.eqRefl D))) (.eqRefl D)
  have eL := cutPos_add_delta (Γ := Γ) (lam := lam) (m := j + M_mesh * k)
    (u := dg D (rem (j + M_mesh * k) M_mesh) ω_cut) hO
  have eR := cutPos_add_delta (Γ := Γ) (lam := lam) (m := j)
    (u := dg D (rem j M_mesh) ω_cut) hO
  have hadd : Γ ⊢[PRAAx]
      δ + periodicCutAt O lam δ M_mesh ω_cut (j + M_mesh * k) ≐
      δ + (periodicCutAt O lam δ M_mesh ω_cut j + k * (M_mesh * lam)) := by
    unfold periodicCutAt
    ipra_lc natEq eL + natEq edg - natEq eR
  exact add_left_cancel hadd

/-- Midpoint of base cell `j < M_mesh` on cut configuration `ω_cut`. -/
def periodicMidpoint (O lam δ M_mesh ω_cut j : PTm n) : PTm n :=
  quo (periodicCutAt O lam δ M_mesh ω_cut j + periodicCutAt O lam δ M_mesh ω_cut (succ j)) two

/-- Doubly-trimmed lifted-cell membership indicator for cell `j` choosing lift `ℓ`:
`inBandInd (c_j + ℓ * B_per + 2 * τ) (monus (c_{j+1} + ℓ * B_per) (2 * τ)) v`,
over `0 = j`, `1 = ⟨⟨ω_lift, K_lift⟩, ⟨⟨τ, v⟩, cpar⟩⟩`. -/
def liftedDoublyTrimmedCellBody : PTm 2 :=
  let wk := fstT (var 1)
  let rest := sndT (var 1)
  let tv := fstT rest
  let cpar := sndT rest
  let ω_lift := fstT wk
  let K_lift := sndT wk
  let τ := fstT tv
  let v := sndT tv
  let ol := fstT cpar
  let dmw := sndT cpar
  let mw := sndT dmw
  let O := fstT ol
  let lam := sndT ol
  let δ := fstT dmw
  let M_mesh := fstT mw
  let ω_cut := sndT mw
  let B_per := M_mesh * lam
  let ℓ := dg K_lift (var 0) ω_lift
  let cj := periodicCutAt O lam δ M_mesh ω_cut (var 0) + ℓ * B_per
  let cj1 := periodicCutAt O lam δ M_mesh ω_cut (succ (var 0)) + ℓ * B_per
  inBandInd (cj + two * τ) (monus cj1 (two * τ)) v

theorem liftedDoublyTrimmedCellBody_at (j ω_lift K_lift τ v O lam δ M_mesh ω_cut : PTm n) :
    let cpar := pairT (pairT O lam) (pairT δ (pairT M_mesh ω_cut))
    let lpar := pairT (pairT ω_lift K_lift) (pairT (pairT τ v) cpar)
    let B_per := M_mesh * lam
    let ℓ := dg K_lift j ω_lift
    Γ ⊢[PRAAx] inst2 liftedDoublyTrimmedCellBody j lpar ≐
      inBandInd (periodicCutAt O lam δ M_mesh ω_cut j + ℓ * B_per + two * τ)
        (monus (periodicCutAt O lam δ M_mesh ω_cut (succ j) + ℓ * B_per) (two * τ)) v := by
  intro cpar lpar B_per ℓ
  have hrw : inst2 liftedDoublyTrimmedCellBody j lpar =
      let wk := fstT lpar
      let rest := sndT lpar
      let tv := fstT rest
      let cp := sndT rest
      let ol := fstT cp
      let dmw := sndT cp
      let mw := sndT dmw
      let bp := fstT mw * sndT ol
      let l0 := dg (sndT wk) j (fstT wk)
      inBandInd
        (periodicCutAt (fstT ol) (sndT ol) (fstT dmw) (fstT mw) (sndT mw) j + l0 * bp + two * fstT tv)
        (monus (periodicCutAt (fstT ol) (sndT ol) (fstT dmw) (fstT mw) (sndT mw) (succ j) + l0 * bp)
          (two * fstT tv))
        (sndT tv) := by
    simp [liftedDoublyTrimmedCellBody, periodicCutAt, cutPos, inBandInd, leInd, sg, dg, inst2, two, one]
  rw [hrw]
  have eωl : Γ ⊢[PRAAx] fstT (fstT lpar) ≐ ω_lift := (fst_pair _ _).fstE
  have eKl : Γ ⊢[PRAAx] sndT (fstT lpar) ≐ K_lift := (fst_pair _ _).sndE
  have eτ : Γ ⊢[PRAAx] fstT (fstT (sndT lpar)) ≐ τ := (snd_pair _ _).fstE.fstE
  have ev : Γ ⊢[PRAAx] sndT (fstT (sndT lpar)) ≐ v := (snd_pair _ _).fstE.sndE
  have ecp : Γ ⊢[PRAAx] sndT (sndT lpar) ≐ cpar := (snd_pair _ _).sndE
  have eO : Γ ⊢[PRAAx] fstT (fstT (sndT (sndT lpar))) ≐ O := ecp.fstE.fstE
  have elam : Γ ⊢[PRAAx] sndT (fstT (sndT (sndT lpar))) ≐ lam := ecp.fstE.sndE
  have eδ : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT lpar))) ≐ δ := ecp.sndE.fstE
  have eM : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT lpar)))) ≐ M_mesh := ecp.sndE.sndE.fstE
  have eωc : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT lpar)))) ≐ ω_cut := ecp.sndE.sndE.sndE
  have eD : Γ ⊢[PRAAx] two * fstT (sndT (sndT (sndT lpar))) + one ≐ two * δ + one :=
    congrAdd (congrMul (.eqRefl two) eδ) (.eqRefl one)
  have ecut : ∀ m : PTm n, Γ ⊢[PRAAx]
      periodicCutAt (fstT (fstT (sndT (sndT lpar)))) (sndT (fstT (sndT (sndT lpar))))
        (fstT (sndT (sndT (sndT lpar)))) (fstT (sndT (sndT (sndT (sndT lpar)))))
        (sndT (sndT (sndT (sndT (sndT lpar))))) m ≐
      periodicCutAt O lam δ M_mesh ω_cut m := fun m =>
    congrMonus (congrAdd (congrAdd eO (congrMul (.eqRefl m) elam))
      (congrAp2 remF (congrAp2 quoF eωc (congrAp2 powF (congrAp2 remF (.eqRefl m) eM) eD)) eD)) eδ
  have eℓ : Γ ⊢[PRAAx] dg (sndT (fstT lpar)) j (fstT (fstT lpar)) ≐ ℓ :=
    congrAp2 remF (congrAp2 quoF eωl (congrAp2 powF (.eqRefl j) eKl)) eKl
  have ebp : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT lpar)))) * sndT (fstT (sndT (sndT lpar))) ≐ B_per :=
    congrMul eM elam
  have elbp : Γ ⊢[PRAAx]
      dg (sndT (fstT lpar)) j (fstT (fstT lpar)) *
        (fstT (sndT (sndT (sndT (sndT lpar)))) * sndT (fstT (sndT (sndT lpar)))) ≐
      ℓ * B_per := congrMul eℓ ebp
  have e2τ : Γ ⊢[PRAAx] two * fstT (fstT (sndT lpar)) ≐ two * τ := congrMul (.eqRefl two) eτ
  exact congrMul
    (congrMonus (.eqRefl one) (Common.congrSg (congrMonus
      (congrAdd (congrAdd (ecut j) elbp) e2τ) ev)))
    (congrMonus (.eqRefl one) (Common.congrSg (congrMonus ev
      (congrMonus (congrAdd (ecut (succ j)) elbp) e2τ))))

private def spikeBitBody : PTm 2 :=
  eqb (var 0) (fstT (var 1)) * sndT (var 1)

private theorem spikeBitBody_at (j i₀ val : PTm n) :
    Γ ⊢[PRAAx] inst2 spikeBitBody j (pairT i₀ val) ≐ eqb j i₀ * val := by
  have hrw : inst2 spikeBitBody j (pairT i₀ val) =
      eqb j (fstT (pairT i₀ val)) * sndT (pairT i₀ val) := by
    simp [spikeBitBody, inst2]
  rw [hrw]
  exact congrMul (Common.congrEqb (.eqRefl j) (fst_pair i₀ val)) (snd_pair i₀ val)

/-- **Unique Doubly-Trimmed Periodic Cell & Lift Identification Away from Bad Cuts**:
on a good cut configuration `ω_cut` (`oB periodicCutBad3 = 0` for `M_tot = K_lift * M_mesh + 1`
and radius `2 τ`), any `v` with `c_0 ≤ v < c_0 + K_lift * (M_mesh * lam)` has explicit indices
`k_⋆ = quo (v ∸ c_0) (M_mesh * lam) < K_lift` and `i_⋆ < M_mesh` such that:
1. `ad v (periodicMidpoint(i_⋆) + k_⋆ * B_per) ≤ lam + 2 δ`, and
2. for every lift configuration `ω_lift`, the doubly-trimmed lifted union indicator
   `sg (∑_{j < M_mesh} inDoublyTrimmedLiftedCell(j))` equals `eqb (dg K_lift i_⋆ ω_lift) k_⋆`. -/
theorem periodic_good_cut_unique_doubly_trimmed
    (O lam δ τ M_mesh K_lift ω_cut ω_lift v : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M_mesh)
    (hO : Γ ⊢[PRAAx] le δ O)
    (hmesh : Γ ⊢[PRAAx] lt (two * δ + two * (two * τ)) lam)
    (hv_lo : Γ ⊢[PRAAx] le (periodicCutAt O lam δ M_mesh ω_cut zero) v)
    (hv_hi : Γ ⊢[PRAAx] lt v (periodicCutAt O lam δ M_mesh ω_cut zero + K_lift * (M_mesh * lam)))
    (hgood : Γ ⊢[PRAAx]
      inst2 (oB periodicCutBad3) ω_cut
        (pairT (K_lift * M_mesh + one)
          (pairT (pairT O lam) (pairT (pairT δ (two * τ)) (pairT M_mesh v)))) ≐ zero) :
    let B_per := M_mesh * lam
    let c₀ := periodicCutAt O lam δ M_mesh ω_cut zero
    let k_s := quo (monus v c₀) B_per
    let v₀ := c₀ + rem (monus v c₀) B_per
    let cpar := pairT (pairT O lam) (pairT δ (pairT M_mesh ω_cut))
    let i_s := seqCellIdx periodicCutBody M_mesh v₀ cpar
    let lpar := pairT (pairT ω_lift K_lift) (pairT (pairT τ v) cpar)
    Γ ⊢[PRAAx] lt i_s M_mesh ⋏ lt k_s K_lift ⋏
      le (ad v (periodicMidpoint O lam δ M_mesh ω_cut i_s + k_s * B_per)) (lam + two * δ) ⋏
      (sg (ap2 (sumF liftedDoublyTrimmedCellBody) M_mesh lpar) ≐
        eqb (dg K_lift i_s ω_lift) k_s) := by
  intro B_per c₀ k_s v₀ cpar i_s lpar
  have hlam1 : Γ ⊢[PRAAx] le one lam := by ipra_le sl hmesh + 2 * 𝔞 δ + 4 * 𝔞 τ
  have hB1 : Γ ⊢[PRAAx] le one B_per := Common.one_le_mul M_mesh lam hM1 hlam1
  have hBs : Γ ⊢[PRAAx] B_per ≐ succ (pred B_per) := Common.pos_of_one_le hB1
  have h2δ_lam : Γ ⊢[PRAAx] le (two * δ) lam := by ipra_le sl hmesh + 4 * 𝔞 τ + 1
  have hdm := div_mod_at (Γ := Γ) (x := monus v c₀) hBs
  have hev_c₀ : Γ ⊢[PRAAx] v ≐ c₀ + monus v c₀ := eq_add_of_le hv_lo
  have hv_decomp : Γ ⊢[PRAAx] v ≐ v₀ + k_s * B_per := by
    dsimp only [v₀, k_s]; ipra_lc natEq hev_c₀ + natEq hdm.andE₁
  have hk_lt : Γ ⊢[PRAAx] lt k_s K_lift := by
    have hlt_mul : Γ ⊢[PRAAx] lt (monus v c₀) (B_per * K_lift) := by
      dsimp only [B_per, c₀] at hev_c₀ ⊢
      ipra_le sl hv_hi with natEq hev_c₀
    exact Division.quo_lt_of_lt_mul hBs hlt_mul
  have hv₀_lo : Γ ⊢[PRAAx] le (inst2 periodicCutBody zero cpar) v₀ := by
    have ec0 := periodicCutBody_at (Γ := Γ) zero O lam δ M_mesh ω_cut
    exact le_congr ec0.eqSymm (.eqRefl v₀) (le_add_right c₀ _)
  have ecM_per : Γ ⊢[PRAAx] periodicCutAt O lam δ M_mesh ω_cut M_mesh ≐ c₀ + B_per := by
    have e1 := periodicCutAt_add_period O lam δ M_mesh ω_cut zero one hM1 hO
    have e2 : Γ ⊢[PRAAx] zero + M_mesh * one ≐ M_mesh := by ipra_ring
    exact (congrMonus (congrAdd (congrAdd (.eqRefl O) (congrMul e2.eqSymm (.eqRefl lam)))
      (congrAp2 remF (congrAp2 quoF (.eqRefl ω_cut)
        (congrAp2 powF (congrAp2 remF e2.eqSymm (.eqRefl M_mesh)) (.eqRefl _))) (.eqRefl _)))
      (.eqRefl δ)).eqTrans (e1.eqTrans (by dsimp only [c₀, B_per]; ipra_ring))
  have hv₀_hi : Γ ⊢[PRAAx] lt v₀ (inst2 periodicCutBody M_mesh cpar) := by
    have ecM := periodicCutBody_at (Γ := Γ) M_mesh O lam δ M_mesh ω_cut
    have hlt_B : Γ ⊢[PRAAx] lt v₀ (c₀ + B_per) := by
      dsimp only [v₀]; ipra_le sl hdm.andE₂
    exact lt_congr (.eqRefl v₀) (ecM.eqTrans ecM_per).eqSymm hlt_B
  have hsearch := sequence_interval_search periodicCutBody M_mesh v₀ cpar hM1 hv₀_lo hv₀_hi
  have hi_lt : Γ ⊢[PRAAx] lt i_s M_mesh := hsearch.andE₁
  have eci_at := periodicCutBody_at (Γ := Γ) i_s O lam δ M_mesh ω_cut
  have eci1_at := periodicCutBody_at (Γ := Γ) (succ i_s) O lam δ M_mesh ω_cut
  have hci_v₀ : Γ ⊢[PRAAx] le (periodicCutAt O lam δ M_mesh ω_cut i_s) v₀ :=
    le_congr eci_at (.eqRefl v₀) hsearch.andE₂.andE₁
  have hv₀_ci1 : Γ ⊢[PRAAx] lt v₀ (periodicCutAt O lam δ M_mesh ω_cut (succ i_s)) :=
    lt_congr (.eqRefl v₀) eci1_at hsearch.andE₂.andE₂
  let D := two * δ + one
  have hDs : Γ ⊢[PRAAx] D ≐ succ (two * δ) := by dsimp only [D]; ipra_ring
  have hDs' : Γ ⊢[PRAAx] D ≐ succ (pred D) :=
    Common.pos_of_one_le (by dsimp only [D]; exact le_add_left one _)
  have hu_bd : ∀ idx : PTm n, Γ ⊢[PRAAx] le (dg D idx ω_cut) (two * δ) := fun idx =>
    Order.le_of_lt_succ (lt_congr (.eqRefl _) hDs (ProductPower.rem_lt'' hDs' (quo ω_cut (pw D idx))))
  have hmid_dist : Γ ⊢[PRAAx]
      le (ad v (periodicMidpoint O lam δ M_mesh ω_cut i_s + k_s * B_per)) (lam + two * δ) := by
    have h1 := perturbed_cell_midpoint_distance O lam δ i_s
      (dg D (rem i_s M_mesh) ω_cut) (dg D (rem (succ i_s) M_mesh) ω_cut) v₀
      hO (hu_bd _) (hu_bd _) h2δ_lam hci_v₀ (le_of_lt hv₀_ci1)
    have ead := ad_add_right (Γ := Γ) v₀ (periodicMidpoint O lam δ M_mesh ω_cut i_s) (k_s * B_per)
    have ev_eq : Γ ⊢[PRAAx]
        ad v (periodicMidpoint O lam δ M_mesh ω_cut i_s + k_s * B_per) ≐
        ad v₀ (periodicMidpoint O lam δ M_mesh ω_cut i_s) :=
      (congrAdd (congrMonus hv_decomp (.eqRefl _)) (congrMonus (.eqRefl _) hv_decomp)).eqTrans ead
    exact le_congr ev_eq.eqSymm (.eqRefl _) h1
  let gpar := pairT (pairT O lam) (pairT (pairT δ (two * τ)) (pairT M_mesh v))
  have hoB_sum : Γ ⊢[PRAAx]
      ap2 (sumF (rowB periodicCutBad3)) (K_lift * M_mesh + one) (pairT ω_cut gpar) ≐ zero := by
    have h0 := hgood
    rw [inst2_oB] at h0
    exact (congrAp2 (sumF (rowB periodicCutBad3)) (fst_pair _ _).eqSymm
      (congrPairT (.eqRefl ω_cut) (snd_pair _ _).eqSymm)).eqTrans h0
  have hcut_far : ∀ {m : PTm n}, (Γ ⊢[PRAAx] lt m (K_lift * M_mesh + one)) →
      (Γ ⊢[PRAAx] lt (two * τ) (ad (periodicCutAt O lam δ M_mesh ω_cut m) v)) := by
    intro m hm
    have hr0 := sum_zero_elim (rowB periodicCutBad3) hoB_sum hm
    rw [inst2_rowB] at hr0
    have hbad0 : Γ ⊢[PRAAx] inst3 periodicCutBad3 ω_cut m gpar ≐ zero :=
      (congrInst3 periodicCutBad3 (fst_pair _ _).eqSymm (.eqRefl m) (snd_pair _ _).eqSymm).eqTrans hr0
    have eat := periodicCutBad3_at (Γ := Γ) ω_cut m O lam δ (two * τ) M_mesh v
    have hle0 : Γ ⊢[PRAAx] leInd (ad (periodicCutAt O lam δ M_mesh ω_cut m) v) (two * τ) ≐ zero :=
      eat.eqSymm.eqTrans hbad0
    ipra_cases (lt_or_le (two * τ) (ad (periodicCutAt O lam δ M_mesh ω_cut m) v)) as [hok, hle] with [hle0]
    · exact hok
    · exact .botE _ (succ_ne_zero (a := zero) ((leInd_of_le hle).eqSymm.eqTrans hle0))
  have hmR_lt : Γ ⊢[PRAAx] lt (succ i_s + M_mesh * k_s) (K_lift * M_mesh + one) := by
    have h1 : Γ ⊢[PRAAx] le (M_mesh * succ k_s) (M_mesh * K_lift) := mul_le_mul_left M_mesh hk_lt
    ipra_le sl hi_lt + sl h1
  have hmL_lt : Γ ⊢[PRAAx] lt (i_s + M_mesh * k_s) (K_lift * M_mesh + one) := by
    ipra_le sl hmR_lt + 1
  have hm0_lt : Γ ⊢[PRAAx] lt (zero + M_mesh * k_s) (K_lift * M_mesh + one) := by
    have h1 : Γ ⊢[PRAAx] le (M_mesh * succ k_s) (M_mesh * K_lift) := mul_le_mul_left M_mesh hk_lt
    ipra_le sl hM1 + sl h1 + 1
  have hfarL := hcut_far hmL_lt
  have hfarR := hcut_far hmR_lt
  have hfar0 := hcut_far hm0_lt
  have eperL := periodicCutAt_add_period O lam δ M_mesh ω_cut i_s k_s hM1 hO
  have eperR := periodicCutAt_add_period O lam δ M_mesh ω_cut (succ i_s) k_s hM1 hO
  have eper0 := periodicCutAt_add_period O lam δ M_mesh ω_cut zero k_s hM1 hO
  have hlo_strict : Γ ⊢[PRAAx]
      lt (periodicCutAt O lam δ M_mesh ω_cut i_s + k_s * B_per + two * τ) v := by
    have hleL : Γ ⊢[PRAAx] le (periodicCutAt O lam δ M_mesh ω_cut i_s + k_s * B_per) v := by
      ipra_le sl hci_v₀ with -natEq hv_decomp
    have hm0 : Γ ⊢[PRAAx] monus (periodicCutAt O lam δ M_mesh ω_cut i_s + k_s * B_per) v ≐ zero := hleL
    have heL := eq_add_of_le hleL
    have hfarL' : Γ ⊢[PRAAx] lt (two * τ)
        (ad (periodicCutAt O lam δ M_mesh ω_cut i_s + k_s * B_per) v) :=
      lt_congr (.eqRefl _)
        (congrAdd (congrMonus eperL (.eqRefl v)) (congrMonus (.eqRefl v) eperL)) hfarL
    unfold ad at hfarL'
    ipra_le sl hfarL' with -natEq hm0 + natEq heL
  have hc0k_strict : Γ ⊢[PRAAx] lt (c₀ + k_s * B_per) v := by
    have hc0_v₀ : Γ ⊢[PRAAx] le c₀ v₀ := le_add_right c₀ _
    have hle0 : Γ ⊢[PRAAx] le (c₀ + k_s * B_per) v := by
      ipra_le sl hc0_v₀ with -natEq hv_decomp
    have hm0 : Γ ⊢[PRAAx] monus (c₀ + k_s * B_per) v ≐ zero := hle0
    have he0 := eq_add_of_le hle0
    have hfar0' : Γ ⊢[PRAAx] lt (two * τ) (ad (c₀ + k_s * B_per) v) :=
      lt_congr (.eqRefl _)
        (congrAdd (congrMonus eper0 (.eqRefl v)) (congrMonus (.eqRefl v) eper0)) hfar0
    unfold ad at hfar0'
    ipra_le sl hfar0' + 2 * 𝔞 τ with -natEq hm0 + natEq he0
  have hlo_2τ : Γ ⊢[PRAAx] le (periodicCutAt O lam δ M_mesh ω_cut i_s + k_s * B_per + two * τ) v :=
    le_of_lt hlo_strict
  have hci_strict : Γ ⊢[PRAAx] lt (periodicCutAt O lam δ M_mesh ω_cut i_s + k_s * B_per) v := by
    ipra_le sl hlo_strict + 2 * 𝔞 τ
  have hhi_2τ : Γ ⊢[PRAAx] le v
      (monus (periodicCutAt O lam δ M_mesh ω_cut (succ i_s) + k_s * B_per) (two * τ)) := by
    have hleR : Γ ⊢[PRAAx] le v (periodicCutAt O lam δ M_mesh ω_cut (succ i_s) + k_s * B_per) := by
      ipra_le sl hv₀_ci1 + 1 with natEq hv_decomp
    have hm0 : Γ ⊢[PRAAx] monus v (periodicCutAt O lam δ M_mesh ω_cut (succ i_s) + k_s * B_per) ≐ zero := hleR
    have heR := eq_add_of_le hleR
    have hfarR' : Γ ⊢[PRAAx] lt (two * τ)
        (ad (periodicCutAt O lam δ M_mesh ω_cut (succ i_s) + k_s * B_per) v) :=
      lt_congr (.eqRefl _)
        (congrAdd (congrMonus eperR (.eqRefl v)) (congrMonus (.eqRefl v) eperR)) hfarR
    have h2τ_le : Γ ⊢[PRAAx] le (two * τ)
        (periodicCutAt O lam δ M_mesh ω_cut (succ i_s) + k_s * B_per) := by
      unfold ad at hfarR'
      ipra_le sl hfarR' + 𝔞 v + 1 with -natEq hm0 + natEq heR
    have heR_mon := eq_add_of_le h2τ_le
    unfold ad at hfarR'
    ipra_le sl hfarR' + 1 with -natEq hm0 + natEq heR - natEq heR_mon
  have hcut_mono : ∀ {Δ0 : List (Fm PTm (n + 1))} {a b : PTm (n + 1)},
      (Δ0 ⊢[PRAAx] le (Syn.shift δ) (Syn.shift O)) →
      (Δ0 ⊢[PRAAx] le (two * Syn.shift δ) (Syn.shift lam)) →
      (Δ0 ⊢[PRAAx] le a b) →
      (Δ0 ⊢[PRAAx]
        le (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) a)
           (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) b)) := by
    intro Δ0 a b hO0 h2δ0 hab
    let O' := Syn.shift O
    let lam' := Syn.shift lam
    let δ' := Syn.shift δ
    let M' := Syn.shift M_mesh
    let ω' := Syn.shift ω_cut
    let D' := two * δ' + one
    have hDs0 : Δ0 ⊢[PRAAx] D' ≐ succ (two * δ') := by dsimp only [D']; ipra_ring
    have hDs0' : Δ0 ⊢[PRAAx] D' ≐ succ (pred D') :=
      Common.pos_of_one_le (by dsimp only [D']; exact le_add_left one _)
    have hua : Δ0 ⊢[PRAAx] le (dg D' (rem a M') ω') (two * δ') :=
      Order.le_of_lt_succ (lt_congr (.eqRefl _) hDs0 (ProductPower.rem_lt'' hDs0' _))
    have ea := cutPos_add_delta (Γ := Δ0) (O := O') (lam := lam') (δ := δ') (m := a) (u := dg D' (rem a M') ω') hO0
    have eb := cutPos_add_delta (Γ := Δ0) (O := O') (lam := lam') (δ := δ') (m := b) (u := dg D' (rem b M') ω') hO0
    ipra_cases (eq_or_ne a b) as [heq, hne] with [hua, h2δ0, hab, ea, eb]
    · exact le_congr
        (congrMonus (congrAdd (congrAdd (.eqRefl O') (congrMul heq (.eqRefl lam')))
          (congrAp2 remF (congrAp2 quoF (.eqRefl ω')
            (congrAp2 powF (congrAp2 remF heq (.eqRefl M')) (.eqRefl D'))) (.eqRefl D')))
          (.eqRefl δ')).eqSymm
        (.eqRefl _) (le_refl _)
    · have hlt : (neg (a ≐ b) :: Δ0) ⊢[PRAAx] lt a b := Order.lt_of_le_of_ne hab hne
      have heb := eq_add_of_le hlt
      unfold periodicCutAt
      dsimp only [D', O', lam', δ', M', ω'] at hua h2δ0 ea eb ⊢
      ipra_le sl hua + sl h2δ0 + 𝔞 (monus b (succ a)) * 𝔞 (Syn.shift lam) +
        𝔞 (dg (two * Syn.shift δ + one) (rem b (Syn.shift M_mesh)) (Syn.shift ω_cut)) with
        natEq eb - natEq ea + natEq heb * 𝔞 (Syn.shift lam)
  -- Exact sum identification `ap2 (sumF liftedDoublyTrimmedCellBody) M_mesh lpar ≐ eqb (dg K_lift i_s ω_lift) k_s`:
  let targetBit := eqb (dg K_lift i_s ω_lift) k_s
  have hsum_eq : Γ ⊢[PRAAx]
      ap2 (sumF liftedDoublyTrimmedCellBody) M_mesh lpar ≐ targetBit := by
    have hcongr : Γ ⊢[PRAAx]
        ap2 (sumF liftedDoublyTrimmedCellBody) M_mesh lpar ≐
        ap2 (sumF spikeBitBody) M_mesh (pairT i_s targetBit) := by
      refine sum_congr_bounded _ _ _ _ M_mesh (.allI (.impI ?_))
      let j := (var 0 : PTm (n + 1))
      let Δj : List (Fm PTm (n + 1)) := lt j (Syn.shift M_mesh) :: Γ.map Fm.shift
      change Δj ⊢[PRAAx] _
      have hj : Δj ⊢[PRAAx] lt j (Syn.shift M_mesh) := Prf.hyp0
      have hlpar_s : Syn.shift lpar =
          pairT (pairT (Syn.shift ω_lift) (Syn.shift K_lift))
            (pairT (pairT (Syn.shift τ) (Syn.shift v))
              (pairT (pairT (Syn.shift O) (Syn.shift lam))
                (pairT (Syn.shift δ) (pairT (Syn.shift M_mesh) (Syn.shift ω_cut))))) := by
        simp [lpar, cpar, Syn.shift]
      have eL : Δj ⊢[PRAAx] inst2 liftedDoublyTrimmedCellBody j (Syn.shift lpar) ≐
          inBandInd
            (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) j +
              dg (Syn.shift K_lift) j (Syn.shift ω_lift) * (Syn.shift M_mesh * Syn.shift lam) + two * Syn.shift τ)
            (monus
              (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (succ j) +
                dg (Syn.shift K_lift) j (Syn.shift ω_lift) * (Syn.shift M_mesh * Syn.shift lam))
              (two * Syn.shift τ))
            (Syn.shift v) := by
        rw [hlpar_s]; exact liftedDoublyTrimmedCellBody_at j _ _ _ _ _ _ _ _ _
      simp only [shift_pairT]
      have eR := spikeBitBody_at (Γ := Δj) j (Syn.shift i_s) (Syn.shift targetBit)
      have hO' : Δj ⊢[PRAAx] le (Syn.shift δ) (Syn.shift O) := by
        have hs := hO.shift; simp only [Fm.shift, subst_le] at hs; exact (hs.wk : Δj ⊢[PRAAx] _)
      have h2δ_lam' : Δj ⊢[PRAAx] le (two * Syn.shift δ) (Syn.shift lam) := by
        have hs := h2δ_lam.shift
        simp only [Fm.shift, subst_le, PTm.subst_mul, two, one,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
        exact (hs.wk : Δj ⊢[PRAAx] _)
      have hv_d' : Δj ⊢[PRAAx] Syn.shift v ≐
          Syn.shift v₀ + Syn.shift k_s * (Syn.shift M_mesh * Syn.shift lam) := by
        have hs := hv_decomp.shift
        simp only [Fm.shift, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, B_per] at hs
        exact (hs.wk : Δj ⊢[PRAAx] _)
      have hcut_s : ∀ m : PTm n, Syn.shift (periodicCutAt O lam δ M_mesh ω_cut m) =
          periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (Syn.shift m) := by
        intro m; simp [periodicCutAt, cutPos, dg, Syn.shift, two, one]
      have hz_s : Syn.shift (zero : PTm n) = zero := by simp [Syn.shift]
      have hc0k_lt' : Δj ⊢[PRAAx]
          lt (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) zero +
            Syn.shift k_s * (Syn.shift M_mesh * Syn.shift lam)) (Syn.shift v) := by
        have hs := hc0k_strict.shift
        simp only [Fm.shift, subst_lt, PTm.subst_add, PTm.subst_mul, c₀, B_per] at hs
        have h1 : Δj ⊢[PRAAx] _ := hs.wk
        simp only [subst_succ_eq_shift] at h1
        rw [hcut_s zero, hz_s] at h1; exact h1
      have hci_lt' : Δj ⊢[PRAAx]
          lt (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (Syn.shift i_s) +
            Syn.shift k_s * (Syn.shift M_mesh * Syn.shift lam)) (Syn.shift v) := by
        have hs := hci_strict.shift
        simp only [Fm.shift, subst_lt, PTm.subst_add, PTm.subst_mul, B_per] at hs
        have h1 : Δj ⊢[PRAAx] _ := hs.wk
        simp only [subst_succ_eq_shift] at h1
        rw [hcut_s i_s] at h1; exact h1
      have hv₀_ci1' : Δj ⊢[PRAAx]
          lt (Syn.shift v₀)
            (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (succ (Syn.shift i_s))) := by
        have hs := hv₀_ci1.shift; simp only [Fm.shift, subst_lt] at hs
        have h1 : Δj ⊢[PRAAx] _ := hs.wk
        simp only [subst_succ_eq_shift] at h1
        have hss : Syn.shift (succ i_s) = succ (Syn.shift i_s) := by simp [Syn.shift]
        rw [hcut_s (succ i_s), hss] at h1; exact h1
      have ecM_per' : Δj ⊢[PRAAx]
          periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (Syn.shift M_mesh) ≐
          periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) zero +
            (Syn.shift M_mesh * Syn.shift lam) := by
        have hs := ecM_per.shift
        simp only [Fm.shift, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, c₀, B_per] at hs
        have h1 : Δj ⊢[PRAAx] _ := hs.wk
        simp only [subst_succ_eq_shift] at h1
        rw [hcut_s M_mesh, hcut_s zero, hz_s] at h1; exact h1
      have hi_lt' : Δj ⊢[PRAAx] lt (Syn.shift i_s) (Syn.shift M_mesh) := by
        have hs := hi_lt.shift; simp only [Fm.shift, subst_lt] at hs; exact (hs.wk : Δj ⊢[PRAAx] _)
      have hv₀_cM' : Δj ⊢[PRAAx]
          lt (Syn.shift v₀)
            (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) zero +
              (Syn.shift M_mesh * Syn.shift lam)) :=
        lt_congr (.eqRefl _) ecM_per' (lt_of_lt_of_le hv₀_ci1' (hcut_mono hO' h2δ_lam' hi_lt'))
      let ℓj := dg (Syn.shift K_lift) j (Syn.shift ω_lift)
      let B' := Syn.shift M_mesh * Syn.shift lam
      -- Split on `ℓj` vs `Syn.shift k_s` first!
      ipra_cases (lt_or_le ℓj (Syn.shift k_s)) as [hℓ_lt, hℓ_ge] with
        [hj, eL, eR, hO', h2δ_lam', hv_d', hc0k_lt', hci_lt', hv₀_ci1', ecM_per', hv₀_cM']
      · -- Case A: `ℓj < k_s` (`succ ℓj ≤ k_s`) — `inBandInd = 0` AND `eqb j i_s * targetBit = 0`!
        let ΔA : List (Fm PTm (n + 1)) := lt ℓj (Syn.shift k_s) :: Δj
        change ΔA ⊢[PRAAx] _
        have hcj1_cM := hcut_mono hO' h2δ_lam' hj
        have hmul_k : ΔA ⊢[PRAAx] le (succ ℓj * B') (Syn.shift k_s * B') :=
          mul_le_mul_right B' hℓ_lt
        have hmon_le := Common.monus_le_self (Γ := ΔA)
          (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (succ j) + ℓj * B')
          (two * Syn.shift τ)
        have hhi_lt_v : ΔA ⊢[PRAAx]
            lt (monus (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (succ j) + ℓj * B')
              (two * Syn.shift τ)) (Syn.shift v) := by
          dsimp only [B'] at hmul_k hmon_le ⊢
          ipra_le sl hmon_le + sl hcj1_cM + sl hmul_k + sl hc0k_lt' with -natEq ecM_per'
        have eL0 := eL.eqTrans ((congrMul (.eqRefl _) (leInd_of_gt hhi_lt_v)).eqTrans (mul_zero _))
        have eR0 : ΔA ⊢[PRAAx] inst2 spikeBitBody j (pairT (Syn.shift i_s) (Syn.shift targetBit)) ≐ zero := by
          ipra_cases (eq_or_ne j (Syn.shift i_s)) as [hje, hjn] with [eR, hℓ_lt]
          · have etb0 : ((j ≐ Syn.shift i_s) :: ΔA) ⊢[PRAAx] Syn.shift targetBit ≐ zero := by
              have hs : Syn.shift targetBit =
                  eqb (dg (Syn.shift K_lift) (Syn.shift i_s) (Syn.shift ω_lift)) (Syn.shift k_s) := by
                simp [targetBit, dg, Syn.shift]
              rw [hs]
              have edg_eq : ((j ≐ Syn.shift i_s) :: ΔA) ⊢[PRAAx]
                  dg (Syn.shift K_lift) (Syn.shift i_s) (Syn.shift ω_lift) ≐ ℓj :=
                congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF hje.eqSymm (.eqRefl _))) (.eqRefl _)
              have hlt' := lt_congr edg_eq.eqSymm (.eqRefl _) hℓ_lt
              exact eqb_of_ne (Common.ne_of_lt hlt')
            ipra_lc natEq eR + 𝔞 (eqb j (Syn.shift i_s)) * natEq etb0
          · have heq0 := eqb_of_ne hjn
            ipra_lc natEq eR + natEq heq0 * 𝔞 (Syn.shift targetBit)
        exact eL0.eqTrans eR0.eqSymm
      · let ΔB : List (Fm PTm (n + 1)) := le (Syn.shift k_s) ℓj :: Δj
        change ΔB ⊢[PRAAx] _
        ipra_cases (lt_or_le (Syn.shift k_s) ℓj) as [hℓ_gt, hℓ_le] with
          [hj, eL, eR, hO', h2δ_lam', hv_d', hci_lt', hv₀_ci1', hv₀_cM', hℓ_ge]
        · -- Case B: `k_s < ℓj` (`succ k_s ≤ ℓj`) — `v < c_j + ℓj * B' + 2 τ`, so `inBandInd = 0` AND `RHS = 0`!
          let ΔB1 : List (Fm PTm (n + 1)) := lt (Syn.shift k_s) ℓj :: ΔB
          change ΔB1 ⊢[PRAAx] _
          have hc0_cj := hcut_mono hO' h2δ_lam' (zero_le j)
          have hmul_k : ΔB1 ⊢[PRAAx] le (succ (Syn.shift k_s) * B') (ℓj * B') :=
            mul_le_mul_right B' hℓ_gt
          have hv_lt_lo : ΔB1 ⊢[PRAAx]
              lt (Syn.shift v)
                (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) j +
                  ℓj * B' + two * Syn.shift τ) := by
            dsimp only [B'] at hmul_k ⊢
            ipra_le sl hv₀_cM' + sl hc0_cj + sl hmul_k + 2 * 𝔞 (Syn.shift τ) with natEq hv_d'
          have eL0 := eL.eqTrans ((congrMul (leInd_of_gt hv_lt_lo) (.eqRefl _)).eqTrans (zero_mul _))
          have eR0 : ΔB1 ⊢[PRAAx] inst2 spikeBitBody j (pairT (Syn.shift i_s) (Syn.shift targetBit)) ≐ zero := by
            ipra_cases (eq_or_ne j (Syn.shift i_s)) as [hje, hjn] with [eR, hℓ_gt]
            · have etb0 : ((j ≐ Syn.shift i_s) :: ΔB1) ⊢[PRAAx] Syn.shift targetBit ≐ zero := by
                have hs : Syn.shift targetBit =
                    eqb (dg (Syn.shift K_lift) (Syn.shift i_s) (Syn.shift ω_lift)) (Syn.shift k_s) := by
                  simp [targetBit, dg, Syn.shift]
                rw [hs]
                have edg_eq : ((j ≐ Syn.shift i_s) :: ΔB1) ⊢[PRAAx]
                    dg (Syn.shift K_lift) (Syn.shift i_s) (Syn.shift ω_lift) ≐ ℓj :=
                  congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF hje.eqSymm (.eqRefl _))) (.eqRefl _)
                have hgt' := lt_congr (.eqRefl _) edg_eq.eqSymm hℓ_gt
                exact eqb_of_ne (.impI ((Common.ne_of_lt hgt').wk.impE Prf.hyp0.eqSymm))
              ipra_lc natEq eR + 𝔞 (eqb j (Syn.shift i_s)) * natEq etb0
            · have heq0 := eqb_of_ne hjn
              ipra_lc natEq eR + natEq heq0 * 𝔞 (Syn.shift targetBit)
          exact eL0.eqTrans eR0.eqSymm
        · -- Case C: `ℓj ≐ k_s` — split on `j < i_s`, `i_s < j`, `j = i_s`!
          let ΔC : List (Fm PTm (n + 1)) := le ℓj (Syn.shift k_s) :: ΔB
          change ΔC ⊢[PRAAx] _
          have hℓ_eq : ΔC ⊢[PRAAx] ℓj ≐ Syn.shift k_s := le_antisymm hℓ_le hℓ_ge
          ipra_cases (lt_or_le j (Syn.shift i_s)) as [hj_lt, hj_ge] with
            [eL, eR, hO', h2δ_lam', hv_d', hci_lt', hv₀_ci1', hℓ_eq]
          · -- `j < i_s` (`succ j ≤ i_s`): `monus (c_{succ j} + k_s * B') (2 τ) ≤ c_{i_s} + k_s * B' < v`
            let ΔC1 : List (Fm PTm (n + 1)) := lt j (Syn.shift i_s) :: ΔC
            change ΔC1 ⊢[PRAAx] _
            have hcj1_ci := hcut_mono hO' h2δ_lam' hj_lt
            have hmon_le := Common.monus_le_self (Γ := ΔC1)
              (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (succ j) + ℓj * B')
              (two * Syn.shift τ)
            have hhi_lt_v : ΔC1 ⊢[PRAAx]
                lt (monus (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (succ j) + ℓj * B')
                  (two * Syn.shift τ)) (Syn.shift v) := by
              dsimp only [B'] at hmon_le ⊢
              ipra_le sl hmon_le + sl hcj1_ci + sl hci_lt' with
                -natEq hℓ_eq * 𝔞 (Syn.shift M_mesh * Syn.shift lam)
            have eL0 := eL.eqTrans ((congrMul (.eqRefl _) (leInd_of_gt hhi_lt_v)).eqTrans (mul_zero _))
            have heq0 := eqb_of_ne (Common.ne_of_lt hj_lt)
            have eR0 : ΔC1 ⊢[PRAAx] inst2 spikeBitBody j (pairT (Syn.shift i_s) (Syn.shift targetBit)) ≐ zero := by
              ipra_lc natEq eR + natEq heq0 * 𝔞 (Syn.shift targetBit)
            exact eL0.eqTrans eR0.eqSymm
          · let ΔC2 : List (Fm PTm (n + 1)) := le (Syn.shift i_s) j :: ΔC
            change ΔC2 ⊢[PRAAx] _
            ipra_cases (lt_or_le (Syn.shift i_s) j) as [hj_gt, hj_le] with
              [eL, eR, hO', h2δ_lam', hv_d', hv₀_ci1', hℓ_eq, hj_ge]
            · -- `i_s < j` (`succ i_s ≤ j`): `v < c_{succ i_s} + k_s * B' ≤ c_j + ℓj * B' + 2 τ`
              let ΔC3 : List (Fm PTm (n + 1)) := lt (Syn.shift i_s) j :: ΔC2
              change ΔC3 ⊢[PRAAx] _
              have hci1_cj := hcut_mono hO' h2δ_lam' hj_gt
              have hv_lt_lo : ΔC3 ⊢[PRAAx]
                  lt (Syn.shift v)
                    (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) j +
                      ℓj * B' + two * Syn.shift τ) := by
                have eB : ΔC3 ⊢[PRAAx] ℓj * B' ≐ Syn.shift k_s * B' := congrMul hℓ_eq (.eqRefl B')
                have h1 : ΔC3 ⊢[PRAAx]
                    lt (Syn.shift v₀ + Syn.shift k_s * B')
                      (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) j +
                        Syn.shift k_s * B' + two * Syn.shift τ) := by
                  ipra_le sl hv₀_ci1' + sl hci1_cj + 2 * 𝔞 (Syn.shift τ)
                exact lt_congr hv_d'.eqSymm
                  (congrAdd (congrAdd (.eqRefl _) eB.eqSymm) (.eqRefl _)) h1
              have eL0 := eL.eqTrans ((congrMul (leInd_of_gt hv_lt_lo) (.eqRefl _)).eqTrans (zero_mul _))
              have heq0 := eqb_of_ne (.impI ((Common.ne_of_lt hj_gt).wk.impE Prf.hyp0.eqSymm))
              have eR0 : ΔC3 ⊢[PRAAx] inst2 spikeBitBody j (pairT (Syn.shift i_s) (Syn.shift targetBit)) ≐ zero := by
                ipra_lc natEq eR + natEq heq0 * 𝔞 (Syn.shift targetBit)
              exact eL0.eqTrans eR0.eqSymm
            · -- `j ≐ i_s` AND `ℓj ≐ k_s`: BOTH sides equal `1`!
              let ΔC4 : List (Fm PTm (n + 1)) := le j (Syn.shift i_s) :: ΔC2
              change ΔC4 ⊢[PRAAx] _
              have hj_eq : ΔC4 ⊢[PRAAx] j ≐ Syn.shift i_s := le_antisymm hj_le hj_ge
              have hlo' : ΔC4 ⊢[PRAAx]
                  le (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (Syn.shift i_s) +
                    Syn.shift k_s * B' + two * Syn.shift τ) (Syn.shift v) := by
                have hs := hlo_2τ.shift
                simp only [Fm.shift, subst_le, PTm.subst_add, PTm.subst_mul, B_per, two, one,
                  ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
                have h1 : ΔC4 ⊢[PRAAx] _ := hs.wk.wk.wk.wk.wk
                simp only [subst_succ_eq_shift] at h1
                rw [hcut_s i_s] at h1; exact h1
              have hhi' : ΔC4 ⊢[PRAAx]
                  le (Syn.shift v)
                    (monus (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (succ (Syn.shift i_s)) +
                      Syn.shift k_s * B') (two * Syn.shift τ)) := by
                have hs := hhi_2τ.shift
                simp only [Fm.shift, subst_le, PTm.subst_monus, PTm.subst_add, PTm.subst_mul, B_per,
                  two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
                have h1 : ΔC4 ⊢[PRAAx] _ := hs.wk.wk.wk.wk.wk
                simp only [subst_succ_eq_shift] at h1
                have hss : Syn.shift (succ i_s) = succ (Syn.shift i_s) := by simp [Syn.shift]
                rw [hcut_s (succ i_s), hss] at h1; exact h1
              have ecj_eq : ΔC4 ⊢[PRAAx]
                  periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) j ≐
                  periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (Syn.shift i_s) :=
                congrMonus (congrAdd (congrAdd (.eqRefl _) (congrMul hj_eq (.eqRefl _)))
                  (congrAp2 remF (congrAp2 quoF (.eqRefl _)
                    (congrAp2 powF (congrAp2 remF hj_eq (.eqRefl _)) (.eqRefl _))) (.eqRefl _)))
                  (.eqRefl _)
              have ecj1_eq : ΔC4 ⊢[PRAAx]
                  periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (succ j) ≐
                  periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) (succ (Syn.shift i_s)) :=
                congrMonus (congrAdd (congrAdd (.eqRefl _) (congrMul (congrSucc hj_eq) (.eqRefl _)))
                  (congrAp2 remF (congrAp2 quoF (.eqRefl _)
                    (congrAp2 powF (congrAp2 remF (congrSucc hj_eq) (.eqRefl _)) (.eqRefl _))) (.eqRefl _)))
                  (.eqRefl _)
              have hlo_j := le_congr
                (congrAdd (congrAdd ecj_eq.eqSymm (congrMul hℓ_eq.eqSymm (.eqRefl _))) (.eqRefl _))
                (.eqRefl _) hlo'
              have hhi_j := le_congr (.eqRefl _)
                (congrMonus (congrAdd ecj1_eq.eqSymm (congrMul hℓ_eq.eqSymm (.eqRefl _))) (.eqRefl _))
                hhi'
              have eL1 := eL.eqTrans ((congrMul (leInd_of_le hlo_j) (leInd_of_le hhi_j)).eqTrans (one_mul one))
              have heqb_j : ΔC4 ⊢[PRAAx] eqb j (Syn.shift i_s) ≐ one := eqb_of_eq hj_eq
              have etb1 : ΔC4 ⊢[PRAAx] Syn.shift targetBit ≐ one := by
                have hs : Syn.shift targetBit =
                    eqb (dg (Syn.shift K_lift) (Syn.shift i_s) (Syn.shift ω_lift)) (Syn.shift k_s) := by
                  simp [targetBit, dg, Syn.shift]
                rw [hs]
                have edg_eq : ΔC4 ⊢[PRAAx]
                    dg (Syn.shift K_lift) (Syn.shift i_s) (Syn.shift ω_lift) ≐ ℓj :=
                  congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF hj_eq.eqSymm (.eqRefl _))) (.eqRefl _)
                exact eqb_of_eq (edg_eq.eqTrans hℓ_eq)
              ipra_lc natEq eL1 - natEq eR - natEq heqb_j * 𝔞 (Syn.shift targetBit) - natEq etb1
    -- Evaluate `ap2 (sumF spikeBitBody) M_mesh (pairT i_s targetBit)` via `sum_point_spike`:
    have hsp := sum_point_spike (Γ := Γ) spikeBitBody M_mesh i_s (pairT i_s targetBit) hi_lt
      (.allI (.impI (.impI ?_)))
    · have eat := spikeBitBody_at (Γ := Γ) i_s i_s targetBit
      have heq1 : Γ ⊢[PRAAx] eqb i_s i_s ≐ one := eqb_of_eq (.eqRefl i_s)
      ipra_lc natEq hcongr + natEq hsp + natEq eat + natEq heq1 * 𝔞 targetBit
    · let j := (var 0 : PTm (n + 1))
      let Δj : List (Fm PTm (n + 1)) :=
        neg (j ≐ Syn.shift i_s) :: lt j (Syn.shift M_mesh) :: Γ.map Fm.shift
      change Δj ⊢[PRAAx] _
      simp only [shift_pairT]
      have eat := spikeBitBody_at (Γ := Δj) j (Syn.shift i_s) (Syn.shift targetBit)
      have heq0 := eqb_of_ne (Prf.hyp0 : Δj ⊢[PRAAx] neg (j ≐ Syn.shift i_s))
      ipra_lc natEq eat + natEq heq0 * 𝔞 (Syn.shift targetBit)
  -- Since `targetBit ∈ {0, 1}`, `sg targetBit ≐ targetBit`:
  have hsg_tb : Γ ⊢[PRAAx] sg targetBit ≐ targetBit := by
    dsimp only [targetBit]
    ipra_cases (eq_or_ne (dg K_lift i_s ω_lift) k_s) as [heq, hne]
    · have e1 := eqb_of_eq heq
      exact (Common.congrSg e1).eqTrans ((sg_succ zero).eqTrans e1.eqSymm)
    · have e0 := eqb_of_ne hne
      exact (Common.congrSg e0).eqTrans (sg_zero.eqTrans e0.eqSymm)
  exact .andI hi_lt (.andI hk_lt (.andI hmid_dist ((Common.congrSg hsum_eq).eqTrans hsg_tb)))

/-- 3-variable midpoint-lift probability weight `midpointLiftWeight3 W₀` over
`0 = j`, `1 = ℓ`, `2 = ⟨cpar, x⟩` where `cpar = ⟨⟨O, lam⟩, ⟨δ, ⟨M_mesh, ω_cut⟩⟩⟩`:
`W₀(periodicMidpoint(j) + ℓ * (M_mesh * lam), x)`. -/
def midpointLiftWeight3 (W₀ : PTm 2) : PTm 3 :=
  let cpar := fstT (var 2)
  let x := sndT (var 2)
  let ol := fstT cpar
  let dmw := sndT cpar
  let mw := sndT dmw
  let O := fstT ol
  let lam := sndT ol
  let δ := fstT dmw
  let M_mesh := fstT mw
  let ω_cut := sndT mw
  let mid := periodicMidpoint O lam δ M_mesh ω_cut (var 0)
  Syn.subst ![mid + var 1 * (M_mesh * lam), x] W₀

theorem midpointLiftWeight3_at (W₀ : PTm 2) (j ℓ O lam δ M_mesh ω_cut x : PTm n) :
    let cpar := pairT (pairT O lam) (pairT δ (pairT M_mesh ω_cut))
    Γ ⊢[PRAAx] inst3 (midpointLiftWeight3 W₀) j ℓ (pairT cpar x) ≐
      inst2 W₀ (periodicMidpoint O lam δ M_mesh ω_cut j + ℓ * (M_mesh * lam)) x := by
  intro cpar
  let par := pairT cpar x
  have hrw : inst3 (midpointLiftWeight3 W₀) j ℓ par =
      let cp := fstT par
      let ol := fstT cp
      let dmw := sndT cp
      let mw := sndT dmw
      inst2 W₀
        (periodicMidpoint (fstT ol) (sndT ol) (fstT dmw) (fstT mw) (sndT mw) j +
          ℓ * (fstT mw * sndT ol))
        (sndT par) := by
    simp only [midpointLiftWeight3, inst3, inst2, Syn.subst_subst]
    congr 1; funext k; fin_cases k <;> simp [periodicMidpoint, periodicCutAt, cutPos, dg, two, one]
  rw [hrw]
  have ecp : Γ ⊢[PRAAx] fstT par ≐ cpar := fst_pair _ _
  have ex : Γ ⊢[PRAAx] sndT par ≐ x := snd_pair _ _
  have eO : Γ ⊢[PRAAx] fstT (fstT (fstT par)) ≐ O := ecp.fstE.fstE
  have elam : Γ ⊢[PRAAx] sndT (fstT (fstT par)) ≐ lam := ecp.fstE.sndE
  have eδ : Γ ⊢[PRAAx] fstT (sndT (fstT par)) ≐ δ := ecp.sndE.fstE
  have eM : Γ ⊢[PRAAx] fstT (sndT (sndT (fstT par))) ≐ M_mesh := ecp.sndE.sndE.fstE
  have eωc : Γ ⊢[PRAAx] sndT (sndT (sndT (fstT par))) ≐ ω_cut := ecp.sndE.sndE.sndE
  have eD : Γ ⊢[PRAAx] two * fstT (sndT (fstT par)) + one ≐ two * δ + one :=
    congrAdd (congrMul (.eqRefl two) eδ) (.eqRefl one)
  have ecut : ∀ m : PTm n, Γ ⊢[PRAAx]
      periodicCutAt (fstT (fstT (fstT par))) (sndT (fstT (fstT par))) (fstT (sndT (fstT par)))
        (fstT (sndT (sndT (fstT par)))) (sndT (sndT (sndT (fstT par)))) m ≐
      periodicCutAt O lam δ M_mesh ω_cut m := fun m =>
    congrMonus (congrAdd (congrAdd eO (congrMul (.eqRefl m) elam))
      (congrAp2 remF (congrAp2 quoF eωc (congrAp2 powF (congrAp2 remF (.eqRefl m) eM) eD)) eD)) eδ
  have emid : Γ ⊢[PRAAx]
      periodicMidpoint (fstT (fstT (fstT par))) (sndT (fstT (fstT par))) (fstT (sndT (fstT par)))
        (fstT (sndT (sndT (fstT par)))) (sndT (sndT (sndT (fstT par)))) j ≐
      periodicMidpoint O lam δ M_mesh ω_cut j :=
    congrAp2 quoF (congrAdd (ecut j) (ecut (succ j))) (.eqRefl two)
  exact congrInst2 W₀ (congrAdd emid (congrMul (.eqRefl ℓ) (congrMul eM elam))) ex

/-- Conditional lift-space doubly-trimmed inclusion summand `condLiftIncludedBody W₀`
over `0 = ω_lift`, `1 = ⟨⟨K_lift, τ⟩, ⟨v, ⟨cpar, x⟩⟩⟩`. -/
def condLiftIncludedBody (W₀ : PTm 2) : PTm 2 :=
  let kt := fstT (var 1)
  let rest := sndT (var 1)
  let v := fstT rest
  let cpx := sndT rest
  let cpar := fstT cpx
  let K_lift := fstT kt
  let τ := sndT kt
  let M_mesh := fstT (sndT (sndT cpar))
  let lpar := pairT (pairT (var 0) K_lift) (pairT (pairT τ v) cpar)
  ap2 (prodF (nonidDigitBody (midpointLiftWeight3 W₀))) M_mesh (pairT (var 0) (pairT K_lift cpx)) *
    sg (ap2 (sumF liftedDoublyTrimmedCellBody) M_mesh lpar)

theorem condLiftIncludedBody_at (W₀ : PTm 2) (ω_lift K_lift τ v O lam δ M_mesh ω_cut x : PTm n) :
    let cpar := pairT (pairT O lam) (pairT δ (pairT M_mesh ω_cut))
    let cpx := pairT cpar x
    let par := pairT (pairT K_lift τ) (pairT v cpx)
    let lpar := pairT (pairT ω_lift K_lift) (pairT (pairT τ v) cpar)
    Γ ⊢[PRAAx] inst2 (condLiftIncludedBody W₀) ω_lift par ≐
      nonidWeight (midpointLiftWeight3 W₀) M_mesh ω_lift K_lift cpx *
        sg (ap2 (sumF liftedDoublyTrimmedCellBody) M_mesh lpar) := by
  intro cpar cpx par lpar
  have hrw : inst2 (condLiftIncludedBody W₀) ω_lift par =
      let kt := fstT par
      let rest := sndT par
      let cp := fstT (sndT rest)
      let mm := fstT (sndT (sndT cp))
      ap2 (prodF (nonidDigitBody (midpointLiftWeight3 W₀))) mm
        (pairT ω_lift (pairT (fstT kt) (sndT rest))) *
      sg (ap2 (sumF liftedDoublyTrimmedCellBody) mm
        (pairT (pairT ω_lift (fstT kt)) (pairT (pairT (sndT kt) (fstT rest)) cp))) := by
    simp [condLiftIncludedBody, sg, inst2, one]
  rw [hrw]
  have eKl : Γ ⊢[PRAAx] fstT (fstT par) ≐ K_lift := (fst_pair _ _).fstE
  have eτ : Γ ⊢[PRAAx] sndT (fstT par) ≐ τ := (fst_pair _ _).sndE
  have ev : Γ ⊢[PRAAx] fstT (sndT par) ≐ v := (snd_pair _ _).fstE
  have ecpx : Γ ⊢[PRAAx] sndT (sndT par) ≐ cpx := (snd_pair _ _).sndE
  have ecp : Γ ⊢[PRAAx] fstT (sndT (sndT par)) ≐ cpar := ecpx.fstE
  have eM : Γ ⊢[PRAAx] fstT (sndT (sndT (fstT (sndT (sndT par))))) ≐ M_mesh := ecp.sndE.sndE.fstE
  exact congrMul
    (congrAp2 (prodF _) eM (congrPairT (.eqRefl ω_lift) (congrPairT eKl ecpx)))
    (Common.congrSg (congrAp2 (sumF _) eM
      (congrPairT (congrPairT (.eqRefl ω_lift) eKl) (congrPairT (congrPairT eτ ev) ecp))))

/--Conditional doubly-trimmed lift mass for a fixed cut configuration `ω_cut`. -/
def condLiftIncludedMass (W₀ : PTm 2) (K_lift τ v O lam δ M_mesh ω_cut x : PTm n) : PTm n :=
  let cpar := pairT (pairT O lam) (pairT δ (pairT M_mesh ω_cut))
  ap2 (sumF (condLiftIncludedBody W₀)) (pw K_lift M_mesh)
    (pairT (pairT K_lift τ) (pairT v (pairT cpar x)))

private def eqbFirstBody : PTm 2 :=
  eqb (var 0) (fstT (var 1))

private theorem eqbFirstBody_at (ℓ k_s z : PTm n) :
    Γ ⊢[PRAAx] inst2 eqbFirstBody ℓ (pairT k_s z) ≐ eqb ℓ k_s := by
  have hrw : inst2 eqbFirstBody ℓ (pairT k_s z) = eqb ℓ (fstT (pairT k_s z)) := by
    simp [eqbFirstBody, inst2]
  rw [hrw]
  exact Common.congrEqb (.eqRefl ℓ) (fst_pair k_s z)

/-- **Conditional Midpoint-Lift Expectation Identity & Lipschitz Enclosure**:
on any good cut configuration `ω_cut`, if the midpoint-lift weights sum to `W_tot` on every cell
`j < M_mesh` and `W₀` is `L_lip`-Lipschitz (`ad (W₀(u₁, x)) (W₀(u₂, x)) ≤ L_lip · ad u₁ u₂`), then:
1. `condLiftIncludedMass ≐ W_tot^{M_mesh ∸ 1} · W₀(mid_{i_⋆} + k_⋆ · B_per, x)`, and
2. `ad condLiftIncludedMass (W_tot^{M_mesh ∸ 1} · W₀(v, x)) ≤ W_tot^{M_mesh ∸ 1} · L_lip · (lam + 2 δ)`. -/
theorem conditional_midpoint_lift_expectation
    (W₀ : PTm 2) (O lam δ τ M_mesh K_lift W_tot L_lip ω_cut v x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M_mesh)
    (hK1 : Γ ⊢[PRAAx] le one K_lift)
    (hO : Γ ⊢[PRAAx] le δ O)
    (hmesh : Γ ⊢[PRAAx] lt (two * δ + two * (two * τ)) lam)
    (hv_lo : Γ ⊢[PRAAx] le (periodicCutAt O lam δ M_mesh ω_cut zero) v)
    (hv_hi : Γ ⊢[PRAAx] lt v (periodicCutAt O lam δ M_mesh ω_cut zero + K_lift * (M_mesh * lam)))
    (hgood : Γ ⊢[PRAAx]
      inst2 (oB periodicCutBad3) ω_cut
        (pairT (K_lift * M_mesh + one)
          (pairT (pairT O lam) (pairT (pairT δ (two * τ)) (pairT M_mesh v)))) ≐ zero)
    (hpart : let cpar := pairT (pairT O lam) (pairT δ (pairT M_mesh ω_cut))
      Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M_mesh) ⟶
        ap2 (sumF (coordOutcomeBody (midpointLiftWeight3 W₀))) (Syn.shift K_lift)
          (pairT (var 0) (Syn.shift (pairT cpar x))) ≐ Syn.shift W_tot))
    (hlip : Γ ⊢[PRAAx] .all (.all (
      le (ad (inst2 W₀ (var 1) (Syn.shift (Syn.shift x)))
             (inst2 W₀ (var 0) (Syn.shift (Syn.shift x))))
         (Syn.shift (Syn.shift L_lip) * ad (var 1) (var 0))))) :
    let B_per := M_mesh * lam
    let c₀ := periodicCutAt O lam δ M_mesh ω_cut zero
    let k_s := quo (monus v c₀) B_per
    let v₀ := c₀ + rem (monus v c₀) B_per
    let cpar := pairT (pairT O lam) (pairT δ (pairT M_mesh ω_cut))
    let i_s := seqCellIdx periodicCutBody M_mesh v₀ cpar
    let mid_v := periodicMidpoint O lam δ M_mesh ω_cut i_s + k_s * B_per
    let cmass := condLiftIncludedMass W₀ K_lift τ v O lam δ M_mesh ω_cut x
    Γ ⊢[PRAAx] (cmass ≐ pw W_tot (pred M_mesh) * inst2 W₀ mid_v x) ⋏
      le (ad cmass (pw W_tot (pred M_mesh) * inst2 W₀ v x))
         (pw W_tot (pred M_mesh) * L_lip * (lam + two * δ)) := by
  intro B_per c₀ k_s v₀ cpar i_s mid_v cmass
  -- Obtain `(i_s, k_s)` bounds and midpoint distance from `periodic_good_cut_unique_doubly_trimmed` (at `ω_lift = zero`):
  have huniq0 := periodic_good_cut_unique_doubly_trimmed O lam δ τ M_mesh K_lift ω_cut zero v
    hM1 hO hmesh hv_lo hv_hi hgood
  have hi_lt : Γ ⊢[PRAAx] lt i_s M_mesh := huniq0.andE₁
  have hk_lt : Γ ⊢[PRAAx] lt k_s K_lift := huniq0.andE₂.andE₁
  have hmid_dist : Γ ⊢[PRAAx] le (ad v mid_v) (lam + two * δ) := huniq0.andE₂.andE₂.andE₁
  -- Lift `midpointLiftWeight3 W₀` to ignore `k_s` in `⟨k_s, ⟨cpar, x⟩⟩`:
  let cpx := pairT cpar x
  let wK := liftWeightSpike3 (midpointLiftWeight3 W₀)
  let parK := pairT k_s cpx
  have hW_off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M_mesh) ⟶
      neg (var 0 ≐ Syn.shift i_s) ⟶
      (ap2 (sumF (coordOutcomeBody wK)) (Syn.shift K_lift) (pairT (var 0) (Syn.shift parK)) ≐ Syn.shift W_tot)) := by
    refine .allI (.impI (.impI ?_))
    let j := (var 0 : PTm (n + 1))
    let Δj : List (Fm PTm (n + 1)) :=
      neg (j ≐ Syn.shift i_s) :: lt j (Syn.shift M_mesh) :: Γ.map Fm.shift
    change Δj ⊢[PRAAx] _
    have hj_lt : Δj ⊢[PRAAx] lt j (Syn.shift M_mesh) := Prf.hyp1
    have hpj : Δj ⊢[PRAAx]
        ap2 (sumF (coordOutcomeBody (midpointLiftWeight3 W₀))) (Syn.shift K_lift)
          (pairT j (Syn.shift cpx)) ≐ Syn.shift W_tot :=
      (hpart.allOpen.wk.wk : Δj ⊢[PRAAx] _).impE hj_lt
    refine (.eqTrans ?_ hpj)
    refine sum_congr_bounded _ _ _ _ (Syn.shift K_lift) (.allI (.impI ?_))
    let ℓ := (var 0 : PTm (n + 1 + 1))
    let Δℓ : List (Fm PTm (n + 1 + 1)) := lt ℓ (Syn.shift (Syn.shift K_lift)) :: Δj.map Fm.shift
    change Δℓ ⊢[PRAAx] _
    have hparK_s : Syn.shift (Syn.shift parK) =
        pairT (Syn.shift (Syn.shift k_s)) (Syn.shift (Syn.shift cpx)) := by
      simp [parK, Syn.shift]
    simp only [shift_pairT, hparK_s]
    exact (coordOutcomeBody_at wK ℓ (Syn.shift j) _).eqTrans
      ((liftWeightSpike3_at (midpointLiftWeight3 W₀) (Syn.shift j) ℓ _ _).eqTrans
        (coordOutcomeBody_at (midpointLiftWeight3 W₀) ℓ (Syn.shift j) _).eqSymm)
  have hmarg := nonid_single_coord_marginal wK eqbFirstBody M_mesh K_lift W_tot i_s parK hK1 hi_lt hW_off
  -- Show `cmass ≐ ap2 (sumF (nonidSingleCoordWeightedBody wK eqbFirstBody)) (pw K_lift M_mesh) ...`:
  have hLHS : Γ ⊢[PRAAx] cmass ≐
      ap2 (sumF (nonidSingleCoordWeightedBody wK eqbFirstBody)) (pw K_lift M_mesh)
        (pairT (pairT i_s M_mesh) (pairT K_lift parK)) := by
    dsimp only [cmass, condLiftIncludedMass]
    refine sum_congr_bounded _ _ _ _ (pw K_lift M_mesh) (.allI (.impI ?_))
    let ωl := (var 0 : PTm (n + 1))
    let Δl : List (Fm PTm (n + 1)) := lt ωl (Syn.shift (pw K_lift M_mesh)) :: Γ.map Fm.shift
    change Δl ⊢[PRAAx] _
    have hM1' : Δl ⊢[PRAAx] le one (Syn.shift M_mesh) := by
      have hs := hM1.shift; simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
      exact (hs.wk : Δl ⊢[PRAAx] _)
    have hO' : Δl ⊢[PRAAx] le (Syn.shift δ) (Syn.shift O) := by
      have hs := hO.shift; simp only [Fm.shift, subst_le] at hs; exact (hs.wk : Δl ⊢[PRAAx] _)
    have hmesh' : Δl ⊢[PRAAx] lt (two * Syn.shift δ + two * (two * Syn.shift τ)) (Syn.shift lam) := by
      have hs := hmesh.shift
      simp only [Fm.shift, subst_lt, PTm.subst_add, PTm.subst_mul, two, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
      exact (hs.wk : Δl ⊢[PRAAx] _)
    have hcut0_s : Syn.shift (periodicCutAt O lam δ M_mesh ω_cut zero) =
        periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) zero := by
      simp [periodicCutAt, cutPos, dg, Syn.shift, two, one]
    have hv_lo' : Δl ⊢[PRAAx]
        le (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) zero)
          (Syn.shift v) := by
      have hs := hv_lo.shift; simp only [Fm.shift, subst_le, subst_succ_eq_shift] at hs
      have h1 : Δl ⊢[PRAAx] _ := hs.wk; rw [hcut0_s] at h1; exact h1
    have hv_hi' : Δl ⊢[PRAAx]
        lt (Syn.shift v)
          (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) zero +
            Syn.shift K_lift * (Syn.shift M_mesh * Syn.shift lam)) := by
      have hs := hv_hi.shift; simp only [Fm.shift, subst_lt, PTm.subst_add, PTm.subst_mul, subst_succ_eq_shift] at hs
      have h1 : Δl ⊢[PRAAx] _ := hs.wk; rw [hcut0_s] at h1; exact h1
    have hgood' : Δl ⊢[PRAAx]
        inst2 (oB periodicCutBad3) (Syn.shift ω_cut)
          (pairT (Syn.shift K_lift * Syn.shift M_mesh + one)
            (pairT (pairT (Syn.shift O) (Syn.shift lam))
              (pairT (pairT (Syn.shift δ) (two * Syn.shift τ)) (pairT (Syn.shift M_mesh) (Syn.shift v))))) ≐ zero := by
      have hs := hgood.shift
      have hoB_s := ProductPower.shift_inst2' (oB periodicCutBad3) ω_cut
        (pairT (K_lift * M_mesh + one) (pairT (pairT O lam) (pairT (pairT δ (two * τ)) (pairT M_mesh v))))
      simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_zero, subst_succ_eq_shift] at hs
      have h1 : Δl ⊢[PRAAx] _ := hs.wk
      rw [hoB_s] at h1
      have hp_s : Syn.shift (pairT (K_lift * M_mesh + one)
          (pairT (pairT O lam) (pairT (pairT δ (two * τ)) (pairT M_mesh v)))) =
          pairT (Syn.shift K_lift * Syn.shift M_mesh + one)
            (pairT (pairT (Syn.shift O) (Syn.shift lam))
              (pairT (pairT (Syn.shift δ) (two * Syn.shift τ)) (pairT (Syn.shift M_mesh) (Syn.shift v)))) := by
        simp [Syn.shift, two, one]
      rw [hp_s] at h1; exact h1
    have huniq := periodic_good_cut_unique_doubly_trimmed
      (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift τ)
      (Syn.shift M_mesh) (Syn.shift K_lift) (Syn.shift ω_cut) ωl (Syn.shift v)
      hM1' hO' hmesh' hv_lo' hv_hi' hgood'
    have hsg_eq := huniq.andE₂.andE₂.andE₂
    have hi_s_shift : Syn.shift i_s =
        seqCellIdx periodicCutBody (Syn.shift M_mesh)
          (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) zero +
            rem (monus (Syn.shift v)
              (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) zero))
              (Syn.shift M_mesh * Syn.shift lam))
          (pairT (pairT (Syn.shift O) (Syn.shift lam)) (pairT (Syn.shift δ) (pairT (Syn.shift M_mesh) (Syn.shift ω_cut)))) := by
      simp [i_s, seqCellIdx, Search.mu, v₀, c₀, B_per, cpar, periodicCutAt, cutPos, dg, Syn.shift, two, one]
    have hk_s_shift : Syn.shift k_s =
        quo (monus (Syn.shift v)
          (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift ω_cut) zero))
          (Syn.shift M_mesh * Syn.shift lam) := by
      simp [k_s, c₀, B_per, periodicCutAt, cutPos, dg, Syn.shift, two, one]
    rw [← hi_s_shift, ← hk_s_shift] at hsg_eq
    have hcpar_s : Syn.shift cpar =
        pairT (pairT (Syn.shift O) (Syn.shift lam)) (pairT (Syn.shift δ) (pairT (Syn.shift M_mesh) (Syn.shift ω_cut))) := by
      simp [cpar, Syn.shift]
    have hpar_L : Syn.shift (pairT (pairT K_lift τ) (pairT v (pairT cpar x))) =
        pairT (pairT (Syn.shift K_lift) (Syn.shift τ))
          (pairT (Syn.shift v) (pairT (Syn.shift cpar) (Syn.shift x))) := by
      simp [Syn.shift]
    have hpar_R : Syn.shift (pairT (pairT i_s M_mesh) (pairT K_lift parK)) =
        pairT (pairT (Syn.shift i_s) (Syn.shift M_mesh))
          (pairT (Syn.shift K_lift) (pairT (Syn.shift k_s) (pairT (Syn.shift cpar) (Syn.shift x)))) := by
      simp [parK, cpx, Syn.shift]
    rw [hpar_L, hpar_R]
    have eL : Δl ⊢[PRAAx]
        inst2 (condLiftIncludedBody W₀) ωl
          (pairT (pairT (Syn.shift K_lift) (Syn.shift τ))
            (pairT (Syn.shift v) (pairT (Syn.shift cpar) (Syn.shift x)))) ≐
        nonidWeight (midpointLiftWeight3 W₀) (Syn.shift M_mesh) ωl (Syn.shift K_lift)
          (pairT (Syn.shift cpar) (Syn.shift x)) *
        sg (ap2 (sumF liftedDoublyTrimmedCellBody) (Syn.shift M_mesh)
          (pairT (pairT ωl (Syn.shift K_lift)) (pairT (pairT (Syn.shift τ) (Syn.shift v)) (Syn.shift cpar)))) := by
      rw [hcpar_s]; exact condLiftIncludedBody_at W₀ ωl _ _ _ _ _ _ _ _ _
    have eR := nonidSingleCoordWeightedBody_at (Γ := Δl) wK eqbFirstBody ωl
      (Syn.shift i_s) (Syn.shift M_mesh) (Syn.shift K_lift)
      (pairT (Syn.shift k_s) (pairT (Syn.shift cpar) (Syn.shift x)))
    have eW : Δl ⊢[PRAAx]
        nonidWeight wK (Syn.shift M_mesh) ωl (Syn.shift K_lift)
          (pairT (Syn.shift k_s) (pairT (Syn.shift cpar) (Syn.shift x))) ≐
        nonidWeight (midpointLiftWeight3 W₀) (Syn.shift M_mesh) ωl (Syn.shift K_lift)
          (pairT (Syn.shift cpar) (Syn.shift x)) := by
      unfold nonidWeight
      refine prod_congr_bounded _ _ _ _ (Syn.shift M_mesh) (.allI (.impI ?_))
      let Δj : List (Fm PTm (n + 1 + 1)) := lt (var 0) (Syn.shift (Syn.shift M_mesh)) :: Δl.map Fm.shift
      change Δj ⊢[PRAAx] _
      simp only [shift_pairT]
      exact (nonidDigitBody_at wK (var 0) (Syn.shift ωl) (Syn.shift (Syn.shift K_lift)) _).eqTrans
        ((liftWeightSpike3_at (midpointLiftWeight3 W₀) (var 0) _ _ _).eqTrans
          (nonidDigitBody_at (midpointLiftWeight3 W₀) (var 0) (Syn.shift ωl) (Syn.shift (Syn.shift K_lift)) _).eqSymm)
    have eeqb := eqbFirstBody_at (Γ := Δl) (dg (Syn.shift K_lift) (Syn.shift i_s) ωl)
      (Syn.shift k_s) (pairT (Syn.shift cpar) (Syn.shift x))
    rw [← hcpar_s] at hsg_eq
    ipra_lc natEq eL +
      𝔞 (nonidWeight (midpointLiftWeight3 W₀) (Syn.shift M_mesh) ωl (Syn.shift K_lift)
          (pairT (Syn.shift cpar) (Syn.shift x))) * natEq hsg_eq -
      natEq eR -
      natEq eW * 𝔞 (inst2 eqbFirstBody (dg (Syn.shift K_lift) (Syn.shift i_s) ωl)
        (pairT (Syn.shift k_s) (pairT (Syn.shift cpar) (Syn.shift x)))) -
      𝔞 (nonidWeight (midpointLiftWeight3 W₀) (Syn.shift M_mesh) ωl (Syn.shift K_lift)
          (pairT (Syn.shift cpar) (Syn.shift x))) * natEq eeqb
  -- Evaluate the inner sum `ap2 (sumF (mulBody (coordOutcomeBody wK) (liftCoordObs2 eqbFirstBody))) K_lift (pairT i_s parK)` via `sum_point_spike` at `k_s < K_lift`:
  have hinner : Γ ⊢[PRAAx]
      ap2 (sumF (mulBody (coordOutcomeBody wK) (liftCoordObs2 eqbFirstBody))) K_lift (pairT i_s parK) ≐
      inst2 W₀ mid_v x := by
    have hsp := sum_point_spike (Γ := Γ) (mulBody (coordOutcomeBody wK) (liftCoordObs2 eqbFirstBody))
      K_lift k_s (pairT i_s parK) hk_lt (.allI (.impI (.impI ?_)))
    · refine hsp.eqTrans ?_
      rw [inst2_mulBody]
      have ew1 := coordOutcomeBody_at (Γ := Γ) wK k_s i_s parK
      have ew2 := liftWeightSpike3_at (Γ := Γ) (midpointLiftWeight3 W₀) i_s k_s k_s cpx
      have ew3 := midpointLiftWeight3_at (Γ := Γ) W₀ i_s k_s O lam δ M_mesh ω_cut x
      have eg1 := liftCoordObs2_at (Γ := Γ) eqbFirstBody k_s i_s parK
      have eg2 := eqbFirstBody_at (Γ := Γ) k_s k_s cpx
      have heq1 : Γ ⊢[PRAAx] eqb k_s k_s ≐ one := eqb_of_eq (.eqRefl k_s)
      dsimp only [mid_v, B_per]
      ipra_lc (natEq ew1 + natEq ew2 + natEq ew3) *
          𝔞 (inst2 (liftCoordObs2 eqbFirstBody) k_s (pairT i_s parK)) +
        𝔞 (inst2 W₀ (periodicMidpoint O lam δ M_mesh ω_cut i_s + k_s * (M_mesh * lam)) x) *
          (natEq eg1 + natEq eg2 + natEq heq1)
    · let ℓ := (var 0 : PTm (n + 1))
      let Δℓ : List (Fm PTm (n + 1)) :=
        neg (ℓ ≐ Syn.shift k_s) :: lt ℓ (Syn.shift K_lift) :: Γ.map Fm.shift
      change Δℓ ⊢[PRAAx] _
      have hparK_s : Syn.shift parK = pairT (Syn.shift k_s) (Syn.shift cpx) := by simp [parK, Syn.shift]
      simp only [shift_pairT, hparK_s, inst2_mulBody]
      have eg1 := liftCoordObs2_at (Γ := Δℓ) eqbFirstBody ℓ (Syn.shift i_s) (pairT (Syn.shift k_s) (Syn.shift cpx))
      have eg2 := eqbFirstBody_at (Γ := Δℓ) ℓ (Syn.shift k_s) (Syn.shift cpx)
      have heq0 := eqb_of_ne (Prf.hyp0 : Δℓ ⊢[PRAAx] neg (ℓ ≐ Syn.shift k_s))
      ipra_lc 𝔞 (inst2 (coordOutcomeBody wK) ℓ (pairT (Syn.shift i_s) (pairT (Syn.shift k_s) (Syn.shift cpx)))) *
        (natEq eg1 + natEq eg2 + natEq heq0)
  have hcmass_eq : Γ ⊢[PRAAx] cmass ≐ pw W_tot (pred M_mesh) * inst2 W₀ mid_v x := by
    ipra_lc natEq hLHS + natEq hmarg + 𝔞 (pw W_tot (pred M_mesh)) * natEq hinner
  -- Instantiate `hlip` at `mid_v` and `v`:
  have hlip_inst : Γ ⊢[PRAAx]
      le (ad (inst2 W₀ mid_v x) (inst2 W₀ v x)) (L_lip * ad mid_v v) := by
    have h1 := Prf.allE mid_v hlip
    simp only [Fm.subst_all] at h1
    have h2 := Prf.allE v h1
    have hsub : ∀ (u : PTm n),
        Syn.subst (Syn.inst v) (Syn.subst (Syn.up (Syn.inst mid_v)) (Syn.shift (Syn.shift u))) = u := by
      intro u
      have h0 : Syn.subst (Syn.up (Syn.inst mid_v)) (Syn.shift (Syn.shift u)) = Syn.shift u := by
        simp only [Syn.shift, Syn.subst_subst]; congr 1
      rw [h0]; exact Syn.subst_inst_shift v u
    simp only [subst_le, PTm.subst_mul, ad, PTm.subst_add, PTm.subst_monus] at h2
    have hw1 : Syn.subst (Syn.inst v) (Syn.subst (Syn.up (Syn.inst mid_v))
        (inst2 W₀ (var 1) (Syn.shift (Syn.shift x)))) = inst2 W₀ mid_v x := by
      simp only [inst2, Syn.subst_subst]; congr 1; funext j; fin_cases j
      · simp [Syn.up, Syn.inst_zero, Syn.subst_inst_shift]
      · dsimp; rw [← Syn.subst_subst]; exact hsub x
    have hw0 : Syn.subst (Syn.inst v) (Syn.subst (Syn.up (Syn.inst mid_v))
        (inst2 W₀ (var 0) (Syn.shift (Syn.shift x)))) = inst2 W₀ v x := by
      simp only [inst2, Syn.subst_subst]; congr 1; funext j; fin_cases j
      · simp [Syn.up, Syn.inst_zero]
      · dsimp; rw [← Syn.subst_subst]; exact hsub x
    have hv1 : Syn.subst (Syn.inst v) (Syn.subst (Syn.up (Syn.inst mid_v)) (var 1)) = mid_v := by
      simp [Syn.up, Syn.inst_zero, Syn.subst_inst_shift]
    have hv0 : Syn.subst (Syn.inst v) (Syn.subst (Syn.up (Syn.inst mid_v)) (var 0)) = v := by
      simp [Syn.up, Syn.inst_zero]
    rw [hw1, hw0, hsub L_lip, hv1, hv0] at h2
    exact h2
  have had_cmass : Γ ⊢[PRAAx]
      le (ad cmass (pw W_tot (pred M_mesh) * inst2 W₀ v x))
         (pw W_tot (pred M_mesh) * L_lip * (lam + two * δ)) := by
    have ead1 : Γ ⊢[PRAAx]
        ad cmass (pw W_tot (pred M_mesh) * inst2 W₀ v x) ≐
        pw W_tot (pred M_mesh) * ad (inst2 W₀ mid_v x) (inst2 W₀ v x) :=
      (congrAdd (congrMonus hcmass_eq (.eqRefl _)) (congrMonus (.eqRefl _) hcmass_eq)).eqTrans
        (ad_mul_left (pw W_tot (pred M_mesh)) (inst2 W₀ mid_v x) (inst2 W₀ v x))
    have esym := ad_symm (Γ := Γ) mid_v v
    have hmul_lip : Γ ⊢[PRAAx]
        le (ad (inst2 W₀ mid_v x) (inst2 W₀ v x)) (L_lip * (lam + two * δ)) := by
      have hmd := mul_le_mul_left L_lip hmid_dist
      ipra_le sl hlip_inst + sl hmd with 𝔞 L_lip * natEq esym
    have hscaled := mul_le_mul_left (pw W_tot (pred M_mesh)) hmul_lip
    ipra_le sl hscaled with -natEq ead1
  exact .andI hcmass_eq had_cmass

/-- Outer cut-space summand `jointDoublyTrimmedCutBody W₀` over
`0 = ω_cut`, `1 = ⟨⟨K_lift, τ⟩, ⟨v, ⟨⟨O, lam⟩, ⟨⟨δ, M_mesh⟩, x⟩⟩⟩⟩`. -/
def jointDoublyTrimmedCutBody (W₀ : PTm 2) : PTm 2 :=
  let kt := fstT (var 1)
  let rest := sndT (var 1)
  let v := fstT rest
  let omdx := sndT rest
  let ol := fstT omdx
  let dmx := sndT omdx
  let dm := fstT dmx
  let x := sndT dmx
  condLiftIncludedMass W₀ (fstT kt) (sndT kt) v (fstT ol) (sndT ol) (fstT dm) (sndT dm) (var 0) x

theorem jointDoublyTrimmedCutBody_at (W₀ : PTm 2) (ω_cut K_lift τ v O lam δ M_mesh x : PTm n) :
    let jpar := pairT (pairT K_lift τ)
      (pairT v (pairT (pairT O lam) (pairT (pairT δ M_mesh) x)))
    Γ ⊢[PRAAx] inst2 (jointDoublyTrimmedCutBody W₀) ω_cut jpar ≐
      condLiftIncludedMass W₀ K_lift τ v O lam δ M_mesh ω_cut x := by
  intro jpar
  have hrw : inst2 (jointDoublyTrimmedCutBody W₀) ω_cut jpar =
      let kt := fstT jpar
      let rest := sndT jpar
      let omdx := sndT rest
      let ol := fstT omdx
      let dmx := sndT omdx
      let dm := fstT dmx
      condLiftIncludedMass W₀ (fstT kt) (sndT kt) (fstT rest)
        (fstT ol) (sndT ol) (fstT dm) (sndT dm) ω_cut (sndT dmx) := by
    simp [jointDoublyTrimmedCutBody, condLiftIncludedMass, inst2]
  rw [hrw]
  have eKl : Γ ⊢[PRAAx] fstT (fstT jpar) ≐ K_lift := (fst_pair _ _).fstE
  have eτ : Γ ⊢[PRAAx] sndT (fstT jpar) ≐ τ := (fst_pair _ _).sndE
  have ev : Γ ⊢[PRAAx] fstT (sndT jpar) ≐ v := (snd_pair _ _).fstE
  have eomdx : Γ ⊢[PRAAx] sndT (sndT jpar) ≐ pairT (pairT O lam) (pairT (pairT δ M_mesh) x) :=
    (snd_pair _ _).sndE
  have eO : Γ ⊢[PRAAx] fstT (fstT (sndT (sndT jpar))) ≐ O := eomdx.fstE.fstE
  have elam : Γ ⊢[PRAAx] sndT (fstT (sndT (sndT jpar))) ≐ lam := eomdx.fstE.sndE
  have edmx : Γ ⊢[PRAAx] sndT (sndT (sndT jpar)) ≐ pairT (pairT δ M_mesh) x := eomdx.sndE
  have eδ : Γ ⊢[PRAAx] fstT (fstT (sndT (sndT (sndT jpar)))) ≐ δ := edmx.fstE.fstE
  have eM : Γ ⊢[PRAAx] sndT (fstT (sndT (sndT (sndT jpar)))) ≐ M_mesh := edmx.fstE.sndE
  have ex : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT jpar))) ≐ x := edmx.sndE
  exact congrAp2 (sumF (condLiftIncludedBody W₀)) (congrAp2 powF eM eKl)
    (congrPairT (congrPairT eKl eτ)
      (congrPairT ev (congrPairT
        (congrPairT (congrPairT eO elam) (congrPairT eδ (congrPairT eM (.eqRefl ω_cut)))) ex)))

/-- Total doubly-trimmed inclusion weight across the full `(2 δ + 1)^{M_mesh} × W_tot^{M_mesh}`
joint `(cut, lift)` probability space. -/
def jointDoublyTrimmedMass (W₀ : PTm 2) (K_lift τ v O lam δ M_mesh x : PTm n) : PTm n :=
  let D := two * δ + one
  let jpar := pairT (pairT K_lift τ)
    (pairT v (pairT (pairT O lam) (pairT (pairT δ M_mesh) x)))
  ap2 (sumF (jointDoublyTrimmedCutBody W₀)) (pw D M_mesh) jpar

private def constValBody : PTm 2 := var 1

private theorem constValBody_at (i val : PTm n) : inst2 constValBody i val = val := by
  simp [constValBody, inst2]

private def linErrBody : PTm 2 :=
  fstT (var 1) + fstT (sndT (var 1)) * Syn.subst ![var 0, sndT (sndT (var 1))] (UB constOne2 periodicCutBad3)

private theorem linErrBody_at (ω A B ubPar : PTm n) :
    Γ ⊢[PRAAx] inst2 linErrBody ω (pairT A (pairT B ubPar)) ≐
      A + B * inst2 (UB constOne2 periodicCutBad3) ω ubPar := by
  let p := pairT A (pairT B ubPar)
  have hub : Syn.subst ![ω, p]
      (Syn.subst ![var 0, sndT (sndT (var 1))] (UB constOne2 periodicCutBad3)) =
      inst2 (UB constOne2 periodicCutBad3) ω (sndT (sndT p)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 linErrBody ω p =
      fstT p + fstT (sndT p) * inst2 (UB constOne2 periodicCutBad3) ω (sndT (sndT p)) := by
    change Syn.subst ![ω, p] (fstT (var 1) + fstT (sndT (var 1)) *
      Syn.subst ![var 0, sndT (sndT (var 1))] (UB constOne2 periodicCutBad3)) = _
    rw [PTm.subst_add, PTm.subst_mul, subst_fstT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero, hub]
  rw [hrw]
  exact congrAdd (fst_pair _ _)
    (congrMul (snd_pair _ _).fstE (congrInst2 (UB constOne2 periodicCutBad3) (.eqRefl ω) (snd_pair _ _).sndE))

/-- **Unconditional Joint `(Cut, Lift)` Doubly-Trimmed Inclusion Expectation Enclosure**:
for `1 ≤ M_mesh`, `1 ≤ K_lift`, `δ ≤ O`, `2 δ + 4 τ < lam`, `O + δ ≤ v`,
`v + δ < O + K_lift · (M_mesh · lam)`, `W₀(v, x) ≤ W_tot`, partition-of-unity
`∑_{ℓ < K_lift} W₀(u + ℓ · (M_mesh · lam), x) ≐ W_tot` for all `u`, and `L_lip`-Lipschitz `W₀`,
with `D = 2 δ + 1` and `Ω_rem = D^{M_mesh ∸ 1} · W_tot^{M_mesh ∸ 1}` (so total space mass is
`D · W_tot · Ω_rem`):
`ad (jointDoublyTrimmedMass(v)) (D · Ω_rem · W₀(v, x))`
`≤ Ω_rem · ((4 τ + 1) · W_tot + D · L_lip · (lam + 2 δ))`. -/
theorem doubly_trimmed_inclusion_expectation_enclosure
    (W₀ : PTm 2) (O lam δ τ M_mesh K_lift W_tot L_lip v x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M_mesh)
    (hK1 : Γ ⊢[PRAAx] le one K_lift)
    (hO : Γ ⊢[PRAAx] le δ O)
    (hmesh : Γ ⊢[PRAAx] lt (two * δ + two * (two * τ)) lam)
    (hv_lo : Γ ⊢[PRAAx] le (O + δ) v)
    (hv_hi : Γ ⊢[PRAAx] lt (v + δ) (O + K_lift * (M_mesh * lam)))
    (hWv : Γ ⊢[PRAAx] le (inst2 W₀ v x) W_tot)
    (hpart_all : Γ ⊢[PRAAx] .all (
      ap2 (sumF (Syn.subst ![fstT (var 1) + var 0 * (fstT (sndT (var 1))), sndT (sndT (var 1))] W₀))
        (Syn.shift K_lift) (pairT (var 0) (pairT (Syn.shift (M_mesh * lam)) (Syn.shift x))) ≐
      Syn.shift W_tot))
    (hlip : Γ ⊢[PRAAx] .all (.all (
      le (ad (inst2 W₀ (var 1) (Syn.shift (Syn.shift x)))
             (inst2 W₀ (var 0) (Syn.shift (Syn.shift x))))
         (Syn.shift (Syn.shift L_lip) * ad (var 1) (var 0))))) :
    let D := two * δ + one
    let Ω_rem := pw D (pred M_mesh) * pw W_tot (pred M_mesh)
    Γ ⊢[PRAAx]
      le (ad (jointDoublyTrimmedMass W₀ K_lift τ v O lam δ M_mesh x)
             (D * Ω_rem * inst2 W₀ v x))
         (Ω_rem * ((two * (two * τ) + one) * W_tot + D * L_lip * (lam + two * δ))) := by
  intro D Ω_rem
  have hMs : Γ ⊢[PRAAx] M_mesh ≐ succ (pred M_mesh) := Common.pos_of_one_le hM1
  let jpar := pairT (pairT K_lift τ)
    (pairT v (pairT (pairT O lam) (pairT (pairT δ M_mesh) x)))
  let A_lip := pw W_tot (pred M_mesh) * L_lip * (lam + two * δ)
  let B_bad := pw W_tot M_mesh
  let gpar := pairT (pairT O lam) (pairT (pairT δ (two * τ)) (pairT M_mesh v))
  let ubPar := pairT (K_lift * M_mesh + one) gpar
  let targetPerCut := pw W_tot (pred M_mesh) * inst2 W₀ v x
  -- Pointwise over `ω_cut < pw D M_mesh`:
  -- `ad (condLift(ω_cut)) targetPerCut ≤ A_lip + B_bad * UB(ω_cut)`:
  have hsum_ad := ad_sum_le_bounded (Γ := Γ)
    (jointDoublyTrimmedCutBody W₀) constValBody linErrBody
    jpar targetPerCut (pairT A_lip (pairT B_bad ubPar)) (pw D M_mesh)
    (.allI (.impI ?_))
  · -- Evaluate constant and linear error sums on `pw D M_mesh`:
    have es_const : Γ ⊢[PRAAx]
        ap2 (sumF constValBody) (pw D M_mesh) targetPerCut ≐ D * Ω_rem * inst2 W₀ v x := by
      have e1 : Γ ⊢[PRAAx] ap2 (sumF constValBody) (pw D M_mesh) targetPerCut ≐
          pw D M_mesh * targetPerCut :=
        Probability.Variance.sum_const_of constValBody (pw D M_mesh) targetPerCut targetPerCut
          (.allI (.impI (by rw [constValBody_at]; exact .eqRefl _)))
      have epwD : Γ ⊢[PRAAx] pw D M_mesh ≐ pw D (pred M_mesh) * D :=
        (congrAp2 powF hMs (.eqRefl D)).eqTrans (pw_succ D (pred M_mesh))
      dsimp only [Ω_rem, targetPerCut] at e1 ⊢
      ipra_lc natEq e1 + 𝔞 (pw W_tot (pred M_mesh) * inst2 W₀ v x) * natEq epwD
    have es_err : Γ ⊢[PRAAx]
        le (ap2 (sumF linErrBody) (pw D M_mesh) (pairT A_lip (pairT B_bad ubPar)))
           (Ω_rem * ((two * (two * τ) + one) * W_tot + D * L_lip * (lam + two * δ))) := by
      -- Sum `linErrBody(ω) = A_lip + B_bad * UB(ω)` by `qfIndUpTo (pw D M_mesh)`:
      have hlin_sum : Γ ⊢[PRAAx]
          ap2 (sumF linErrBody) (pw D M_mesh) (pairT A_lip (pairT B_bad ubPar)) ≐
          pw D M_mesh * A_lip + B_bad * ap2 (sumF (UB constOne2 periodicCutBad3)) (pw D M_mesh) ubPar := by
        let Ql : Fm PTm (n + 1) :=
          ap2 (sumF linErrBody) (var 0) (Syn.shift (pairT A_lip (pairT B_bad ubPar))) ≐
          var 0 * Syn.shift A_lip +
            Syn.shift B_bad * ap2 (sumF (UB constOne2 periodicCutBad3)) (var 0) (Syn.shift ubPar)
        have ml : Γ ⊢[PRAAx] Ql.subst (Syn.inst (pw D M_mesh)) := by
          refine qfIndUpTo (pw D M_mesh) trivial ?_ ?_
          · simp only [Ql, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, subst_ap2, Syn.subst_var,
              Syn.inst_zero, Syn.subst_inst_shift]
            have e1 := sum_zero (Γ := Γ) linErrBody (pairT A_lip (pairT B_bad ubPar))
            have e2 := sum_zero (Γ := Γ) (UB constOne2 periodicCutBad3) ubPar
            ipra_lc natEq e1 - 𝔞 B_bad * natEq e2
          · simp only [Ql, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
              subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
            refine .impI ?_
            let k := (var 0 : PTm (n + 1))
            let Δ : List (Fm PTm (n + 1)) := lt k (Syn.shift (pw D M_mesh)) :: Ql :: Γ.map Fm.shift
            change Δ ⊢[PRAAx] _
            have ih : Δ ⊢[PRAAx] Ql := Prf.hyp1
            have es1 := sum_succ' (Γ := Δ) linErrBody k (Syn.shift (pairT A_lip (pairT B_bad ubPar)))
            have es2 := sum_succ' (Γ := Δ) (UB constOne2 periodicCutBad3) k (Syn.shift ubPar)
            have eat : Δ ⊢[PRAAx]
                inst2 linErrBody k (Syn.shift (pairT A_lip (pairT B_bad ubPar))) ≐
                Syn.shift A_lip + Syn.shift B_bad * inst2 (UB constOne2 periodicCutBad3) k (Syn.shift ubPar) := by
              simp only [shift_pairT]; exact linErrBody_at k _ _ _
            ipra_lc natEq es1 + natEq ih + natEq eat - 𝔞 (Syn.shift B_bad) * natEq es2
        simp only [Ql, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, subst_ap2, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift] at ml
        exact ml
      have hprox := (periodic_mesh_cut_proximity_bound O lam δ (two * τ) M_mesh (K_lift * M_mesh + one) v
        hM1 hO hmesh).andE₁
      have epwD : Γ ⊢[PRAAx] pw D M_mesh ≐ pw D (pred M_mesh) * D :=
        (congrAp2 powF hMs (.eqRefl D)).eqTrans (pw_succ D (pred M_mesh))
      have epwW : Γ ⊢[PRAAx] pw W_tot M_mesh ≐ pw W_tot (pred M_mesh) * W_tot :=
        (congrAp2 powF hMs (.eqRefl W_tot)).eqTrans (pw_succ W_tot (pred M_mesh))
      dsimp only [A_lip, B_bad, Ω_rem] at hlin_sum ⊢
      ipra_le (𝔞 (pw W_tot (pred M_mesh)) * 𝔞 W_tot) * sl hprox with
        -natEq hlin_sum -
        natEq epwD * (𝔞 (pw W_tot (pred M_mesh)) * 𝔞 L_lip * (𝔞 lam + 2 * 𝔞 δ)) -
        natEq epwW * 𝔞 (ap2 (sumF (UB constOne2 periodicCutBad3)) (pw D M_mesh) ubPar)
    have ead_congr : Γ ⊢[PRAAx]
        ad (ap2 (sumF (jointDoublyTrimmedCutBody W₀)) (pw D M_mesh) jpar)
           (ap2 (sumF constValBody) (pw D M_mesh) targetPerCut) ≐
        ad (jointDoublyTrimmedMass W₀ K_lift τ v O lam δ M_mesh x)
           (D * Ω_rem * inst2 W₀ v x) :=
      congrAdd (congrMonus (.eqRefl _) es_const) (congrMonus es_const (.eqRefl _))
    exact le_trans (le_congr ead_congr (.eqRefl _) hsum_ad) es_err
  · -- Proof of the pointwise bound at `ω_cut`:
    let ωc := (var 0 : PTm (n + 1))
    let Δc : List (Fm PTm (n + 1)) := lt ωc (Syn.shift (pw D M_mesh)) :: Γ.map Fm.shift
    change Δc ⊢[PRAAx] _
    rw [constValBody_at]
    have hjpar_s : Syn.shift jpar =
        pairT (pairT (Syn.shift K_lift) (Syn.shift τ))
          (pairT (Syn.shift v)
            (pairT (pairT (Syn.shift O) (Syn.shift lam))
              (pairT (pairT (Syn.shift δ) (Syn.shift M_mesh)) (Syn.shift x)))) := by
      simp [jpar, Syn.shift]
    have eJ : Δc ⊢[PRAAx] inst2 (jointDoublyTrimmedCutBody W₀) ωc (Syn.shift jpar) ≐
        condLiftIncludedMass W₀ (Syn.shift K_lift) (Syn.shift τ) (Syn.shift v)
          (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) ωc (Syn.shift x) := by
      rw [hjpar_s]; exact jointDoublyTrimmedCutBody_at W₀ ωc _ _ _ _ _ _ _ _
    have elin : Δc ⊢[PRAAx]
        inst2 linErrBody ωc (Syn.shift (pairT A_lip (pairT B_bad ubPar))) ≐
        Syn.shift A_lip + Syn.shift B_bad * inst2 (UB constOne2 periodicCutBad3) ωc (Syn.shift ubPar) := by
      simp only [shift_pairT]; exact linErrBody_at ωc _ _ _
    -- Partition-of-unity on `midpointLiftWeight3 W₀` at `ωc`:
    let cpar_c := pairT (pairT (Syn.shift O) (Syn.shift lam))
      (pairT (Syn.shift δ) (pairT (Syn.shift M_mesh) ωc))
    have hpart_c : Δc ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift M_mesh)) ⟶
        ap2 (sumF (coordOutcomeBody (midpointLiftWeight3 W₀))) (Syn.shift (Syn.shift K_lift))
          (pairT (var 0) (Syn.shift (pairT cpar_c (Syn.shift x)))) ≐
        Syn.shift (Syn.shift W_tot)) := by
      refine .allI (.impI ?_)
      let j := (var 0 : PTm (n + 1 + 1))
      let Δj : List (Fm PTm (n + 1 + 1)) := lt j (Syn.shift (Syn.shift M_mesh)) :: Δc.map Fm.shift
      change Δj ⊢[PRAAx] _
      let mid_j := periodicMidpoint (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam))
        (Syn.shift (Syn.shift δ)) (Syn.shift (Syn.shift M_mesh)) (Syn.shift ωc) j
      -- Shift `hpart_all` twice into `Δj` and instantiate at `mid_j`:
      have hpa2 : Δj ⊢[PRAAx] _ := (hpart_all.shift.wk.shift.wk : Δj ⊢[PRAAx] _)
      simp only [Fm.shift, Fm.subst_all] at hpa2
      have hp_inst := Prf.allE mid_j hpa2
      let shiftBody : PTm 2 := Syn.subst ![fstT (var 1) + var 0 * (fstT (sndT (var 1))), sndT (sndT (var 1))] W₀
      have hsub2 : ∀ (u : PTm n),
          Syn.subst (Syn.inst mid_j)
            (Syn.subst (Syn.up (fun i => var i.succ))
              (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.shift u))) =
          Syn.shift (Syn.shift u) := by
        intro u
        simp only [Syn.shift, Syn.subst_subst]
        congr 1
      simp only [Fm.subst_eq, subst_ap2, subst_pairT, Syn.subst_var, Syn.inst_zero] at hp_inst
      have hK_eq : Syn.subst (Syn.inst mid_j)
          (Syn.subst (Syn.up (fun i => var i.succ))
            (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.shift K_lift))) =
          Syn.shift (Syn.shift K_lift) := hsub2 K_lift
      have hB_eq : Syn.subst (Syn.inst mid_j)
          (Syn.subst (Syn.up (fun i => var i.succ))
            (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.shift (M_mesh * lam)))) =
          Syn.shift (Syn.shift M_mesh) * Syn.shift (Syn.shift lam) := by
        rw [hsub2 (M_mesh * lam)]; simp [Syn.shift]
      have hx_eq : Syn.subst (Syn.inst mid_j)
          (Syn.subst (Syn.up (fun i => var i.succ))
            (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.shift x))) =
          Syn.shift (Syn.shift x) := hsub2 x
      have hW_eq : Syn.subst (Syn.inst mid_j)
          (Syn.subst (Syn.up (fun i => var i.succ))
            (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.shift W_tot))) =
          Syn.shift (Syn.shift W_tot) := hsub2 W_tot
      have hmid_inst : Syn.subst (Syn.inst mid_j)
          (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.up (fun i => var i.succ) 0)) = mid_j := rfl
      rw [hK_eq, hB_eq, hx_eq, hW_eq, hmid_inst] at hp_inst
      refine (.eqTrans ?_ hp_inst)
      refine sum_congr_bounded _ _ _ _ (Syn.shift (Syn.shift K_lift)) (.allI (.impI ?_))
      let ℓ := (var 0 : PTm (n + 1 + 1 + 1))
      let Δℓ : List (Fm PTm (n + 1 + 1 + 1)) :=
        lt ℓ (Syn.shift (Syn.shift (Syn.shift K_lift))) :: Δj.map Fm.shift
      change Δℓ ⊢[PRAAx] _
      have hcpar_s2 : Syn.shift (Syn.shift (pairT cpar_c (Syn.shift x))) =
          pairT (pairT (pairT (Syn.shift (Syn.shift (Syn.shift O))) (Syn.shift (Syn.shift (Syn.shift lam))))
            (pairT (Syn.shift (Syn.shift (Syn.shift δ)))
              (pairT (Syn.shift (Syn.shift (Syn.shift M_mesh))) (Syn.shift (Syn.shift ωc)))))
            (Syn.shift (Syn.shift (Syn.shift x))) := by
        simp [cpar_c, Syn.shift]
      simp only [shift_pairT]
      have eL1 : Δℓ ⊢[PRAAx]
          inst2 (coordOutcomeBody (midpointLiftWeight3 W₀)) ℓ
            (pairT (Syn.shift j) (Syn.shift (Syn.shift (pairT cpar_c (Syn.shift x))))) ≐
          inst2 W₀ (Syn.shift mid_j + ℓ * (Syn.shift (Syn.shift (Syn.shift M_mesh)) * Syn.shift (Syn.shift (Syn.shift lam))))
            (Syn.shift (Syn.shift (Syn.shift x))) := by
        rw [hcpar_s2]
        have hmid_s : Syn.shift mid_j =
            periodicMidpoint (Syn.shift (Syn.shift (Syn.shift O))) (Syn.shift (Syn.shift (Syn.shift lam)))
              (Syn.shift (Syn.shift (Syn.shift δ))) (Syn.shift (Syn.shift (Syn.shift M_mesh)))
              (Syn.shift (Syn.shift ωc)) (Syn.shift j) := by
          simp [mid_j, periodicMidpoint, periodicCutAt, cutPos, dg, Syn.shift, two, one]
        rw [hmid_s]
        exact (coordOutcomeBody_at (midpointLiftWeight3 W₀) ℓ (Syn.shift j) _).eqTrans
          (midpointLiftWeight3_at W₀ (Syn.shift j) ℓ _ _ _ _ _ _)
      simp only [shift_pairT] at eL1
      have hms_goal : Syn.shift (Syn.shift (Syn.shift M_mesh) * Syn.shift (Syn.shift lam)) =
          Syn.shift (Syn.shift (Syn.shift M_mesh)) * Syn.shift (Syn.shift (Syn.shift lam)) := by
        simp [Syn.shift]
      have eR1 : Δℓ ⊢[PRAAx]
          inst2 shiftBody ℓ
            (pairT (Syn.shift mid_j)
              (pairT (Syn.shift (Syn.shift (Syn.shift M_mesh) * Syn.shift (Syn.shift lam)))
                (Syn.shift (Syn.shift (Syn.shift x))))) ≐
          inst2 W₀ (Syn.shift mid_j + ℓ * (Syn.shift (Syn.shift (Syn.shift M_mesh)) * Syn.shift (Syn.shift (Syn.shift lam))))
            (Syn.shift (Syn.shift (Syn.shift x))) := by
        let pR := pairT (Syn.shift mid_j)
          (pairT (Syn.shift (Syn.shift (Syn.shift M_mesh) * Syn.shift (Syn.shift lam)))
            (Syn.shift (Syn.shift (Syn.shift x))))
        have hrw : inst2 shiftBody ℓ pR =
            inst2 W₀ (fstT pR + ℓ * fstT (sndT pR)) (sndT (sndT pR)) := by
          simp only [shiftBody, inst2, Syn.subst_subst]
          congr 1; funext k; fin_cases k <;> simp
        rw [hrw]
        have e1 : Δℓ ⊢[PRAAx] fstT pR ≐ Syn.shift mid_j := fst_pair _ _
        have e2 : Δℓ ⊢[PRAAx] fstT (sndT pR) ≐
            Syn.shift (Syn.shift (Syn.shift M_mesh)) * Syn.shift (Syn.shift (Syn.shift lam)) := by
          have e20 : Δℓ ⊢[PRAAx] fstT (sndT pR) ≐
              Syn.shift (Syn.shift (Syn.shift M_mesh) * Syn.shift (Syn.shift lam)) := (snd_pair _ _).fstE
          rw [hms_goal] at e20; exact e20
        have e3 : Δℓ ⊢[PRAAx] sndT (sndT pR) ≐ Syn.shift (Syn.shift (Syn.shift x)) :=
          (snd_pair _ _).sndE
        exact congrInst2 W₀ (congrAdd e1 (congrMul (.eqRefl ℓ) e2)) e3
      exact eL1.eqTrans eR1.eqSymm
    -- Split on whether `oB periodicCutBad3` at `ωc` is `0` (good cut) or `succ _` (bad cut):
    have hub_s : Syn.shift ubPar =
        pairT (Syn.shift K_lift * Syn.shift M_mesh + one)
          (pairT (pairT (Syn.shift O) (Syn.shift lam))
            (pairT (pairT (Syn.shift δ) (two * Syn.shift τ)) (pairT (Syn.shift M_mesh) (Syn.shift v)))) := by
      simp [ubPar, gpar, Syn.shift, two, one]
    have eUB_c : Δc ⊢[PRAAx]
        inst2 (UB constOne2 periodicCutBad3) ωc (Syn.shift ubPar) ≐
        sg (inst2 (oB periodicCutBad3) ωc (Syn.shift ubPar)) := by
      rw [UnionUtility.inst2_UB, inst2_constOne2]
      exact one_mul _
    ipra_cases (zero_or_succ (inst2 (oB periodicCutBad3) ωc (Syn.shift ubPar))) as [hgood_c, hbad_c]
      with [eJ, elin, hpart_c, eUB_c]
    · -- Good cut configuration `ωc`: apply `conditional_midpoint_lift_expectation`!
      let Δg : List (Fm PTm (n + 1)) :=
        (inst2 (oB periodicCutBad3) ωc (Syn.shift ubPar) ≐ zero) :: Δc
      change Δg ⊢[PRAAx] _
      have hM1' : Δg ⊢[PRAAx] le one (Syn.shift M_mesh) := by
        have hs := hM1.shift; simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
        exact (hs.wk.wk : Δg ⊢[PRAAx] _)
      have hK1' : Δg ⊢[PRAAx] le one (Syn.shift K_lift) := by
        have hs := hK1.shift; simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
        exact (hs.wk.wk : Δg ⊢[PRAAx] _)
      have hO' : Δg ⊢[PRAAx] le (Syn.shift δ) (Syn.shift O) := by
        have hs := hO.shift; simp only [Fm.shift, subst_le] at hs; exact (hs.wk.wk : Δg ⊢[PRAAx] _)
      have hmesh' : Δg ⊢[PRAAx] lt (two * Syn.shift δ + two * (two * Syn.shift τ)) (Syn.shift lam) := by
        have hs := hmesh.shift
        simp only [Fm.shift, subst_lt, PTm.subst_add, PTm.subst_mul, two, one,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
        exact (hs.wk.wk : Δg ⊢[PRAAx] _)
      -- Deduce `periodicCutAt ... zero ≤ Syn.shift v < periodicCutAt ... zero + K_lift * B_per` from `O + δ ≤ v` and `v + δ < O + K_lift * B_per`:
      let D1 := two * Syn.shift δ + one
      have hD1s : Δg ⊢[PRAAx] D1 ≐ succ (two * Syn.shift δ) := by dsimp only [D1]; ipra_ring
      have hD1s' : Δg ⊢[PRAAx] D1 ≐ succ (pred D1) :=
        Common.pos_of_one_le (by dsimp only [D1]; exact le_add_left one _)
      have hu0_le : Δg ⊢[PRAAx] le (dg D1 (rem zero (Syn.shift M_mesh)) ωc) (two * Syn.shift δ) :=
        Order.le_of_lt_succ (lt_congr (.eqRefl _) hD1s (ProductPower.rem_lt'' hD1s' _))
      have ec0_add := cutPos_add_delta (Γ := Δg) (lam := Syn.shift lam) (m := zero)
        (u := dg D1 (rem zero (Syn.shift M_mesh)) ωc) hO'
      have hv_lo_c : Δg ⊢[PRAAx]
          le (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) ωc zero)
            (Syn.shift v) := by
        have hs := hv_lo.shift; simp only [Fm.shift, subst_le, PTm.subst_add] at hs
        have h1 : Δg ⊢[PRAAx] le (Syn.shift O + Syn.shift δ) (Syn.shift v) := hs.wk.wk
        unfold periodicCutAt
        ipra_le sl h1 + sl hu0_le with natEq ec0_add
      have hv_hi_c : Δg ⊢[PRAAx]
          lt (Syn.shift v)
            (periodicCutAt (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) ωc zero +
              Syn.shift K_lift * (Syn.shift M_mesh * Syn.shift lam)) := by
        have hs := hv_hi.shift; simp only [Fm.shift, subst_lt, PTm.subst_add, PTm.subst_mul] at hs
        have h1 : Δg ⊢[PRAAx]
            lt (Syn.shift v + Syn.shift δ)
              (Syn.shift O + Syn.shift K_lift * (Syn.shift M_mesh * Syn.shift lam)) := hs.wk.wk
        unfold periodicCutAt
        ipra_le sl h1 + 𝔞 (dg D1 (rem zero (Syn.shift M_mesh)) ωc) with -natEq ec0_add
      have hgood_c' : Δg ⊢[PRAAx]
          inst2 (oB periodicCutBad3) ωc
            (pairT (Syn.shift K_lift * Syn.shift M_mesh + one)
              (pairT (pairT (Syn.shift O) (Syn.shift lam))
                (pairT (pairT (Syn.shift δ) (two * Syn.shift τ)) (pairT (Syn.shift M_mesh) (Syn.shift v))))) ≐ zero := by
        rw [← hub_s]; exact hgood_c
      -- Shift `hlip` once into `Δg`:
      have hlip_c : Δg ⊢[PRAAx] .all (.all (
          le (ad (inst2 W₀ (var 1) (Syn.shift (Syn.shift (Syn.shift x))))
                 (inst2 W₀ (var 0) (Syn.shift (Syn.shift (Syn.shift x)))))
             (Syn.shift (Syn.shift (Syn.shift L_lip)) * ad (var 1) (var 0)))) := by
        let σ0 : Fin n → PTm (n + 1) := fun i => var i.succ
        have hs : (Γ.map Fm.shift) ⊢[PRAAx] (Fm.all (Fm.all (
          le (ad (inst2 W₀ (var 1) (Syn.shift (Syn.shift x)))
                 (inst2 W₀ (var 0) (Syn.shift (Syn.shift x))))
             (Syn.shift (Syn.shift L_lip) * ad (var 1) (var 0))))).subst σ0 := hlip.shift
        simp only [Fm.subst_all, subst_le, PTm.subst_mul, ad, PTm.subst_add, PTm.subst_monus] at hs
        have hW1 : Syn.subst (Syn.up (Syn.up σ0)) (inst2 W₀ (var 1) (Syn.shift (Syn.shift x))) =
            inst2 W₀ (var 1) (Syn.shift (Syn.shift (Syn.shift x))) := by
          simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k
          · rfl
          · simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
        have hW0 : Syn.subst (Syn.up (Syn.up σ0)) (inst2 W₀ (var 0) (Syn.shift (Syn.shift x))) =
            inst2 W₀ (var 0) (Syn.shift (Syn.shift (Syn.shift x))) := by
          simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k
          · rfl
          · simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
        have hL_eq : Syn.subst (Syn.up (Syn.up σ0)) (Syn.shift (Syn.shift L_lip)) =
            Syn.shift (Syn.shift (Syn.shift L_lip)) := by
          simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
        have hv1 : Syn.subst (Syn.up (Syn.up σ0)) (var 1) = (var 1 : PTm (n + 1 + 1 + 1)) := rfl
        have hv0 : Syn.subst (Syn.up (Syn.up σ0)) (var 0) = (var 0 : PTm (n + 1 + 1 + 1)) := rfl
        rw [hW1, hW0, hL_eq, hv1, hv0] at hs
        exact (hs.wk.wk : Δg ⊢[PRAAx] _)
      have hcond := (conditional_midpoint_lift_expectation W₀
        (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift τ)
        (Syn.shift M_mesh) (Syn.shift K_lift) (Syn.shift W_tot) (Syn.shift L_lip)
        ωc (Syn.shift v) (Syn.shift x)
        hM1' hK1' hO' hmesh' hv_lo_c hv_hi_c hgood_c' hpart_c hlip_c).andE₂
      have htp_s : Syn.shift targetPerCut =
          pw (Syn.shift W_tot) (pred (Syn.shift M_mesh)) * inst2 W₀ (Syn.shift v) (Syn.shift x) := by
        have hwv := ProductPower.shift_inst2' W₀ v x
        simp only [targetPerCut, PTm.subst_mul, subst_ap2, PTm.subst_pred, pw, Syn.shift] at hwv ⊢
        exact congrArg (pw (Syn.shift W_tot) (pred (Syn.shift M_mesh)) * ·) hwv
      have hAl_s : Syn.shift A_lip =
          pw (Syn.shift W_tot) (pred (Syn.shift M_mesh)) * Syn.shift L_lip *
            (Syn.shift lam + two * Syn.shift δ) := by
        simp [A_lip, pw, Syn.shift, two, one]
      have ead_J : Δg ⊢[PRAAx]
          ad (inst2 (jointDoublyTrimmedCutBody W₀) ωc (Syn.shift jpar)) (Syn.shift targetPerCut) ≐
          ad (condLiftIncludedMass W₀ (Syn.shift K_lift) (Syn.shift τ) (Syn.shift v)
                (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) ωc (Syn.shift x))
             (pw (Syn.shift W_tot) (pred (Syn.shift M_mesh)) * inst2 W₀ (Syn.shift v) (Syn.shift x)) := by
        rw [htp_s]
        exact congrAdd (congrMonus eJ (.eqRefl _)) (congrMonus (.eqRefl _) eJ)
      have eUB0 : Δg ⊢[PRAAx] inst2 (UB constOne2 periodicCutBad3) ωc (Syn.shift ubPar) ≐ zero :=
        eUB_c.eqTrans ((Common.congrSg hgood_c).eqTrans sg_zero)
      rw [← hAl_s] at hcond
      ipra_le sl hcond with
        -natEq ead_J + natEq elin + 𝔞 (Syn.shift B_bad) * natEq eUB0
    · -- Bad cut configuration `ωc`: `UB = 1`, both `condLiftIncludedMass` and `targetPerCut` are `≤ W_tot^{M_mesh}`!
      let Δb : List (Fm PTm (n + 1)) :=
        (inst2 (oB periodicCutBad3) ωc (Syn.shift ubPar) ≐
          succ (pred (inst2 (oB periodicCutBad3) ωc (Syn.shift ubPar)))) :: Δc
      change Δb ⊢[PRAAx] _
      have eUB1 : Δb ⊢[PRAAx] inst2 (UB constOne2 periodicCutBad3) ωc (Syn.shift ubPar) ≐ one :=
        eUB_c.eqTrans ((Common.congrSg hbad_c).eqTrans (sg_succ _))
      have hK1' : Δb ⊢[PRAAx] le one (Syn.shift K_lift) := by
        have hs := hK1.shift; simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
        exact (hs.wk.wk : Δb ⊢[PRAAx] _)
      have hMs' : Δb ⊢[PRAAx] Syn.shift M_mesh ≐ succ (pred (Syn.shift M_mesh)) := by
        have hs := hMs.shift; simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_succ, PTm.subst_pred] at hs
        exact (hs.wk.wk : Δb ⊢[PRAAx] _)
      -- `condLiftIncludedMass ≤ ∑_{ωl} nonidWeight ≐ nonidTotalMass ≐ W_tot^{M_mesh}`:
      have hcmass_le : Δb ⊢[PRAAx]
          le (condLiftIncludedMass W₀ (Syn.shift K_lift) (Syn.shift τ) (Syn.shift v)
                (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift M_mesh) ωc (Syn.shift x))
             (Syn.shift B_bad) := by
        unfold condLiftIncludedMass
        have hle_wt : Δb ⊢[PRAAx]
            le (ap2 (sumF (condLiftIncludedBody W₀)) (pw (Syn.shift K_lift) (Syn.shift M_mesh))
                  (pairT (pairT (Syn.shift K_lift) (Syn.shift τ))
                    (pairT (Syn.shift v) (pairT cpar_c (Syn.shift x)))))
               (ap2 (sumF (nonidWeightBody (midpointLiftWeight3 W₀)))
                  (pw (Syn.shift K_lift) (Syn.shift M_mesh))
                  (pairT (Syn.shift M_mesh) (pairT (Syn.shift K_lift) (pairT cpar_c (Syn.shift x))))) := by
          refine sum_le_params _ _ _ _ (pw (Syn.shift K_lift) (Syn.shift M_mesh)) (.allI (.impI ?_))
          let ωl := (var 0 : PTm (n + 1 + 1))
          let Δl : List (Fm PTm (n + 1 + 1)) :=
            lt ωl (Syn.shift (pw (Syn.shift K_lift) (Syn.shift M_mesh))) :: Δb.map Fm.shift
          change Δl ⊢[PRAAx] _
          have hcpar_cs : Syn.shift cpar_c =
              pairT (pairT (Syn.shift (Syn.shift O)) (Syn.shift (Syn.shift lam)))
                (pairT (Syn.shift (Syn.shift δ)) (pairT (Syn.shift (Syn.shift M_mesh)) (Syn.shift ωc))) := by
            simp [cpar_c, Syn.shift]
          simp only [shift_pairT]
          have e1 : Δl ⊢[PRAAx]
              inst2 (condLiftIncludedBody W₀) ωl
                (pairT (pairT (Syn.shift (Syn.shift K_lift)) (Syn.shift (Syn.shift τ)))
                  (pairT (Syn.shift (Syn.shift v)) (pairT (Syn.shift cpar_c) (Syn.shift (Syn.shift x))))) ≐
              nonidWeight (midpointLiftWeight3 W₀) (Syn.shift (Syn.shift M_mesh)) ωl
                (Syn.shift (Syn.shift K_lift)) (pairT (Syn.shift cpar_c) (Syn.shift (Syn.shift x))) *
              sg (ap2 (sumF liftedDoublyTrimmedCellBody) (Syn.shift (Syn.shift M_mesh))
                (pairT (pairT ωl (Syn.shift (Syn.shift K_lift)))
                  (pairT (pairT (Syn.shift (Syn.shift τ)) (Syn.shift (Syn.shift v))) (Syn.shift cpar_c)))) := by
            rw [hcpar_cs]; exact condLiftIncludedBody_at W₀ ωl _ _ _ _ _ _ _ _ _
          have e2 := nonidWeightBody_at (Γ := Δl) (midpointLiftWeight3 W₀) ωl
            (Syn.shift (Syn.shift M_mesh)) (Syn.shift (Syn.shift K_lift))
            (pairT (Syn.shift cpar_c) (Syn.shift (Syn.shift x)))
          have hsg_le1 := Common.monus_le_self (Γ := Δl) one
            (monus one (ap2 (sumF liftedDoublyTrimmedCellBody) (Syn.shift (Syn.shift M_mesh))
              (pairT (pairT ωl (Syn.shift (Syn.shift K_lift)))
                (pairT (pairT (Syn.shift (Syn.shift τ)) (Syn.shift (Syn.shift v))) (Syn.shift cpar_c)))))
          unfold sg at e1
          ipra_le 𝔞 (nonidWeight (midpointLiftWeight3 W₀) (Syn.shift (Syn.shift M_mesh)) ωl
              (Syn.shift (Syn.shift K_lift)) (pairT (Syn.shift cpar_c) (Syn.shift (Syn.shift x)))) *
            sl hsg_le1 with -natEq e1 + natEq e2
        have etot := nonid_product_total (Γ := Δb) (midpointLiftWeight3 W₀)
          (Syn.shift M_mesh) (Syn.shift K_lift) (pairT cpar_c (Syn.shift x)) hK1'
        have eprodW : Δb ⊢[PRAAx]
            nonidTotalMass (midpointLiftWeight3 W₀) (Syn.shift M_mesh) (Syn.shift K_lift)
              (pairT cpar_c (Syn.shift x)) ≐
            pw (Syn.shift W_tot) (Syn.shift M_mesh) := by
          unfold nonidTotalMass
          refine prod_const_of (coordSumBody (midpointLiftWeight3 W₀)) (Syn.shift M_mesh)
            (Syn.shift W_tot) _ (.allI (.impI ?_))
          let j := (var 0 : PTm (n + 1 + 1))
          let Δj : List (Fm PTm (n + 1 + 1)) := lt j (Syn.shift (Syn.shift M_mesh)) :: Δb.map Fm.shift
          change Δj ⊢[PRAAx] _
          simp only [shift_pairT]
          have hpj := (hpart_c.allOpen.wk : Δj ⊢[PRAAx] _).impE Prf.hyp0
          simp only [shift_pairT] at hpj
          exact (coordSumBody_at (midpointLiftWeight3 W₀) j _ _).eqTrans hpj
        have hBb_s : Syn.shift B_bad = pw (Syn.shift W_tot) (Syn.shift M_mesh) := by
          simp [B_bad, pw, Syn.shift]
        rw [hBb_s]
        exact le_congr (.eqRefl _) (etot.eqTrans eprodW) hle_wt
      have htarg_le : Δb ⊢[PRAAx] le (Syn.shift targetPerCut) (Syn.shift B_bad) := by
        have hs := hWv.shift
        have hwv := ProductPower.shift_inst2' W₀ v x
        simp only [Fm.shift, subst_le] at hs
        have h1 : Δb ⊢[PRAAx] le (Syn.shift (inst2 W₀ v x)) (Syn.shift W_tot) := hs.wk.wk
        rw [hwv] at h1
        have htp_s : Syn.shift targetPerCut =
            pw (Syn.shift W_tot) (pred (Syn.shift M_mesh)) * inst2 W₀ (Syn.shift v) (Syn.shift x) := by
          simp only [targetPerCut, PTm.subst_mul, subst_ap2, PTm.subst_pred, pw, Syn.shift]
          exact congrArg (pw (Syn.shift W_tot) (pred (Syn.shift M_mesh)) * ·) hwv
        have hBb_s : Syn.shift B_bad = pw (Syn.shift W_tot) (Syn.shift M_mesh) := by
          simp [B_bad, pw, Syn.shift]
        have epwW : Δb ⊢[PRAAx]
            pw (Syn.shift W_tot) (Syn.shift M_mesh) ≐
            pw (Syn.shift W_tot) (pred (Syn.shift M_mesh)) * Syn.shift W_tot :=
          (congrAp2 powF hMs' (.eqRefl _)).eqTrans (pw_succ _ _)
        rw [htp_s, hBb_s]
        exact le_congr (.eqRefl _) epwW.eqSymm
          (mul_le_mul_left (pw (Syn.shift W_tot) (pred (Syn.shift M_mesh))) h1)
      have had_bd := ad_le_of_bounds (le_congr eJ.eqSymm (.eqRefl _) hcmass_le) htarg_le
      ipra_le sl had_bd + 𝔞 (Syn.shift A_lip) with
        natEq elin + 𝔞 (Syn.shift B_bad) * natEq eUB1

/-- Prime-indexed joint doubly-trimmed summand `weightedJointPrimeBody wp vp W₀`
over `0 = p`, `1 = ⟨⟨K_lift, τ⟩, ⟨⟨O, lam⟩, ⟨⟨δ, M_mesh⟩, x⟩⟩⟩`:
`wp(p, x) · jointDoublyTrimmedMass W₀ K_lift τ (vp(p, x)) O lam δ M_mesh x`. -/
def weightedJointPrimeBody (wp vp W₀ : PTm 2) : PTm 2 :=
  let kt := fstT (var 1)
  let rest := sndT (var 1)
  let ol := fstT rest
  let dmx := sndT rest
  let dm := fstT dmx
  let x := sndT dmx
  let w_p := Syn.subst ![var 0, x] wp
  let v_p := Syn.subst ![var 0, x] vp
  w_p * jointDoublyTrimmedMass W₀ (fstT kt) (sndT kt) v_p (fstT ol) (sndT ol) (fstT dm) (sndT dm) x

theorem weightedJointPrimeBody_at (wp vp W₀ : PTm 2) (p K_lift τ O lam δ M_mesh x : PTm n) :
    let ppar := pairT (pairT K_lift τ) (pairT (pairT O lam) (pairT (pairT δ M_mesh) x))
    Γ ⊢[PRAAx] inst2 (weightedJointPrimeBody wp vp W₀) p ppar ≐
      inst2 wp p x * jointDoublyTrimmedMass W₀ K_lift τ (inst2 vp p x) O lam δ M_mesh x := by
  intro ppar
  have hwp : Syn.subst ![p, ppar] (Syn.subst ![var 0, sndT (sndT (sndT (var 1)))] wp) =
      inst2 wp p (sndT (sndT (sndT ppar))) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hvp : Syn.subst ![p, ppar] (Syn.subst ![var 0, sndT (sndT (sndT (var 1)))] vp) =
      inst2 vp p (sndT (sndT (sndT ppar))) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 (weightedJointPrimeBody wp vp W₀) p ppar =
      inst2 wp p (sndT (sndT (sndT ppar))) *
      jointDoublyTrimmedMass W₀ (fstT (fstT ppar)) (sndT (fstT ppar))
        (inst2 vp p (sndT (sndT (sndT ppar))))
        (fstT (fstT (sndT ppar))) (sndT (fstT (sndT ppar)))
        (fstT (fstT (sndT (sndT ppar)))) (sndT (fstT (sndT (sndT ppar))))
        (sndT (sndT (sndT ppar))) := by
    simp only [weightedJointPrimeBody, jointDoublyTrimmedMass, inst2, PTm.subst_mul, PTm.subst_add,
      subst_ap2, subst_pairT, subst_fstT, subst_sndT, two, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, hwp, hvp]
    rfl
  rw [hrw]
  have eKl : Γ ⊢[PRAAx] fstT (fstT ppar) ≐ K_lift := (fst_pair _ _).fstE
  have eτ : Γ ⊢[PRAAx] sndT (fstT ppar) ≐ τ := (fst_pair _ _).sndE
  have eO : Γ ⊢[PRAAx] fstT (fstT (sndT ppar)) ≐ O := (snd_pair _ _).fstE.fstE
  have elam : Γ ⊢[PRAAx] sndT (fstT (sndT ppar)) ≐ lam := (snd_pair _ _).fstE.sndE
  have eδ : Γ ⊢[PRAAx] fstT (fstT (sndT (sndT ppar))) ≐ δ := (snd_pair _ _).sndE.fstE.fstE
  have eM : Γ ⊢[PRAAx] sndT (fstT (sndT (sndT ppar))) ≐ M_mesh := (snd_pair _ _).sndE.fstE.sndE
  have ex : Γ ⊢[PRAAx] sndT (sndT (sndT ppar)) ≐ x := (snd_pair _ _).sndE.sndE
  have eD : Γ ⊢[PRAAx] two * fstT (fstT (sndT (sndT ppar))) + one ≐ two * δ + one :=
    congrAdd (congrMul (.eqRefl two) eδ) (.eqRefl one)
  exact congrMul (congrInst2 wp (.eqRefl p) ex)
    (congrAp2 (sumF (jointDoublyTrimmedCutBody W₀)) (congrAp2 powF eM eD)
      (congrPairT (congrPairT eKl eτ)
        (congrPairT (congrInst2 vp (.eqRefl p) ex)
          (congrPairT (congrPairT eO elam) (congrPairT (congrPairT eδ eM) ex)))))

/-- Composition `compFirstBody W₀ vp` evaluating at `(p, x)` to `W₀(vp(p, x), x)`. -/
def compFirstBody (W₀ vp : PTm 2) : PTm 2 :=
  Syn.subst ![ vp, var 1 ] W₀

theorem compFirstBody_at (W₀ vp : PTm 2) (p x : PTm n) :
    inst2 (compFirstBody W₀ vp) p x = inst2 W₀ (inst2 vp p x) x := by
  simp only [compFirstBody, inst2, Syn.subst_subst]
  congr 1; funext k; fin_cases k <;> simp

private def scaledPrimeSmoothBody (wp vp W₀ : PTm 2) : PTm 2 :=
  fstT (var 1) * (Syn.subst ![var 0, sndT (var 1)] wp * Syn.subst ![var 0, sndT (var 1)] (compFirstBody W₀ vp))

private theorem scaledPrimeSmoothBody_at (wp vp W₀ : PTm 2) (p S x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledPrimeSmoothBody wp vp W₀) p (pairT S x) ≐
      S * (inst2 wp p x * inst2 W₀ (inst2 vp p x) x) := by
  have hw : Syn.subst ![p, pairT S x] (Syn.subst ![var 0, sndT (var 1)] wp) =
      inst2 wp p (sndT (pairT S x)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hc : Syn.subst ![p, pairT S x] (Syn.subst ![var 0, sndT (var 1)] (compFirstBody W₀ vp)) =
      inst2 (compFirstBody W₀ vp) p (sndT (pairT S x)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 (scaledPrimeSmoothBody wp vp W₀) p (pairT S x) =
      fstT (pairT S x) * (inst2 wp p (sndT (pairT S x)) * inst2 (compFirstBody W₀ vp) p (sndT (pairT S x))) := by
    simp only [scaledPrimeSmoothBody, inst2, PTm.subst_mul, subst_fstT, hw, hc]
    rfl
  rw [hrw, compFirstBody_at]
  have ex := snd_pair (Γ := Γ) S x
  exact congrMul (fst_pair S x)
    (congrMul (congrInst2 wp (.eqRefl p) ex) (congrInst2 W₀ (congrInst2 vp (.eqRefl p) ex) ex))

private def scaledWeightErrBody (wp : PTm 2) : PTm 2 :=
  Syn.subst ![var 0, sndT (var 1)] wp * fstT (var 1)

private theorem scaledWeightErrBody_at (wp : PTm 2) (p E x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledWeightErrBody wp) p (pairT E x) ≐ inst2 wp p x * E := by
  have hw : Syn.subst ![p, pairT E x] (Syn.subst ![var 0, sndT (var 1)] wp) =
      inst2 wp p (sndT (pairT E x)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 (scaledWeightErrBody wp) p (pairT E x) =
      inst2 wp p (sndT (pairT E x)) * fstT (pairT E x) := by
    simp only [scaledWeightErrBody, inst2, PTm.subst_mul, subst_fstT, hw]
    rfl
  rw [hrw]
  exact congrMul (congrInst2 wp (.eqRefl p) (snd_pair E x)) (fst_pair E x)

/-- **Weighted Prime-Sum Joint Doubly-Trimmed Expectation Enclosure**:
summing `doubly_trimmed_inclusion_expectation_enclosure` across `p < P_cnt` with nonnegative
weights `wp(p, x)` (`W_primes = ∑_{p < P_cnt} wp(p, x)`) and prime log-positions `vp(p, x)`:
`ad (∑_{p < P_cnt} wp(p, x) · jointDoublyTrimmedMass(vp(p, x)))`
`   (D · Ω_rem · ∑_{p < P_cnt} wp(p, x) · W₀(vp(p, x), x))`
`≤ W_primes · Ω_rem · ((4 τ + 1) · W_tot + D · L_lip · (lam + 2 δ))`. -/
theorem weighted_prime_band_expectation_enclosure
    (wp vp W₀ : PTm 2) (O lam δ τ M_mesh K_lift W_tot L_lip P_cnt x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M_mesh)
    (hK1 : Γ ⊢[PRAAx] le one K_lift)
    (hO : Γ ⊢[PRAAx] le δ O)
    (hmesh : Γ ⊢[PRAAx] lt (two * δ + two * (two * τ)) lam)
    (hvp_range : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P_cnt) ⟶
      le (Syn.shift (O + δ)) (inst2 vp (var 0) (Syn.shift x)) ⋏
      lt (inst2 vp (var 0) (Syn.shift x) + Syn.shift δ)
         (Syn.shift (O + K_lift * (M_mesh * lam))) ⋏
      le (inst2 W₀ (inst2 vp (var 0) (Syn.shift x)) (Syn.shift x)) (Syn.shift W_tot)))
    (hpart_all : Γ ⊢[PRAAx] .all (
      ap2 (sumF (Syn.subst ![fstT (var 1) + var 0 * (fstT (sndT (var 1))), sndT (sndT (var 1))] W₀))
        (Syn.shift K_lift) (pairT (var 0) (pairT (Syn.shift (M_mesh * lam)) (Syn.shift x))) ≐
      Syn.shift W_tot))
    (hlip : Γ ⊢[PRAAx] .all (.all (
      le (ad (inst2 W₀ (var 1) (Syn.shift (Syn.shift x)))
             (inst2 W₀ (var 0) (Syn.shift (Syn.shift x))))
         (Syn.shift (Syn.shift L_lip) * ad (var 1) (var 0))))) :
    let D := two * δ + one
    let Ω_rem := pw D (pred M_mesh) * pw W_tot (pred M_mesh)
    let ppar := pairT (pairT K_lift τ) (pairT (pairT O lam) (pairT (pairT δ M_mesh) x))
    let W_primes := ap2 (sumF wp) P_cnt x
    let Err_unit := Ω_rem * ((two * (two * τ) + one) * W_tot + D * L_lip * (lam + two * δ))
    Γ ⊢[PRAAx]
      le (ad (ap2 (sumF (weightedJointPrimeBody wp vp W₀)) P_cnt ppar)
             (D * Ω_rem * ap2 (sumF (mulBody wp (compFirstBody W₀ vp))) P_cnt x))
         (W_primes * Err_unit) := by
  intro D Ω_rem ppar W_primes Err_unit
  let S := D * Ω_rem
  have hsum := ad_sum_le_bounded (Γ := Γ)
    (weightedJointPrimeBody wp vp W₀)
    (scaledPrimeSmoothBody wp vp W₀)
    (scaledWeightErrBody wp)
    ppar (pairT S x) (pairT Err_unit x) P_cnt (.allI (.impI ?_))
  · -- Rewrite the `scaledPrimeSmoothBody` and `scaledWeightErrBody` sums via `sum_scale_bounded`:
    have es_smooth : Γ ⊢[PRAAx]
        ap2 (sumF (scaledPrimeSmoothBody wp vp W₀)) P_cnt (pairT S x) ≐
        S * ap2 (sumF (mulBody wp (compFirstBody W₀ vp))) P_cnt x := by
      refine sum_scale_bounded (scaledPrimeSmoothBody wp vp W₀) (mulBody wp (compFirstBody W₀ vp))
        P_cnt S x (pairT S x) (.allI (.impI ?_))
      let p := (var 0 : PTm (n + 1))
      let Δp : List (Fm PTm (n + 1)) := lt p (Syn.shift P_cnt) :: Γ.map Fm.shift
      change Δp ⊢[PRAAx] _
      simp only [shift_pairT, inst2_mulBody, compFirstBody_at]
      exact scaledPrimeSmoothBody_at wp vp W₀ p (Syn.shift S) (Syn.shift x)
    have es_err : Γ ⊢[PRAAx]
        ap2 (sumF (scaledWeightErrBody wp)) P_cnt (pairT Err_unit x) ≐ W_primes * Err_unit := by
      have e1 : Γ ⊢[PRAAx]
          ap2 (sumF (scaledWeightErrBody wp)) P_cnt (pairT Err_unit x) ≐ Err_unit * W_primes := by
        refine sum_scale_bounded (scaledWeightErrBody wp) wp P_cnt Err_unit x (pairT Err_unit x)
          (.allI (.impI ?_))
        let p := (var 0 : PTm (n + 1))
        let Δp : List (Fm PTm (n + 1)) := lt p (Syn.shift P_cnt) :: Γ.map Fm.shift
        change Δp ⊢[PRAAx] _
        simp only [shift_pairT]
        exact (scaledWeightErrBody_at wp p (Syn.shift Err_unit) (Syn.shift x)).eqTrans (mul_comm _ _)
      exact e1.eqTrans (mul_comm Err_unit W_primes)
    have ead_congr : Γ ⊢[PRAAx]
        ad (ap2 (sumF (weightedJointPrimeBody wp vp W₀)) P_cnt ppar)
           (ap2 (sumF (scaledPrimeSmoothBody wp vp W₀)) P_cnt (pairT S x)) ≐
        ad (ap2 (sumF (weightedJointPrimeBody wp vp W₀)) P_cnt ppar)
           (S * ap2 (sumF (mulBody wp (compFirstBody W₀ vp))) P_cnt x) :=
      congrAdd (congrMonus (.eqRefl _) es_smooth) (congrMonus es_smooth (.eqRefl _))
    exact le_congr ead_congr es_err hsum
  · -- Pointwise bound at prime index `p < P_cnt`:
    let p := (var 0 : PTm (n + 1))
    let Δp : List (Fm PTm (n + 1)) := lt p (Syn.shift P_cnt) :: Γ.map Fm.shift
    change Δp ⊢[PRAAx] _
    have hp_rng := (hvp_range.allOpen.wk : Δp ⊢[PRAAx] _).impE Prf.hyp0
    have hM1' : Δp ⊢[PRAAx] le one (Syn.shift M_mesh) := by
      have hs := hM1.shift; simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
      exact (hs.wk : Δp ⊢[PRAAx] _)
    have hK1' : Δp ⊢[PRAAx] le one (Syn.shift K_lift) := by
      have hs := hK1.shift; simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
      exact (hs.wk : Δp ⊢[PRAAx] _)
    have hO' : Δp ⊢[PRAAx] le (Syn.shift δ) (Syn.shift O) := by
      have hs := hO.shift; simp only [Fm.shift, subst_le] at hs; exact (hs.wk : Δp ⊢[PRAAx] _)
    have hmesh' : Δp ⊢[PRAAx] lt (two * Syn.shift δ + two * (two * Syn.shift τ)) (Syn.shift lam) := by
      have hs := hmesh.shift
      simp only [Fm.shift, subst_lt, PTm.subst_add, PTm.subst_mul, two, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
      exact (hs.wk : Δp ⊢[PRAAx] _)
    have hv_lo' : Δp ⊢[PRAAx] le (Syn.shift O + Syn.shift δ) (inst2 vp p (Syn.shift x)) := by
      have h1 := hp_rng.andE₁
      have hs : Syn.shift (O + δ) = Syn.shift O + Syn.shift δ := by simp [Syn.shift]
      rw [hs] at h1; exact h1
    have hv_hi' : Δp ⊢[PRAAx]
        lt (inst2 vp p (Syn.shift x) + Syn.shift δ)
           (Syn.shift O + Syn.shift K_lift * (Syn.shift M_mesh * Syn.shift lam)) := by
      have h1 := hp_rng.andE₂.andE₁
      have hs : Syn.shift (O + K_lift * (M_mesh * lam)) =
          Syn.shift O + Syn.shift K_lift * (Syn.shift M_mesh * Syn.shift lam) := by
        simp [Syn.shift]
      rw [hs] at h1; exact h1
    have hWv' : Δp ⊢[PRAAx] le (inst2 W₀ (inst2 vp p (Syn.shift x)) (Syn.shift x)) (Syn.shift W_tot) :=
      hp_rng.andE₂.andE₂
    have hpart_p : Δp ⊢[PRAAx] .all (
        ap2 (sumF (Syn.subst ![fstT (var 1) + var 0 * (fstT (sndT (var 1))), sndT (sndT (var 1))] W₀))
          (Syn.shift (Syn.shift K_lift))
          (pairT (var 0) (pairT (Syn.shift (Syn.shift M_mesh * Syn.shift lam)) (Syn.shift (Syn.shift x)))) ≐
        Syn.shift (Syn.shift W_tot)) := by
      let σ0 : Fin n → PTm (n + 1) := fun i => var i.succ
      have hs : (Γ.map Fm.shift) ⊢[PRAAx] (Fm.all (
        ap2 (sumF (Syn.subst ![fstT (var 1) + var 0 * (fstT (sndT (var 1))), sndT (sndT (var 1))] W₀))
          (Syn.shift K_lift) (pairT (var 0) (pairT (Syn.shift (M_mesh * lam)) (Syn.shift x))) ≐
        Syn.shift W_tot)).subst σ0 := hpart_all.shift
      simp only [Fm.subst_all, Fm.subst_eq, subst_ap2, subst_pairT] at hs
      have h1 : Syn.subst (Syn.up σ0) (Syn.shift K_lift) = Syn.shift (Syn.shift K_lift) := by
        simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
      have h2 : Syn.subst (Syn.up σ0) (var 0) = (var 0 : PTm (n + 1 + 1)) := rfl
      have h3 : Syn.subst (Syn.up σ0) (Syn.shift (M_mesh * lam)) =
          Syn.shift (Syn.shift M_mesh * Syn.shift lam) := by
        simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
      have h4 : Syn.subst (Syn.up σ0) (Syn.shift x) = Syn.shift (Syn.shift x) := by
        simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
      have h5 : Syn.subst (Syn.up σ0) (Syn.shift W_tot) = Syn.shift (Syn.shift W_tot) := by
        simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
      rw [h1, h2, h3, h4, h5] at hs
      exact (hs.wk : Δp ⊢[PRAAx] _)
    have hlip_p : Δp ⊢[PRAAx] .all (.all (
        le (ad (inst2 W₀ (var 1) (Syn.shift (Syn.shift (Syn.shift x))))
               (inst2 W₀ (var 0) (Syn.shift (Syn.shift (Syn.shift x)))))
           (Syn.shift (Syn.shift (Syn.shift L_lip)) * ad (var 1) (var 0)))) := by
      let σ0 : Fin n → PTm (n + 1) := fun i => var i.succ
      have hs : (Γ.map Fm.shift) ⊢[PRAAx] (Fm.all (Fm.all (
        le (ad (inst2 W₀ (var 1) (Syn.shift (Syn.shift x)))
               (inst2 W₀ (var 0) (Syn.shift (Syn.shift x))))
           (Syn.shift (Syn.shift L_lip) * ad (var 1) (var 0))))).subst σ0 := hlip.shift
      simp only [Fm.subst_all, subst_le, PTm.subst_mul, ad, PTm.subst_add, PTm.subst_monus] at hs
      have hW1 : Syn.subst (Syn.up (Syn.up σ0)) (inst2 W₀ (var 1) (Syn.shift (Syn.shift x))) =
          inst2 W₀ (var 1) (Syn.shift (Syn.shift (Syn.shift x))) := by
        simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k
        · rfl
        · simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
      have hW0 : Syn.subst (Syn.up (Syn.up σ0)) (inst2 W₀ (var 0) (Syn.shift (Syn.shift x))) =
          inst2 W₀ (var 0) (Syn.shift (Syn.shift (Syn.shift x))) := by
        simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k
        · rfl
        · simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
      have hL_eq : Syn.subst (Syn.up (Syn.up σ0)) (Syn.shift (Syn.shift L_lip)) =
          Syn.shift (Syn.shift (Syn.shift L_lip)) := by
        simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
      have hv1 : Syn.subst (Syn.up (Syn.up σ0)) (var 1) = (var 1 : PTm (n + 1 + 1 + 1)) := rfl
      have hv0 : Syn.subst (Syn.up (Syn.up σ0)) (var 0) = (var 0 : PTm (n + 1 + 1 + 1)) := rfl
      rw [hW1, hW0, hL_eq, hv1, hv0] at hs
      exact (hs.wk : Δp ⊢[PRAAx] _)
    have henc := doubly_trimmed_inclusion_expectation_enclosure W₀
      (Syn.shift O) (Syn.shift lam) (Syn.shift δ) (Syn.shift τ)
      (Syn.shift M_mesh) (Syn.shift K_lift) (Syn.shift W_tot) (Syn.shift L_lip)
      (inst2 vp p (Syn.shift x)) (Syn.shift x)
      hM1' hK1' hO' hmesh' hv_lo' hv_hi' hWv' hpart_p hlip_p
    have hppar_s : Syn.shift ppar =
        pairT (pairT (Syn.shift K_lift) (Syn.shift τ))
          (pairT (pairT (Syn.shift O) (Syn.shift lam))
            (pairT (pairT (Syn.shift δ) (Syn.shift M_mesh)) (Syn.shift x))) := by
      simp [ppar, Syn.shift]
    have eL : Δp ⊢[PRAAx] inst2 (weightedJointPrimeBody wp vp W₀) p (Syn.shift ppar) ≐
        inst2 wp p (Syn.shift x) *
          jointDoublyTrimmedMass W₀ (Syn.shift K_lift) (Syn.shift τ)
            (inst2 vp p (Syn.shift x)) (Syn.shift O) (Syn.shift lam)
            (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift x) := by
      rw [hppar_s]; exact weightedJointPrimeBody_at wp vp W₀ p _ _ _ _ _ _ _
    simp only [shift_pairT]
    have eM_sm := scaledPrimeSmoothBody_at (Γ := Δp) wp vp W₀ p (Syn.shift S) (Syn.shift x)
    have eR_err := scaledWeightErrBody_at (Γ := Δp) wp p (Syn.shift Err_unit) (Syn.shift x)
    have hS_s : Syn.shift S =
        (two * Syn.shift δ + one) *
          (pw (two * Syn.shift δ + one) (pred (Syn.shift M_mesh)) *
            pw (Syn.shift W_tot) (pred (Syn.shift M_mesh))) := by
      simp [S, Ω_rem, D, pw, Syn.shift, two, one]
    have hErr_s : Syn.shift Err_unit =
        (pw (two * Syn.shift δ + one) (pred (Syn.shift M_mesh)) *
          pw (Syn.shift W_tot) (pred (Syn.shift M_mesh))) *
        ((two * (two * Syn.shift τ) + one) * Syn.shift W_tot +
          (two * Syn.shift δ + one) * Syn.shift L_lip * (Syn.shift lam + two * Syn.shift δ)) := by
      simp [Err_unit, Ω_rem, D, pw, Syn.shift, two, one]
    have eM_sm' : Δp ⊢[PRAAx]
        inst2 (scaledPrimeSmoothBody wp vp W₀) p (pairT (Syn.shift S) (Syn.shift x)) ≐
        inst2 wp p (Syn.shift x) * (Syn.shift S * inst2 W₀ (inst2 vp p (Syn.shift x)) (Syn.shift x)) := by
      ipra_lc natEq eM_sm
    have ead_wp : Δp ⊢[PRAAx]
        ad (inst2 (weightedJointPrimeBody wp vp W₀) p (Syn.shift ppar))
           (inst2 (scaledPrimeSmoothBody wp vp W₀) p (pairT (Syn.shift S) (Syn.shift x))) ≐
        inst2 wp p (Syn.shift x) *
          ad (jointDoublyTrimmedMass W₀ (Syn.shift K_lift) (Syn.shift τ)
                (inst2 vp p (Syn.shift x)) (Syn.shift O) (Syn.shift lam)
                (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift x))
             (Syn.shift S * inst2 W₀ (inst2 vp p (Syn.shift x)) (Syn.shift x)) :=
      (congrAdd (congrMonus eL eM_sm') (congrMonus eM_sm' eL)).eqTrans
        (ad_mul_left (inst2 wp p (Syn.shift x)) _ _)
    have ead_wp' : Δp ⊢[PRAAx]
        ad (inst2 (weightedJointPrimeBody wp vp W₀) p (Syn.shift ppar))
           (inst2 (scaledPrimeSmoothBody wp vp W₀) p (pairT (Syn.shift S) (Syn.shift x))) ≐
        inst2 wp p (Syn.shift x) *
          ad (jointDoublyTrimmedMass W₀ (Syn.shift K_lift) (Syn.shift τ)
                (inst2 vp p (Syn.shift x)) (Syn.shift O) (Syn.shift lam)
                (Syn.shift δ) (Syn.shift M_mesh) (Syn.shift x))
             (((two * Syn.shift δ + one) *
               (pw (two * Syn.shift δ + one) (pred (Syn.shift M_mesh)) *
                 pw (Syn.shift W_tot) (pred (Syn.shift M_mesh)))) *
               inst2 W₀ (inst2 vp p (Syn.shift x)) (Syn.shift x)) := by
      have h0 : Syn.shift S * inst2 W₀ (inst2 vp p (Syn.shift x)) (Syn.shift x) =
          ((two * Syn.shift δ + one) *
            (pw (two * Syn.shift δ + one) (pred (Syn.shift M_mesh)) *
              pw (Syn.shift W_tot) (pred (Syn.shift M_mesh)))) *
            inst2 W₀ (inst2 vp p (Syn.shift x)) (Syn.shift x) := by
        rw [hS_s]
      rw [← h0]; exact ead_wp
    have eR_err' : Δp ⊢[PRAAx]
        inst2 (scaledWeightErrBody wp) p (pairT (Syn.shift Err_unit) (Syn.shift x)) ≐
        inst2 wp p (Syn.shift x) *
          ((pw (two * Syn.shift δ + one) (pred (Syn.shift M_mesh)) *
            pw (Syn.shift W_tot) (pred (Syn.shift M_mesh))) *
          ((two * (two * Syn.shift τ) + one) * Syn.shift W_tot +
            (two * Syn.shift δ + one) * Syn.shift L_lip * (Syn.shift lam + two * Syn.shift δ))) := by
      have h0 : inst2 wp p (Syn.shift x) * Syn.shift Err_unit =
          inst2 wp p (Syn.shift x) *
            ((pw (two * Syn.shift δ + one) (pred (Syn.shift M_mesh)) *
              pw (Syn.shift W_tot) (pred (Syn.shift M_mesh))) *
            ((two * (two * Syn.shift τ) + one) * Syn.shift W_tot +
              (two * Syn.shift δ + one) * Syn.shift L_lip * (Syn.shift lam + two * Syn.shift δ))) := by
        rw [hErr_s]
      rw [← h0]; exact eR_err
    exact le_congr ead_wp'.eqSymm eR_err'.eqSymm (mul_le_mul_left (inst2 wp p (Syn.shift x)) henc)

/-- **Expectation Slack Lower Bound Corollary**:
whenever `ad Actual Smooth ≤ Budget` and `Target + Budget ≤ Smooth`, we obtain `Target ≤ Actual`
— bridging `weighted_prime_band_expectation_enclosure` directly into the mean floor of
`downward_exponential_concentration` and `uniform_dilation_net_lower_bound`. -/
theorem expectation_slack_implies_mean_lower (Actual Smooth Budget Target : PTm n)
    (henc : Γ ⊢[PRAAx] le (ad Actual Smooth) Budget)
    (hslack : Γ ⊢[PRAAx] le (Target + Budget) Smooth) :
    Γ ⊢[PRAAx] le Target Actual := by
  unfold ad at henc
  have hm := Common.le_add_monus (Γ := Γ) Smooth Actual
  ipra_le sl hslack + sl hm + sl henc + 𝔞 (monus Actual Smooth)

end ConditionalAndJointExpectation

end LeanProofs.IPRA.Probability.PerturbedMeshBandExpectation
