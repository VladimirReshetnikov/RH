import IPRADerivations.Probability.MedianSymmetry
import IPRADerivations.Core.BinderTactics

/-!
# Monotone transport of balance medians

Packet: `probability/median_ipra_constructive_proofs`, Theorem `thm:monotone`. For a sample
`x(i, p)` of length `N`, a threshold `t` and a map `f(y, p)`, write `f x` for the sample
`f(x_i, p)` (`Permutation.FS f x`). Strict monotonicity is used only on the pairs `(x_i, t)`, so it
is assumed in that bounded form (`incAll`, `decAll`), which any strictly monotone `f` satisfies:

* `inc_below`, `inc_above`: for increasing `f`, `[f x < f t] = [x < t]` and `[f t < f x] = [t < x]`;
* `inc_counts`, `inc_median` (`thm:monotone`): `B_{f x}(f t) = B_x(t)`, `A_{f x}(f t) = A_x(t)`,
  so `t` is a balance median of `x` iff `f t` is one of `f x`;
* `dec_counts`, `dec_median`: for decreasing `f` the two counts are exchanged,
  `B_{f x}(f t) = A_x(t)` and `A_{f x}(f t) = B_x(t)`, and the conclusion is the same.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Probability.MedianTransport

open_ipra
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Probability.MedianCounts
open LeanProofs.IPRA.Probability.MedianSymmetry (shift_pairT')

variable {n : ℕ} {Γ : List (Fm PTm n)}

section Map

variable (F : PTm 2)

/-! ## Pointwise -/

theorem eqc_ft_fx {x t p : PTm n} (h : Γ ⊢[PRAAx] t ≐ x) :
    Γ ⊢[PRAAx] sg (monus (inst2 F t p) (inst2 F x p)) ≐ zero :=
  sg_le (le_congr (.eqRefl _) (congrInst2 F h (.eqRefl p)) (le_refl _))

theorem eqc_fx_ft {x t p : PTm n} (h : Γ ⊢[PRAAx] t ≐ x) :
    Γ ⊢[PRAAx] sg (monus (inst2 F x p) (inst2 F t p)) ≐ zero :=
  sg_le (le_congr (congrInst2 F h (.eqRefl p)) (.eqRefl _) (le_refl _))

theorem eqc_t_x {x t : PTm n} (h : Γ ⊢[PRAAx] t ≐ x) : Γ ⊢[PRAAx] sg (monus t x) ≐ zero :=
  sg_le (le_congr (.eqRefl _) h (le_refl t))

theorem eqc_x_t {x t : PTm n} (h : Γ ⊢[PRAAx] t ≐ x) : Γ ⊢[PRAAx] sg (monus x t) ≐ zero :=
  sg_le (le_congr h (.eqRefl _) (le_refl t))

private theorem sg_monus_of_cases {a b c d : PTm n}
    (h1 : Γ ⊢[PRAAx] lt c d ⟶ lt a b) (h2 : Γ ⊢[PRAAx] lt d c ⟶ lt b a)
    (he : ∀ {Δ : List (Fm PTm n)}, (Δ ⊢[PRAAx] d ≐ c) → (Δ ⊢[PRAAx] sg (monus b a) ≐ zero)) :
    Γ ⊢[PRAAx] sg (monus b a) ≐ sg (monus d c) :=
  .orE (lt_or_le c d) ((sg_lt (.impE h1.wk Prf.hyp0)).eqTrans (sg_lt Prf.hyp0).eqSymm)
    (.orE (lt_or_eq_of_le Prf.hyp0)
      ((sg_le (le_of_lt (.impE h2.wk.wk Prf.hyp0))).eqTrans (sg_le (le_of_lt Prf.hyp0)).eqSymm)
      ((he Prf.hyp0).eqTrans (eqc_t_x Prf.hyp0).eqSymm))

/-- For increasing `f`: `[f x < f t] = [x < t]`. -/
theorem inc_below {x t p : PTm n} (h₁ : Γ ⊢[PRAAx] lt x t ⟶ lt (inst2 F x p) (inst2 F t p))
    (h₂ : Γ ⊢[PRAAx] lt t x ⟶ lt (inst2 F t p) (inst2 F x p)) :
    Γ ⊢[PRAAx] sg (monus (inst2 F t p) (inst2 F x p)) ≐ sg (monus t x) :=
  sg_monus_of_cases h₁ h₂ (eqc_ft_fx F)

/-- For increasing `f`: `[f t < f x] = [t < x]`. -/
theorem inc_above {x t p : PTm n} (h₁ : Γ ⊢[PRAAx] lt x t ⟶ lt (inst2 F x p) (inst2 F t p))
    (h₂ : Γ ⊢[PRAAx] lt t x ⟶ lt (inst2 F t p) (inst2 F x p)) :
    Γ ⊢[PRAAx] sg (monus (inst2 F x p) (inst2 F t p)) ≐ sg (monus x t) :=
  sg_monus_of_cases h₂ h₁ (fun e => eqc_fx_ft F e.eqSymm)

/-- For decreasing `f`: `[f x < f t] = [t < x]`. -/
theorem dec_below {x t p : PTm n} (h₁ : Γ ⊢[PRAAx] lt x t ⟶ lt (inst2 F t p) (inst2 F x p))
    (h₂ : Γ ⊢[PRAAx] lt t x ⟶ lt (inst2 F x p) (inst2 F t p)) :
    Γ ⊢[PRAAx] sg (monus (inst2 F t p) (inst2 F x p)) ≐ sg (monus x t) :=
  sg_monus_of_cases h₂ h₁ (fun e => eqc_ft_fx F e.eqSymm)

/-- For decreasing `f`: `[f t < f x] = [x < t]`. -/
theorem dec_above {x t p : PTm n} (h₁ : Γ ⊢[PRAAx] lt x t ⟶ lt (inst2 F t p) (inst2 F x p))
    (h₂ : Γ ⊢[PRAAx] lt t x ⟶ lt (inst2 F x p) (inst2 F t p)) :
    Γ ⊢[PRAAx] sg (monus (inst2 F x p) (inst2 F t p)) ≐ sg (monus t x) :=
  sg_monus_of_cases h₁ h₂ (eqc_fx_ft F)

/-! ## Counts -/

variable (X : PTm 2)

/-- `f` is strictly increasing on the pairs `(x_i, t)`, `i < N`. -/
abbrev incAll (N t p : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ((lt (inst2 X (var 0) (Syn.shift p)) (Syn.shift t) ⟶
        lt (inst2 F (inst2 X (var 0) (Syn.shift p)) (Syn.shift p)) (inst2 F (Syn.shift t) (Syn.shift p))) ⋏
      (lt (Syn.shift t) (inst2 X (var 0) (Syn.shift p)) ⟶
        lt (inst2 F (Syn.shift t) (Syn.shift p)) (inst2 F (inst2 X (var 0) (Syn.shift p)) (Syn.shift p)))))

/-- `f` is strictly decreasing on the pairs `(x_i, t)`, `i < N`. -/
abbrev decAll (N t p : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ((lt (inst2 X (var 0) (Syn.shift p)) (Syn.shift t) ⟶
        lt (inst2 F (Syn.shift t) (Syn.shift p)) (inst2 F (inst2 X (var 0) (Syn.shift p)) (Syn.shift p))) ⋏
      (lt (Syn.shift t) (inst2 X (var 0) (Syn.shift p)) ⟶
        lt (inst2 F (inst2 X (var 0) (Syn.shift p)) (Syn.shift p)) (inst2 F (Syn.shift t) (Syn.shift p)))))

theorem shift_inst2 (t p : PTm n) : Syn.shift (inst2 F t p) = inst2 F (Syn.shift t) (Syn.shift p) :=
  subst_inst2 _ F t p

private theorem count_step {N t p : PTm n} {A : Fm PTm (n + 1)} (B₁ B₂ : PTm 2)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ A))
    (step : ∀ {Δ : List (Fm PTm (n + 1))}, (Δ ⊢[PRAAx] A) →
      (Δ ⊢[PRAAx] inst2 B₁ (var 0) (pairT (inst2 F (Syn.shift t) (Syn.shift p)) (Syn.shift p)) ≐
        inst2 B₂ (var 0) (pairT (Syn.shift t) (Syn.shift p)))) :
    Γ ⊢[PRAAx] ap2 (sumF B₁) N (pairT (inst2 F t p) p) ≐ ap2 (sumF B₂) N (pairT t p) := by
  refine sum_congr_bounded _ _ _ _ N (.allI (.impI ?_))
  rw [shift_pairT', shift_pairT', shift_inst2]
  exact step (Prf.impE hf.allOpen.wk Prf.hyp0)

/-- `thm:monotone`, increasing: `B_{f x}(f t) = B_x(t)` and `A_{f x}(f t) = A_x(t)`. -/
theorem inc_counts {N t p : PTm n} (hf : Γ ⊢[PRAAx] incAll F X N t p) :
    Γ ⊢[PRAAx] Bc (Permutation.FS F X) N (inst2 F t p) p ≐ Bc X N t p ⋏
      Ac (Permutation.FS F X) N (inst2 F t p) p ≐ Ac X N t p := by
  refine .andI (count_step F _ _ hf fun h => ?_) (count_step F _ _ hf fun h => ?_)
  · refine (below_pt _ _ _ _).eqTrans (.eqTrans ?_ (below_pt _ _ _ _).eqSymm)
    rw [Permutation.inst2_FS]; exact inc_below F (Prf.andE₁ h) (Prf.andE₂ h)
  · refine (above_pt _ _ _ _).eqTrans (.eqTrans ?_ (above_pt _ _ _ _).eqSymm)
    rw [Permutation.inst2_FS]; exact inc_above F (Prf.andE₁ h) (Prf.andE₂ h)

/-- `thm:monotone`, decreasing: `B_{f x}(f t) = A_x(t)` and `A_{f x}(f t) = B_x(t)`. -/
theorem dec_counts {N t p : PTm n} (hf : Γ ⊢[PRAAx] decAll F X N t p) :
    Γ ⊢[PRAAx] Bc (Permutation.FS F X) N (inst2 F t p) p ≐ Ac X N t p ⋏
      Ac (Permutation.FS F X) N (inst2 F t p) p ≐ Bc X N t p := by
  refine .andI (count_step F _ _ hf fun h => ?_) (count_step F _ _ hf fun h => ?_)
  · refine (below_pt _ _ _ _).eqTrans (.eqTrans ?_ (above_pt _ _ _ _).eqSymm)
    rw [Permutation.inst2_FS]; exact dec_below F (Prf.andE₁ h) (Prf.andE₂ h)
  · refine (above_pt _ _ _ _).eqTrans (.eqTrans ?_ (below_pt _ _ _ _).eqSymm)
    rw [Permutation.inst2_FS]; exact dec_above F (Prf.andE₁ h) (Prf.andE₂ h)

theorem congrIsMed {X' : PTm 2} {N t t' p : PTm n}
    (hB : Γ ⊢[PRAAx] Bc X' N t' p ≐ Bc X N t p) (hA : Γ ⊢[PRAAx] Ac X' N t' p ≐ Ac X N t p) :
    Γ ⊢[PRAAx] isMed X N t p ⟶ isMed X' N t' p :=
  .impI (.andI (le_congr (congrMul (.eqRefl _) hB.wk.eqSymm) (.eqRefl _) (Prf.andE₁ Prf.hyp0))
    (le_congr (congrMul (.eqRefl _) hA.wk.eqSymm) (.eqRefl _) (Prf.andE₂ Prf.hyp0)))

private theorem congrIsMed_swap {X₁ X₂ : PTm 2} {N t₁ t₂ p : PTm n}
    (hB : Γ ⊢[PRAAx] Bc X₁ N t₁ p ≐ Ac X₂ N t₂ p) (hA : Γ ⊢[PRAAx] Ac X₁ N t₁ p ≐ Bc X₂ N t₂ p) :
    Γ ⊢[PRAAx] isMed X₂ N t₂ p ⟶ isMed X₁ N t₁ p :=
  .impI (.andI (le_congr (congrMul (.eqRefl _) hB.wk.eqSymm) (.eqRefl _) (Prf.andE₂ Prf.hyp0))
    (le_congr (congrMul (.eqRefl _) hA.wk.eqSymm) (.eqRefl _) (Prf.andE₁ Prf.hyp0)))

/-- `thm:monotone`, increasing: `t ∈ Med(x)` iff `f t ∈ Med(f x)`. -/
theorem inc_median {N t p : PTm n} (hf : Γ ⊢[PRAAx] incAll F X N t p) :
    Γ ⊢[PRAAx] (isMed X N t p ⟶ isMed (Permutation.FS F X) N (inst2 F t p) p) ⋏
      (isMed (Permutation.FS F X) N (inst2 F t p) p ⟶ isMed X N t p) := by
  have c := inc_counts F X hf
  exact .andI (congrIsMed X (Prf.andE₁ c) (Prf.andE₂ c))
    (congrIsMed (Permutation.FS F X) (Prf.andE₁ c).eqSymm (Prf.andE₂ c).eqSymm)

/-- `thm:monotone`, decreasing: `t ∈ Med(x)` iff `f t ∈ Med(f x)`, with the counts exchanged. -/
theorem dec_median {N t p : PTm n} (hf : Γ ⊢[PRAAx] decAll F X N t p) :
    Γ ⊢[PRAAx] (isMed X N t p ⟶ isMed (Permutation.FS F X) N (inst2 F t p) p) ⋏
      (isMed (Permutation.FS F X) N (inst2 F t p) p ⟶ isMed X N t p) := by
  have c := dec_counts F X hf
  exact .andI (congrIsMed_swap (Prf.andE₁ c) (Prf.andE₂ c))
    (congrIsMed_swap (Prf.andE₂ c).eqSymm (Prf.andE₁ c).eqSymm)

end Map

end LeanProofs.IPRA.Probability.MedianTransport
