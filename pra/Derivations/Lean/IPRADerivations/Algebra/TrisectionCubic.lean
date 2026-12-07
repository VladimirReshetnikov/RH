import IPRADerivations.Algebra.CubeRootTwo
import IPRADerivations.Core.Descent
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics

/-!
# `X³ − 3X − 1` has no rational root (`three_impossibilities_ipra`)

The packet's second impossibility reduces the trisection of `60°` to the cubic
`Y³ − 3Y − 1 = 0` satisfied by `Y = 2 cos 20°` (from the triple-angle identity,
`Algebra.PolynomialFormulas.triple_angle`), and shows that this cubic has no
rational root.

For a root `a/b` with `b > 0`, clearing denominators gives `a³ − 3ab² − b³ = 0`.
Splitting the sign of `a`, there are two natural-number equations:

* `a ≥ 0`: `a³ = 3ab² + b³`;
* `a = −c ≤ 0`: `3cb² = c³ + b³`.

Each is refuted for `b ≠ 0` by 2-adic infinite descent (`Core.Descent`): every
parity case except `a, b` both even is impossible, and halving both gives a
smaller solution. The bounds `a ≤ 3b` and `c ≤ 2b` hold for all solutions.
-/

namespace LeanProofs.IPRA.Algebra.TrisectionCubic

open_ipra
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg sg_zero sg_succ double_cancel lt_succ_of_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Indicators of equations -/

theorem chi01 (L R b : PTm n) :
    Γ ⊢[PRAAx] (eqb L R * sg b ≐ zero) ⋎ (eqb L R * sg b ≐ one) := by
  ipra_cases (eq_or_ne L R) as hEq
  · ipra_cases (zero_or_succ b) as hb with [hEq]
    · exact .orI₁ (by ipra_rw! [hb, sg_zero (Γ := _) (n := n)] using [sg])
    · exact .orI₂ (by ipra_rw! [eqb_of_eq hEq, hb, sg_succ (Γ := _) (pred b)] using [sg])
  · exact .orI₁ (by ipra_rw! [eqb_of_ne hEq])

theorem eq_of_chi {L R b : PTm n} (h : Γ ⊢[PRAAx] eqb L R * sg b ≐ one) : Γ ⊢[PRAAx] L ≐ R := by
  ipra_cases (eq_or_ne L R) as hEq with [h]
  · exact hEq
  · exact .botE _ (succ_ne_zero (a := zero) (by ipra_rw! [← h, eqb_of_ne hEq]))

theorem chi_of {L R b c : PTm n} (h : Γ ⊢[PRAAx] L ≐ R) (hb : Γ ⊢[PRAAx] b ≐ succ c) :
    Γ ⊢[PRAAx] eqb L R * sg b ≐ one := by
  ipra_rw! [eqb_of_eq h, hb, sg_succ c] using [sg]

theorem chi_zero (L R : PTm n) : Γ ⊢[PRAAx] eqb L R * sg zero ≐ zero := by
  ipra_rw! [sg_zero (Γ := Γ) (n := n)] using [sg]

/-! ## Parity contradictions -/

/-- `L = R` with `L` even and `R` odd is absurd. -/
theorem even_odd_absurd {Δ : List (Fm PTm 2)} {L R : PTm 2} (φ : Fm PTm 2) (K M : PTm 2)
    (e : Δ ⊢[PRAAx] L ≐ R) (hL : Δ ⊢[PRAAx] L ≐ two * K) (hR : Δ ⊢[PRAAx] R ≐ two * M + one) :
    Δ ⊢[PRAAx] φ :=
  even_ne_odd φ (hL.eqSymm.eqTrans (e.eqTrans hR))

/-- `L = R` with `L` odd and `R` even is absurd. -/
theorem odd_even_absurd {Δ : List (Fm PTm 2)} {L R : PTm 2} (φ : Fm PTm 2) (K M : PTm 2)
    (e : Δ ⊢[PRAAx] L ≐ R) (hL : Δ ⊢[PRAAx] L ≐ two * K + one) (hR : Δ ⊢[PRAAx] R ≐ two * M) :
    Δ ⊢[PRAAx] φ :=
  even_ne_odd φ (hR.eqSymm.eqTrans (e.eqSymm.eqTrans hL))

/-- Rewrite by the two parity equations in the context and close by `ring`. -/
macro "par_ring" : tactic =>
  `(tactic| (refine withEq Prf.hyp0 (fun e₁ => withEq Prf.hyp1 (fun e₂ => ?_))) <;>
    (apply deriveNat) <;> ipra_simps <;> (try rw [e₁]) <;> (try rw [e₂]) <;> ring)

/-! ## The halving step, shared by both sign cases -/

/-- Variables `0 = a`, `1 = b`, and their halves. -/
abbrev A : PTm 2 := var 0
abbrev B : PTm 2 := var 1
abbrev H : PTm 2 := half (var 0)
abbrev G : PTm 2 := half (var 1)

/-- If `b = 2g` with `b ≠ 0`, then `g ≠ 0` and `g < b`. -/
theorem half_lt {Δ : List (Fm PTm 2)} (hb : Δ ⊢[PRAAx] B ≐ succ (pred B))
    (h2 : Δ ⊢[PRAAx] B ≐ two * G) : Δ ⊢[PRAAx] (G ≐ succ (pred G)) ⋏ lt G B := by
  ipra_cases (zero_or_succ G) as hG with [hb, h2]
  · exact .botE _ (succ_ne_zero (a := pred B) (by ipra_rw! [← hb, h2, hG]))
  · exact .andI hG (by ipra_le! with [hG, h2])

private theorem root_of_descent {L R : PTm 2} {β : PTm 1}
    (hyps : Descent.Hyps (eqb L R * sg (var 1)) β H G)
    (hinst : inst2 (eqb L R * sg (var 1)) A B = eqb L R * sg B) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 ((L ≐ R) ⟶ (B ≐ zero)) := by
  refine closeUniv 2 (.impI ?_)
  ipra_cases (zero_or_succ B) as hB with [hE := (Prf.hyp0 : [L ≐ R] ⊢[PRAAx] L ≐ R)]
  · exact hB
  · have h := Descent.descent hyps
    rw [hinst] at h
    exact .botE _ (h.trans fun _ hψ => by
      simp only [List.mem_singleton] at hψ; subst hψ; exact chi_of hE hB)

/-! ## The case `a ≥ 0`: `a³ = 3ab² + b³` -/

section Nonneg

set_option linter.unusedVariables false in
abbrev L₁ (a b : PTm n) : PTm n := a * a * a
abbrev R₁ (a b : PTm n) : PTm n := num 3 * a * (b * b) + b * b * b

/-- The indicator of a solution with `b ≠ 0`. -/
abbrev χ₁ : PTm 2 := eqb (L₁ (var 0) (var 1)) (R₁ (var 0) (var 1)) * sg (var 1)
/-- Solutions have `a ≤ 3b`. -/
abbrev β₁ : PTm 1 := succ (num 3 * var 0)

theorem inst2_χ₁ (a b : PTm n) : inst2 χ₁ a b = eqb (L₁ a b) (R₁ a b) * sg b := by
  simp [inst2]

/-- The context of the halving step. -/
abbrev Θ₁ : List (Fm PTm 2) := [B ≐ succ (pred B), eqb (L₁ A B) (R₁ A B) * sg B ≐ one]

/-- `a ∸ (3b + 1)`. -/
abbrev D₁ : PTm 2 := monus A (succ (num 3 * B))

theorem hyps₁ : Descent.Hyps χ₁ β₁ H G where
  h01 := by rw [inst2_χ₁]; exact chi01 _ _ _
  h0 := by rw [inst2_χ₁]; exact chi_zero _ _
  hb := by
    rw [inst2_χ₁]
    simp only [inst1, ConciseIPRA.PTm.subst_succ, PTm.subst_mul, PTm.subst_num, Syn.subst_var,
      Matrix.cons_val_zero]
    have e := eq_of_chi (Prf.hyp0 :
      ([eqb (L₁ A B) (R₁ A B) * sg B ≐ one] : List (Fm PTm 2)) ⊢[PRAAx] _)
    ipra_cases (lt_or_le (num 3 * B) A) as hA with [e]
    · have e' : (lt (num 3 * B) A :: [eqb (L₁ A B) (R₁ A B) * sg B ≐ one]) ⊢[PRAAx]
          L₁ (succ (num 3 * B) + D₁) B ≐ R₁ (succ (num 3 * B) + D₁) B := by
        refine withEq e fun e₁ => withEq (eq_add_of_le hA) fun e₂ => ?_
        apply deriveNat; ipra_simps; rw [e₂] at e₁; linear_combination e₁
      have bad : (lt (num 3 * B) A :: [eqb (L₁ A B) (R₁ A B) * sg B ≐ one]) ⊢[PRAAx] le one zero := by
        ipra_le! with [e']
      exact lt_zero_absurd _ bad
    · exact lt_succ_of_le hA
  hstep := by
    rw [inst2_χ₁, inst2_χ₁]
    have e : Θ₁ ⊢[PRAAx] L₁ A B ≐ R₁ A B := eq_of_chi Prf.hyp1
    have hb : Θ₁ ⊢[PRAAx] B ≐ succ (pred B) := Prf.hyp0
    ipra_cases (even_or_odd B) as hB with [e, hb]
    · ipra_cases (even_or_odd A) as hA with [e, hb, hB]
      · -- a, b even: the halves form a smaller solution.
        have hg := half_lt hb hB
        have e' : ((A ≐ two * H) :: (B ≐ two * G) :: Θ₁) ⊢[PRAAx] L₁ H G ≐ R₁ H G := by
          refine double_cancel (double_cancel (double_cancel ?_))
          refine withEq e fun e₀ => withEq hA fun e₁ => withEq hB fun e₂ => ?_
          apply deriveNat; ipra_simps; rw [e₁, e₂] at e₀; linear_combination e₀
        exact .andI (chi_of e' hg.andE₁) hg.andE₂
      · exact odd_even_absurd _ (num 4 * (H * H * H) + num 6 * (H * H) + num 3 * H)
          (num 4 * (G * G * G) + num 12 * (G * G) * H + num 6 * (G * G)) e (by par_ring) (by par_ring)
    · ipra_cases (even_or_odd A) as hA with [e, hb, hB]
      · exact even_odd_absurd _ (num 4 * (H * H * H))
          (num 4 * (G * G * G) + num 12 * (G * G) * H + num 6 * (G * G) + num 12 * G * H
            + num 3 * G + num 3 * H) e (by par_ring) (by par_ring)
      · exact odd_even_absurd _ (num 4 * (H * H * H) + num 6 * (H * H) + num 3 * H)
          (num 4 * (G * G * G) + num 12 * (G * G) * H + num 12 * (G * G) + num 12 * G * H
            + num 9 * G + num 3 * H + num 2) e (by par_ring) (by par_ring)

/-- `a³ = 3ab² + b³ → b = 0`. -/
abbrev nonnegFormula : Fm PTm 2 := (L₁ A B ≐ R₁ A B) ⟶ (B ≐ zero)

theorem nonneg_root : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 nonnegFormula :=
  root_of_descent hyps₁ (inst2_χ₁ A B)

end Nonneg

/-! ## The case `a = −c ≤ 0`: `3cb² = c³ + b³` -/

section Nonpos

abbrev L₂ (c b : PTm n) : PTm n := num 3 * c * (b * b)
abbrev R₂ (c b : PTm n) : PTm n := c * c * c + b * b * b

abbrev χ₂ : PTm 2 := eqb (L₂ (var 0) (var 1)) (R₂ (var 0) (var 1)) * sg (var 1)
/-- Solutions have `c ≤ 2b`. -/
abbrev β₂ : PTm 1 := succ (two * var 0)

theorem inst2_χ₂ (a b : PTm n) : inst2 χ₂ a b = eqb (L₂ a b) (R₂ a b) * sg b := by
  simp [inst2]

abbrev Θ₂ : List (Fm PTm 2) := [B ≐ succ (pred B), eqb (L₂ A B) (R₂ A B) * sg B ≐ one]

/-- `c ∸ (2b + 1)`. -/
abbrev D₂ : PTm 2 := monus A (succ (two * B))

theorem hyps₂ : Descent.Hyps χ₂ β₂ H G where
  h01 := by rw [inst2_χ₂]; exact chi01 _ _ _
  h0 := by rw [inst2_χ₂]; exact chi_zero _ _
  hb := by
    rw [inst2_χ₂]
    simp only [inst1, ConciseIPRA.PTm.subst_succ, PTm.subst_mul, Syn.subst_var,
      Matrix.cons_val_zero, ConciseIPRA.PTm.subst_zero]
    have e := eq_of_chi (Prf.hyp0 :
      ([eqb (L₂ A B) (R₂ A B) * sg B ≐ one] : List (Fm PTm 2)) ⊢[PRAAx] _)
    ipra_cases (lt_or_le (two * B) A) as hA with [e]
    · have e' : (lt (two * B) A :: [eqb (L₂ A B) (R₂ A B) * sg B ≐ one]) ⊢[PRAAx]
          L₂ (succ (two * B) + D₂) B ≐ R₂ (succ (two * B) + D₂) B := by
        refine withEq e fun e₁ => withEq (eq_add_of_le hA) fun e₂ => ?_
        apply deriveNat; ipra_simps; rw [e₂] at e₁; linear_combination e₁
      have bad : (lt (two * B) A :: [eqb (L₂ A B) (R₂ A B) * sg B ≐ one]) ⊢[PRAAx] le one zero := by
        ipra_le! with [e']
      exact lt_zero_absurd _ bad
    · exact lt_succ_of_le hA
  hstep := by
    rw [inst2_χ₂, inst2_χ₂]
    have e : Θ₂ ⊢[PRAAx] L₂ A B ≐ R₂ A B := eq_of_chi Prf.hyp1
    have hb : Θ₂ ⊢[PRAAx] B ≐ succ (pred B) := Prf.hyp0
    ipra_cases (even_or_odd B) as hB with [e, hb]
    · ipra_cases (even_or_odd A) as hA with [e, hb, hB]
      · have hg := half_lt hb hB
        have e' : ((A ≐ two * H) :: (B ≐ two * G) :: Θ₂) ⊢[PRAAx] L₂ H G ≐ R₂ H G := by
          refine double_cancel (double_cancel (double_cancel ?_))
          refine withEq e fun e₀ => withEq hA fun e₁ => withEq hB fun e₂ => ?_
          apply deriveNat; ipra_simps; rw [e₁, e₂] at e₀; linear_combination e₀
        exact .andI (chi_of e' hg.andE₁) hg.andE₂
      · exact even_odd_absurd _ (num 12 * (G * G) * H + num 6 * (G * G))
          (num 4 * (G * G * G) + num 4 * (H * H * H) + num 6 * (H * H) + num 3 * H) e
          (by par_ring) (by par_ring)
    · ipra_cases (even_or_odd A) as hA with [e, hb, hB]
      · exact even_odd_absurd _ (num 12 * (G * G) * H + num 12 * G * H + num 3 * H)
          (num 4 * (G * G * G) + num 6 * (G * G) + num 3 * G + num 4 * (H * H * H)) e
          (by par_ring) (by par_ring)
      · exact odd_even_absurd _ (num 12 * (G * G) * H + num 6 * (G * G) + num 12 * G * H
            + num 6 * G + num 3 * H + num 1)
          (num 4 * (G * G * G) + num 6 * (G * G) + num 3 * G + num 4 * (H * H * H)
            + num 6 * (H * H) + num 3 * H + num 1) e (by par_ring) (by par_ring)

/-- `3cb² = c³ + b³ → b = 0`. -/
abbrev nonposFormula : Fm PTm 2 := (L₂ A B ≐ R₂ A B) ⟶ (B ≐ zero)

theorem nonpos_root : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 nonposFormula :=
  root_of_descent hyps₂ (inst2_χ₂ A B)

end Nonpos

end LeanProofs.IPRA.Algebra.TrisectionCubic
