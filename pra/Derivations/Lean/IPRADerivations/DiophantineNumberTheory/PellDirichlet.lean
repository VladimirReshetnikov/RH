import IPRADerivations.DiophantineNumberTheory.PellCFStep
import IPRADerivations.Core.Pigeonhole

/-!
# The finite Dirichlet construction for `√D`

Packet: `diophantine-number-theory/pell_ipra_2026-11-15`, Lemma `lem:dirichlet`. For `D, Q ≥ 1`, with
`t_j = ⌊√(D j²)⌋`, `w_j = ⌊√(D Q² j²)⌋` and the bins `b_j = w_j − Q t_j < Q`, the pigeonhole principle
(`Core/Pigeonhole`) gives `i < j ≤ Q` with `b_i = b_j`; then `q = j − i`, `p = t_j − t_i` satisfy
  `1 ≤ q ≤ Q`, `1 ≤ p ≤ D q`, and `|p − q√D| < 1/Q`,
the last cleared into integer squares as `(Qq)² D < (Qp + 1)²` and `(Qp ∸ 1)² < (Qq)² D`.

The irrational errors `j√D − t_j` are never formed. The comparisons are combined by the integer
square-root subadditivity `sqrt_add_le`/`sqrt_add_lt`: from `u² ≤ v² D` and `b² ≤ d² D` follows
`(u + b)² ≤ (v + d)² D` (since `(ub)² ≤ (v d D)²`), and the strict dual.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.PellDirichlet

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (le_of_sq_le)
open LeanProofs.IPRA.Geometry.HypercubeSplit (le_cancel_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.PellCFStep (lt_of_sq_lt pos_of_le_one one_le_of_pos le_add_monus_l)
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Square roots -/

/-- `x² ≤ N` gives `x ≤ ⌊√N⌋`. -/
theorem le_isqrt {x N : PTm n} (h : Γ ⊢[PRAAx] le (x * x) N) : Γ ⊢[PRAAx] le x (isqrt N) :=
  Isqrt.le_of_sq_le h

/-- Subadditivity of square roots: `u ≤ v√D`, `b ≤ d√D` give `u + b ≤ (v + d)√D`. -/
theorem sqrt_add_le {u v b d D : PTm n} (h₁ : Γ ⊢[PRAAx] le (u * u) (v * v * D)) (h₂ : Γ ⊢[PRAAx] le (b * b) (d * d * D)) :
    Γ ⊢[PRAAx] le ((u + b) * (u + b)) ((v + d) * (v + d) * D) := by
  have x : Γ ⊢[PRAAx] le (u * b) (v * d * D) :=
    le_of_sq_le (le_congr (by ipra_ring) (by ipra_ring) (le_mul_mono h₁ h₂))
  ipra_le sl h₁ + 2 * sl x + sl h₂

/-- The strict dual: `v√D ≤ u`, `d√D < b` give `(v + d)√D < u + b`. -/
theorem sqrt_add_lt {u v b d D : PTm n} (h₁ : Γ ⊢[PRAAx] le (v * v * D) (u * u)) (h₂ : Γ ⊢[PRAAx] lt (d * d * D) (b * b)) :
    Γ ⊢[PRAAx] lt ((v + d) * (v + d) * D) ((u + b) * (u + b)) := by
  have x : Γ ⊢[PRAAx] le (v * d * D) (u * b) :=
    le_of_sq_le (le_congr (by ipra_ring) (by ipra_ring) (le_mul_mono h₁ (le_of_lt h₂)))
  ipra_le sl h₁ + 2 * sl x + sl h₂

/-! ## The bins -/

/-- `t_j = ⌊√(D j²)⌋` and `w_j = ⌊√(D Q² j²)⌋`, over `0 = j`, `1 = ⟨D, Q⟩`. -/
abbrev tB : PTm 2 := isqrt (fstT (var 1) * (var 0 * var 0))
abbrev wB : PTm 2 := isqrt (fstT (var 1) * (sndT (var 1) * sndT (var 1)) * (var 0 * var 0))
abbrev bB : PTm 2 := monus wB (sndT (var 1) * tB)

abbrev tj (D j : PTm n) : PTm n := isqrt (D * (j * j))
abbrev wj (D Q j : PTm n) : PTm n := isqrt (D * (Q * Q) * (j * j))

theorem bB_at (j D Q : PTm n) : Γ ⊢[PRAAx] inst2 bB j (pairT D Q) ≐ monus (wj D Q j) (Q * tj D j) := by
  ipra_congr (monus (wj (var 1) (var 2) (var 0)) (var 2 * tj (var 1) (var 0)) : PTm 3)
    with [.eqRefl j, fst_pair D Q, snd_pair D Q] using [inst2]

/-- `Q t_j ≤ w_j < Q (t_j + 1)`. -/
theorem w_bounds {Q : PTm n} (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (D j : PTm n) :
    Γ ⊢[PRAAx] le (Q * tj D j) (wj D Q j) ⋏ lt (wj D Q j) (Q * succ (tj D j)) := by
  have hQ1 := one_le_of_pos hQ
  refine .andI (le_isqrt (by ipra_le 𝔞 Q * 𝔞 Q * sl (isqrt_le (D * (j * j))))) (lt_of_sq_lt ?_)
  ipra_le sl (isqrt_le (D * (Q * Q) * (j * j))) + 𝔞 Q * 𝔞 Q * sl (lt_isqrt_succ_sq (D * (j * j))) +
    sl hQ1 * sl hQ1 + 2 * sl hQ1

/-! ## The construction -/

/-- The colliding indices `i < j ≤ Q` from the pigeonhole principle, and `q = j − i`, `p = t_j − t_i`. -/
abbrev Iz (D Q : PTm n) : PTm n := Pigeonhole.phpI bB Q (pairT D Q)
abbrev Jz (D Q : PTm n) : PTm n := Pigeonhole.phpJ bB Q (pairT D Q)
abbrev dq (D Q : PTm n) : PTm n := monus (Jz D Q) (Iz D Q)
abbrev dp (D Q : PTm n) : PTm n := monus (tj D (Jz D Q)) (tj D (Iz D Q))

/-- `lem:dirichlet`: `1 ≤ q ≤ Q`, `1 ≤ p ≤ D q`, and `|p − q√D| < 1/Q`, cleared:
`(Qq)² D < (Qp + 1)²` and `(Qp ∸ 1)² < (Qq)² D`. -/
theorem dirichlet {D Q : PTm n} (hD : Γ ⊢[PRAAx] D ≐ succ (pred D)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] le one (dq D Q) ⋏ (le (dq D Q) Q ⋏ (le one (dp D Q) ⋏ (le (dp D Q) (D * dq D Q) ⋏
      (lt (Q * dq D Q * (Q * dq D Q) * D) ((Q * dp D Q + one) * (Q * dp D Q + one)) ⋏
       lt (monus (Q * dp D Q) one * monus (Q * dp D Q) one) (Q * dq D Q * (Q * dq D Q) * D))))) := by
  -- Every bin is below `Q`.
  have hr : Γ ⊢[PRAAx] Permutation.rangeAll bB Q (pairT D Q) := by
    refine .allI ?_; rw [shift_pairT]
    have wb := w_bounds (Common.pos_shift hQ) (Syn.shift D) (var 0)
    ipra_le sl wb.andE₂ with natEq (eq_add_of_le wb.andE₁) - natEq (bB_at (var 0) (Syn.shift D) (Syn.shift Q))
  have ph := Pigeonhole.pigeonhole (S := bB) hr
  -- `J = I + q`, `t_J = t_I + p`, `w_J = w_I + Q p`.
  have eJ := eq_add_of_le (le_of_lt ph.andE₁)
  have hq1 : Γ ⊢[PRAAx] le one (dq D Q) := by ipra_le sl ph.andE₁ with natEq eJ
  have htm : Γ ⊢[PRAAx] le (tj D (Iz D Q)) (tj D (Jz D Q)) :=
    le_isqrt (le_trans (isqrt_le _) (le_mul_mono (le_refl D) (le_mul_mono (le_of_lt ph.andE₁) (le_of_lt ph.andE₁))))
  have bI := (bB_at (Γ := Γ) (Iz D Q) D Q).eqSymm.eqTrans (ph.andE₂.andE₂.eqTrans (bB_at _ _ _))
  have eW : Γ ⊢[PRAAx] wj D Q (Jz D Q) ≐ wj D Q (Iz D Q) + Q * dp D Q := by
    ipra_lc natEq (eq_add_of_le (w_bounds hQ D (Jz D Q)).andE₁) -
      natEq (eq_add_of_le (w_bounds hQ D (Iz D Q)).andE₁) + 𝔞 Q * natEq (eq_add_of_le htm) - natEq bI
  -- Square-root facts at `I` and `J`, in the form `x² ≤ y² D`.
  have sqI : Γ ⊢[PRAAx] le (wj D Q (Iz D Q) * wj D Q (Iz D Q)) (Q * Iz D Q * (Q * Iz D Q) * D) :=
    le_congr (.eqRefl _) (by ipra_ring) (isqrt_le _)
  have ltI : Γ ⊢[PRAAx] lt (Q * Iz D Q * (Q * Iz D Q) * D) ((wj D Q (Iz D Q) + one) * (wj D Q (Iz D Q) + one)) :=
    lt_congr (by ipra_ring) (.eqRefl _) (lt_isqrt_succ_sq _)
  have sqJ : Γ ⊢[PRAAx] le (wj D Q (Jz D Q) * wj D Q (Jz D Q)) (Q * Jz D Q * (Q * Jz D Q) * D) :=
    le_congr (.eqRefl _) (by ipra_ring) (isqrt_le _)
  have ltJ : Γ ⊢[PRAAx] lt (Q * Jz D Q * (Q * Jz D Q) * D) ((wj D Q (Jz D Q) + one) * (wj D Q (Jz D Q) + one)) :=
    lt_congr (by ipra_ring) (.eqRefl _) (lt_isqrt_succ_sq _)
  have eQJ : Γ ⊢[PRAAx] Q * dq D Q + Q * Iz D Q ≐ Q * Jz D Q := by ipra_lc -𝔞 Q * natEq eJ
  -- The upper error bound.
  have hU : Γ ⊢[PRAAx] lt (Q * dq D Q * (Q * dq D Q) * D) ((Q * dp D Q + one) * (Q * dp D Q + one)) := by
    refine .orE (lt_or_le (Q * dq D Q * (Q * dq D Q) * D) ((Q * dp D Q + one) * (Q * dp D Q + one))) Prf.hyp0 ?_
    ipra_branch hle with [sqI, eW, eQJ, ltJ]
    refine (fun e => le_lt_absurd _ (le_congr (congrMul e e) (congrMul (congrMul eQJ eQJ) (.eqRefl _))
      (sqrt_add_le hle sqI)) ltJ) ?_
    ipra_lc -natEq eW
  -- `p ≥ 1`.
  have hqq : Γ ⊢[PRAAx] Q * dq D Q * (Q * dq D Q) * D ≐ succ (pred (Q * dq D Q * (Q * dq D Q) * D)) :=
    pos_mul (pos_mul (pos_mul hQ (pos_of_le_one hq1)) (pos_mul hQ (pos_of_le_one hq1))) hD
  have hp1 : Γ ⊢[PRAAx] le one (dp D Q) := by
    refine one_le_of_pos (.orE (zero_or_succ (dp D Q)) ?_ Prf.hyp0)
    ipra_branch hp0 with [hU, hqq]
    refine not_succ_le_self (Q * dq D Q * (Q * dq D Q) * D) _
      (le_trans (lt_congr (.eqRefl _) ?_ hU) (one_le_of_pos hqq))
    ipra_lc (𝔞 Q * 𝔞 Q * 𝔞 (dp D Q) + 2 * 𝔞 Q) * natEq hp0
  -- The lower error bound.
  have hQp := pos_mul hQ (pos_of_le_one hp1)
  have hg : Γ ⊢[PRAAx] monus (Q * dp D Q) one ≐ pred (Q * dp D Q) :=
    (congrMonus hQp (.eqRefl _)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))
  have hL : Γ ⊢[PRAAx] lt (monus (Q * dp D Q) one * monus (Q * dp D Q) one) (Q * dq D Q * (Q * dq D Q) * D) := by
    refine lt_congr (congrMul hg.eqSymm hg.eqSymm) (.eqRefl _)
      (.orE (lt_or_le (pred (Q * dp D Q) * pred (Q * dp D Q)) (Q * dq D Q * (Q * dq D Q) * D)) Prf.hyp0 ?_)
    ipra_branch hle with [ltI, sqJ, eW, eQJ, hQp]
    refine (fun e => le_lt_absurd _ sqJ (lt_congr (congrMul (congrMul eQJ eQJ) (.eqRefl _)) (congrMul e e)
      (sqrt_add_lt hle ltI))) ?_
    ipra_lc -natEq eW - natEq hQp
  -- `p ≤ D q`.
  have hpD : Γ ⊢[PRAAx] le (dp D Q) (D * dq D Q) := by
    have l : Γ ⊢[PRAAx] lt (monus (Q * dp D Q) one) (Q * dq D Q * D) :=
      lt_of_sq_lt (by ipra_le sl hL + 𝔞 (Q * dq D Q * (Q * dq D Q) * D) * sl (one_le_of_pos hD))
    exact le_cancel_pos hQ (by ipra_le sl l + sl (le_add_monus_l (Q * dp D Q) one))
  have hqQ : Γ ⊢[PRAAx] le (dq D Q) Q := by ipra_le sl ph.andE₂.andE₁ + 𝔞 (Iz D Q) with natEq eJ
  exact .andI hq1 (.andI hqQ (.andI hp1 (.andI hpD (.andI hU hL))))

end LeanProofs.IPRA.DiophantineNumberTheory.PellDirichlet
