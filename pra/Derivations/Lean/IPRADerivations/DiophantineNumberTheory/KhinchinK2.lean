import IPRADerivations.DiophantineNumberTheory.KhinchinK2Step
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics

/-!
# The divergent Khinchin theorem (K2), end to end (`hurwitz_khinchin_ipra`)

Packet: `diophantine-number-theory/hurwitz_khinchin_ipra`, `khinchin.tex`, (K2): "Suppose `ψ` is nonincreasing and a
unit-tail modulus `D` satisfies `D(s) ≥ s`, `Σ_{q=s}^{D(s)} ψ(q) ≥ 1` (K-D). There is a primitive recursive
construction … that takes `N ≥ 1` and `m ≥ 0` and returns … `|[0,1] ∖ U(N,m)| < 2^{-m}`", proved in §"Amplification
by the finitely many residual gaps": "Set `b₀ = 16384`. Start with the empty union `U₀` … After `T = b₀(m+1)`
stages we therefore have `R_T ≤ 2^{-(m+1)} < 2^{-m}`."

Here `ψ(q) = Ψ(q, x)/C` with a natural-valued numerator body `Ψ`, denominator `C ≥ 1`, monotonicity `monoF` and
the modulus `D` as a body `Dm` with (K-D) cleared (`kdF`: `C + Σ_{q<s} Ψ ≤ Σ_{q<D(s)+1} Ψ` for `s ≥ 1`;
`D(s) ≥ s` is not needed). The construction is one primitive recursion on the round `j`, with parameter
`P = ⟨N, ⟨C, x⟩⟩` and state `S_j = ⟨p_j, c_j⟩`:

* the coarse grid of round `j` has `G_j = p_j + 1` cells, `c_j` is the binary code of their residual bits
  (`G_0 = 1`, `c_0 = 1`: the whole interval is uncovered);
* round `j` places the block of `KhinchinK2Widths.cell_cover` in every cell (with `K₀ = 512 G_j + N`, so all
  denominators exceed `2^{K₀−2} ≥ N`) and refines every cell into `r_j` fine cells
  (`KhinchinK2Step.nextS`): `G_{j+1} = r_j G_j` and `c_{j+1}` codes the fine cells missed by all blocks so far;
* `resK j P = Σ_{g<G_j} w_g` counts the uncovered cells of the grid `gridK j P = G_j`, so the residual measure
  `|[0,1] ∖ U_j|` is at most `resK / gridK` (the block intervals have endpoints on the fine grid).

Results:

* `step_ineq`: `16384^{j+1} ρ_{j+1} ≤ 16383^{j+1} G_{j+1}` from the same at `j` (`KhinchinK2Step.round_step`,
  `G_{j+1} = r_j G_j`);
* `inv_all`: `16384^j ρ_j ≤ 16383^j G_j` for every round `j` (one QF induction);
* `khinchin_k2`: after `T = 16384 (m+1)` rounds, `2^{m+1} ρ_T ≤ G_T`, i.e. `|[0,1] ∖ U| ≤ 2^{−(m+1)}`
  (the binomial bound `KhinchinAmplify.half_bound` raised to the power `m+1`, then cancelling `16384^T`);
* `khinchin_k2_strict`: `2^m ρ_T < G_T`, i.e. the packet's `|[0,1] ∖ U(N, m)| < 2^{−m}`.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.KhinchinK2

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code dg_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.KhinchinAmplify (half_bound pow_amp)
open LeanProofs.IPRA.DiophantineNumberTheory.KhinchinK2Widths (monoF kdF subst_monoF subst_kdF mono_shift
  pos_of_one wbK)
open LeanProofs.IPRA.DiophantineNumberTheory.KhinchinK2Step (rr xr tB evB inst2_evB two_pos round_step hr_r)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Transport of the hypotheses on `ψ` -/

theorem monoF_congr (Ψ : PTm 2) {x x' : PTm n} (e : Γ ⊢[PRAAx] x' ≐ x) (h : Γ ⊢[PRAAx] monoF Ψ x) :
    Γ ⊢[PRAAx] monoF Ψ x' := by
  have a := mono_shift Ψ h (var 0)
  unfold monoF
  ipra_enter with [e]
  ipra_transport a with [e.eqSymm]

theorem kdF_congr (Ψ Dm : PTm 2) {C C' x x' : PTm n} (eC : Γ ⊢[PRAAx] C' ≐ C) (ex : Γ ⊢[PRAAx] x' ≐ x)
    (h : Γ ⊢[PRAAx] kdF Ψ Dm C x) : Γ ⊢[PRAAx] kdF Ψ Dm C' x' := by
  unfold kdF at h ⊢
  have a := h.allOpen
  ipra_enter [hs] with [eC, ex]
  ipra_transport (Prf.impE a.wk hs) with [eC.eqSymm, ex.eqSymm]

/-! ## The construction -/

/-- The next state `⟨p', c'⟩`: `p' + 1 = r (p + 1)` fine cells, `c'` the code of their residual bits. -/
def nextS (Ψ Dm : PTm 2) (p c N C x : PTm n) : PTm n :=
  pairT (pred (rr Dm p N C x * succ p))
    (code (tB (wbK Ψ)) (rr Dm p N C x * succ p) two (pairT c (xr Dm p N C x)))

ipra_subst nextS [xr, LeanProofs.IPRA.DiophantineNumberTheory.KhinchinRoundWrapper.px, subst_ap2]

/-- The round step as a body over `0 = j`, `1 = S_j`, `2 = P = ⟨N, ⟨C, x⟩⟩`. -/
def stepB (Ψ Dm : PTm 2) : PTm 3 :=
  nextS Ψ Dm (fstT (var 1)) (sndT (var 1)) (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2)))

/-- The initial state: one cell, uncovered. -/
def baseB : PTm 1 := pairT zero one

/-- The state `S_j` after `j` rounds. -/
def Sk (Ψ Dm : PTm 2) (j P : PTm n) : PTm n := ap2 (rec2 baseB (stepB Ψ Dm)) j P

/-- The uncovered cells after `j` rounds: `ρ_j = Σ_{g<G_j} w_g`. -/
def resK (Ψ Dm : PTm 2) (j P : PTm n) : PTm n := ap2 (sumF evB) (succ (fstT (Sk Ψ Dm j P))) (sndT (Sk Ψ Dm j P))

/-- The grid after `j` rounds: `G_j` cells. -/
def gridK (Ψ Dm : PTm 2) (j P : PTm n) : PTm n := succ (fstT (Sk Ψ Dm j P))

/-- The amplification invariant `16384^j ρ_j ≤ 16383^j G_j`. -/
def invF (Ψ Dm : PTm 2) (j P : PTm n) : Fm PTm n :=
  le (pw (succ (num 16383)) j * resK Ψ Dm j P) (pw (num 16383) j * gridK Ψ Dm j P)

ipra_subst Sk [subst_ap2]

ipra_subst resK [subst_ap2]

ipra_subst gridK

ipra_subst invF [subst_ap2]

theorem S_zero (Ψ Dm : PTm 2) (P : PTm n) : Γ ⊢[PRAAx] Sk Ψ Dm zero P ≐ pairT zero one := by
  simpa [baseB, Sk] using rec2_zero (Γ := Γ) baseB (stepB Ψ Dm) P

theorem S_succ (Ψ Dm : PTm 2) (j P : PTm n) :
    Γ ⊢[PRAAx] Sk Ψ Dm (succ j) P ≐
      nextS Ψ Dm (fstT (Sk Ψ Dm j P)) (sndT (Sk Ψ Dm j P)) (fstT P) (fstT (sndT P)) (sndT (sndT P)) := by
  simpa [stepB, Sk] using rec2_succ (Γ := Γ) baseB (stepB Ψ Dm) j P

/-! ## The invariant -/

/-- Round `0`: `ρ_0 ≤ G_0 = 1`. -/
theorem base_ineq (Ψ Dm : PTm 2) {S : PTm n} (hS : Γ ⊢[PRAAx] S ≐ pairT zero one) :
    Γ ⊢[PRAAx] le (pw (succ (num 16383)) zero * ap2 (sumF evB) (succ (fstT S)) (sndT S))
      (pw (num 16383) zero * succ (fstT S)) := by
  let _ := Ψ; let _ := Dm
  have ef0 := hS.fstE
  have eA0 : Γ ⊢[PRAAx] ap2 (sumF evB) (succ (fstT S)) (sndT S) ≐ ap2 (sumF evB) zero one + inst2 evB zero one :=
    (congrAp2 (sumF evB) (congrSucc ef0) hS.sndE).eqTrans (sum_succ evB zero one)
  have hd : Γ ⊢[PRAAx] lt (inst2 evB zero one) two := by rw [inst2_evB]; exact dg_lt two_pos zero one
  ipra_le sl hd with (𝔞 (fstT S) + 1) * natEq (pw_zero (num 16383)) + natEq ef0 -
    𝔞 (ap2 (sumF evB) (succ (fstT S)) (sndT S)) * natEq (pw_zero (succ (num 16383))) -
    natEq eA0 - natEq (sum_zero (Γ := Γ) evB one)

/-- One round of the invariant. -/
theorem step_ineq (Ψ Dm : PTm 2) {j p c N C x S' : PTm n}
    (hS' : Γ ⊢[PRAAx] S' ≐ nextS Ψ Dm p c N C x) (hC : Γ ⊢[PRAAx] le one C) (hmono : Γ ⊢[PRAAx] monoF Ψ x)
    (hKD : Γ ⊢[PRAAx] kdF Ψ Dm C x)
    (IH : Γ ⊢[PRAAx] le (pw (succ (num 16383)) j * ap2 (sumF evB) (succ p) c) (pw (num 16383) j * succ p)) :
    Γ ⊢[PRAAx] le (pw (succ (num 16383)) (succ j) * ap2 (sumF evB) (succ (fstT S')) (sndT S'))
      (pw (num 16383) (succ j) * succ (fstT S')) := by
  have RS := round_step Ψ Dm (p := p) (c := c) (N := N) hC hmono hKD
  have ef := Prf.fstE hS'
  have hN : Γ ⊢[PRAAx] rr Dm p N C x * succ p ≐ succ (pred (rr Dm p N C x * succ p)) :=
    pos_of_one (by ipra_pos [hr_r (Γ := Γ) Dm (p := p) (N := N) (x := x) hC])
  have eR := natEq (congrAp2 (sumF evB) (congrSucc ef) (Prf.sndE hS'))
  have eG := natEq ((congrSucc ef).eqTrans hN.eqSymm)
  ipra_le 𝔞 (pw (succ (num 16383)) j) * sl RS + 16383 * 𝔞 (rr Dm p N C x) * sl IH with
    (𝔞 (fstT S') + 1) * natEq (pw_succ (num 16383) j) + 16383 * 𝔞 (pw (num 16383) j) * eG -
      𝔞 (ap2 (sumF evB) (succ (fstT S')) (sndT S')) * natEq (pw_succ (succ (num 16383)) j) -
      16384 * 𝔞 (pw (succ (num 16383)) j) * eR

/-- The invariant for every round, with the hypotheses on the decoded parameters. -/
theorem inv_all (Ψ Dm : PTm 2) {P : PTm n} (hC : Γ ⊢[PRAAx] le one (fstT (sndT P)))
    (hmono : Γ ⊢[PRAAx] monoF Ψ (sndT (sndT P))) (hKD : Γ ⊢[PRAAx] kdF Ψ Dm (fstT (sndT P)) (sndT (sndT P))) :
    Γ ⊢[PRAAx] Fm.all (invF Ψ Dm (var 0) (Syn.shift P)) := by
  ipra_qfind (le_QF _ _) [subst_invF]
  · exact base_ineq Ψ Dm (S_zero Ψ Dm P)
  · ipra_step [ih] with [hC, hmono, hKD] using [subst_monoF, subst_kdF]
    exact step_ineq Ψ Dm (S_succ Ψ Dm (var 0) (Syn.shift P)) hC hmono hKD ih

/-! ## (K2) -/

/-- **(K2), divergent Khinchin**: for nonincreasing `ψ = Ψ(·, x)/C` with a unit-tail modulus, after
`T = 16384 (m+1)` rounds the uncovered part of the final grid is at most `2^{−(m+1)}`:
`2^{m+1} ρ_T ≤ G_T`. -/
theorem khinchin_k2 (Ψ Dm : PTm 2) {N C x : PTm n} (m : PTm n) (hC : Γ ⊢[PRAAx] le one C)
    (hmono : Γ ⊢[PRAAx] monoF Ψ x) (hKD : Γ ⊢[PRAAx] kdF Ψ Dm C x) :
    Γ ⊢[PRAAx] le (pw two (succ m) * resK Ψ Dm (succ (num 16383) * succ m) (pairT N (pairT C x)))
      (gridK Ψ Dm (succ (num 16383) * succ m) (pairT N (pairT C x))) := by
  have e1 : Γ ⊢[PRAAx] sndT (pairT N (pairT C x)) ≐ pairT C x := snd_pair _ _
  have inv := inv_all Ψ Dm (le_congr (.eqRefl _) e1.fstE.eqSymm hC) (monoF_congr Ψ e1.sndE hmono)
    (kdF_congr Ψ Dm e1.fstE e1.sndE hKD)
  have hT : Γ ⊢[PRAAx] invF Ψ Dm (succ (num 16383) * succ m) (pairT N (pairT C x)) := by
    simpa [subst_invF] using Prf.allE (succ (num 16383) * succ m) inv
  unfold invF at hT
  have pd := le_congr (congrMul (.eqRefl _) (AnalyticNumberTheory.RSA.pw_mul (num 16383) (succ (num 16383)) (succ m)))
    (AnalyticNumberTheory.RSA.pw_mul (succ (num 16383)) (succ (num 16383)) (succ m))
    (pow_amp (le_of_lt (half_bound (Γ := Γ) (num 16383))) (succ m))
  have hB : Γ ⊢[PRAAx] le (pw (succ (num 16383)) (succ (num 16383) * succ m) *
        (pw two (succ m) * resK Ψ Dm (succ (num 16383) * succ m) (pairT N (pairT C x))))
      (pw (succ (num 16383)) (succ (num 16383) * succ m) *
        gridK Ψ Dm (succ (num 16383) * succ m) (pairT N (pairT C x))) := by
    ipra_le! with [hT, pd]
  exact mul_le_cancel_at (DiophantineNumberTheory.FLTMultiples.pw_pos (Γ := Γ) (num 16383) _) hB

/-- **(K2)** in the packet's form `|[0,1] ∖ U(N, m)| < 2^{−m}`: `2^m ρ_T < G_T`. -/
theorem khinchin_k2_strict (Ψ Dm : PTm 2) {N C x : PTm n} (m : PTm n) (hC : Γ ⊢[PRAAx] le one C)
    (hmono : Γ ⊢[PRAAx] monoF Ψ x) (hKD : Γ ⊢[PRAAx] kdF Ψ Dm C x) :
    Γ ⊢[PRAAx] lt (pw two m * resK Ψ Dm (succ (num 16383) * succ m) (pairT N (pairT C x)))
      (gridK Ψ Dm (succ (num 16383) * succ m) (pairT N (pairT C x))) := by
  have h := khinchin_k2 Ψ Dm (N := N) m hC hmono hKD
  have hG : Γ ⊢[PRAAx] le one (gridK Ψ Dm (succ (num 16383) * succ m) (pairT N (pairT C x))) := by
    unfold gridK; ipra_pos
  ipra_cases (lt_or_le (pw two m * resK Ψ Dm (succ (num 16383) * succ m) (pairT N (pairT C x))) one) as h0 with [h, hG]
  · exact lt_of_lt_of_le h0 hG
  · let Θ := le one (pw two m * resK Ψ Dm (succ (num 16383) * succ m) (pairT N (pairT C x))) :: Γ
    have e' : Θ ⊢[PRAAx] pw two (succ m) ≐ pw two m * two := pw_succ two m
    ipra_le! with [h, h0, e']

end LeanProofs.IPRA.DiophantineNumberTheory.KhinchinK2
