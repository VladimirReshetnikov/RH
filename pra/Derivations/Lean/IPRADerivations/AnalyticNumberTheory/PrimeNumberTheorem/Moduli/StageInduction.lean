import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.StageAdvance
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PNTThresholds
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# The finite induction over stages (`pnt_ipra_constructive_2026-11-14`, §"The induction predicate is a bounded
finite check")

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `contraction.tex`: "Induction on the assertion
'for every `x ≥ P_j`' would not be an instance of quantifier-free induction. Instead, fix a final integer ceiling
`X` … The stage predicate is the Boolean conjunction, over the finite set of integers `P_j ≤ n ≤ X` …". Here the
stage predicate is the bounded formula `ContractionSplit.Stage X (2^{s_j}) D A_j K L` (all `m ≤ X` with
`m ≥ 2^{s_j}`), and the induction on `j` is `Foundations.BoundedSyntaxInduction.induction`, i.e. the
quantifier-free induction on its compiled bit.

With `q = p + 1`, `D = 2^{20} q³` (`PNTThresholds.Dq`):

* levels `A_j = 4D − 3j` (`Aj`), down to `A_J ≥ A_min = 2^{20} q²` at `J = ⌊(4D − A_min)/3⌋` (`Jst`); at every
  level `A ≥ A_min` the block condition `576 D P ≤ A²` holds (`ap_bound`, `A³ ≥ 2^{60}q⁶ ≥ 78336 D²`);
* exponents `s_0 = D + 1600`, `s_{j+1} = 2(s_j + P_j(c_j + 1)) + 2` (`sT`, `StageAdvance.sN`), with
  `1600 D ≤ 2^{s_j}` (`z_bound`, `s_ge`);
* the base stage `A_0 = 4D` from `con:global` (`HarmonicChebyshev.psi_le`: `ψ(m) ≤ 4Fm`), `stage_base`;
* `stages`: the stage bound with `A_J` from `2^{s_J}` to `X`, for every ceiling `X` and mesh/denominator sizes.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.StageInduction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt psi_le)
open LeanProofs.IPRA.AnalyticNumberTheory.StepAt (Pq Pq_scaled_upper stage_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.StageAdvance (sN stage_advance p4_mono StageSizeBounds stage_index_le le_sN shift_one_le)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTThresholds (Dq J_spec)
open LeanProofs.IPRA.AnalyticNumberTheory.FourthRootSum (Q4)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (cancel_pos)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Levels -/

/-- `A_j = 4D − 3j`. -/
def Aj (j D : PTm n) : PTm n := monus (num 4 * D) (num 3 * j)

ipra_subst Aj

/-- `A_min = 2^{20} q²`. -/
abbrev Amin (p : PTm n) : PTm n := num 1048576 * (succ p * succ p)

/-- `J = ⌊(4D − A_min)/3⌋`. -/
abbrev Jst (p : PTm n) : PTm n := quo (monus (num 4 * Dq p) (Amin p)) (num 3)

/-- Division by three gives the exact cutoff and the remaining level above `A_min`. -/
theorem cutoff_division (p : PTm n) :
    let r := rem (monus (num 4 * Dq p) (Amin p)) (num 3)
    Γ ⊢[PRAAx] (num 4 * Dq p ≐ num 3 * Jst p + (Amin p + r)) ⋏ le r two := by
  have dm := div_mod_at (Γ := Γ) (x := monus (num 4 * Dq p) (Amin p)) (y := num 3) (c := two) (.eqRefl _)
  exact .andI (by ipra_lc natEq (eq_add_of_le (le_of_eq_add (J_spec p))) + natEq dm.andE₁) (Order.le_of_lt_succ dm.andE₂)

/-- At every level `A ≥ A_min`: `576 D P ≤ A²`. -/
theorem ap_bound {p A : PTm n} (hA : Γ ⊢[PRAAx] le (Amin p) A) (hA4 : Γ ⊢[PRAAx] le A (two * (two * Dq p))) :
    Γ ⊢[PRAAx] le (num 576 * Dq p * Pq (Dq p) A) (A * A) := by
  have hA1 := le_trans (Common.one_le_mul _ _ (by ipra_le 1048575)
    (Common.one_le_mul _ _ (Common.one_le_succ p) (Common.one_le_succ p))) hA
  have period : Γ ⊢[PRAAx] le (A * Pq (Dq p) A) (num 136 * Dq p) := by ipra_le sl (Pq_scaled_upper (D := Dq p) hA1) + 10 * sl hA4
  have cube := le_mul_mono (sq_le_sq hA) hA
  have scale : Γ ⊢[PRAAx] Amin p * Amin p * Amin p ≐ num 1048576 * (Dq p * Dq p) := by ipra_ring
  exact cancel_pos hA1 (by ipra_le 576 * 𝔞 (Dq p) * sl period + sl cube + 970240 * 𝔞 (Dq p * Dq p) with natEq scale)

/-- For `j < J`: `A_j ≥ A_min + 3`, `A_j ≤ 4D` and `A_j − 3 ≤ A_{j+1}`. -/
theorem level_facts {p j : PTm n} (hj : Γ ⊢[PRAAx] le (succ j) (Jst p)) :
    Γ ⊢[PRAAx] le (num 3 + Amin p) (Aj j (Dq p)) ⋏
      (le (Aj j (Dq p)) (two * (two * Dq p)) ⋏ le (monus (Aj j (Dq p)) (num 3)) (Aj (succ j) (Dq p))) := by
  have cut := (cutoff_division (Γ := Γ) p).andE₁; have q := le_scale (num 3) hj
  have h3 := le_trans q (le_of_eq_add cut)
  have f1 := natEq (eq_add_of_le (le_trans (by ipra_le 3 : Γ ⊢[PRAAx] le (num 3 * j) (num 3 * succ j)) h3))
  have f2 := natEq (eq_add_of_le h3)
  have hlo : Γ ⊢[PRAAx] le (num 3 + Amin p) (Aj j (Dq p)) := by
    unfold Aj; ipra_le sl q + 𝔞 (rem (monus (num 4 * Dq p) (Amin p)) (num 3)) with natEq cut - f1
  have f3 := natEq (eq_add_of_le (le_trans (le_add_right (num 3) (Amin p)) hlo))
  exact .andI hlo (.andI (by unfold Aj; ipra_le 3 * 𝔞 j with f1) (by unfold Aj at f3 ⊢; ipra_le 0 with f1 - f2 + f3))

/-! ## Exponents -/

/-- The step body over `0 = j`, `1 = s_j`, `2 = D`. -/
def stepS : PTm 3 := sN (var 2) (Aj (var 0) (var 2)) (var 1)

/-- `s_j`: `s_0 = D + 1600`, `s_{j+1} = sN(D, A_j, s_j)`. -/
def sT (j D : PTm n) : PTm n := ap2 (rec2 (var 0 + num 1600) stepS) j D

ipra_subst sT

theorem s_zero (D : PTm n) : Γ ⊢[PRAAx] sT zero D ≐ D + num 1600 := by
  have h := rec2_zero (Γ := Γ) (var 0 + num 1600) stepS D; simp at h; exact h

theorem s_succ (j D : PTm n) : Γ ⊢[PRAAx] sT (succ j) D ≐ sN D (Aj j D) (sT j D) := by
  have h := rec2_succ (Γ := Γ) (var 0 + num 1600) stepS j D; simp [stepS] at h; exact h

theorem le_two_mul (a : PTm n) : Γ ⊢[PRAAx] le a (two * a) := by ipra_le 𝔞 a

/-- `s_j ≥ D + 1600`. -/
theorem s_ge (j D : PTm n) : Γ ⊢[PRAAx] le (D + num 1600) (sT j D) := by
  have hall : Γ ⊢[PRAAx] Fm.all (le (Syn.shift D + num 1600) (sT (var 0) (Syn.shift D))) := by
    ipra_qfind (le_QF _ _) [subst_le, subst_sT]
    · exact le_congr (.eqRefl _) (s_zero D).eqSymm (le_refl _)
    · exact le_trans Prf.hyp0 (le_congr (.eqRefl _) (s_succ _ _).eqSymm (le_sN _ _ _))
  simpa only [subst_le, PTm.subst_add, PTm.subst_num, subst_sT, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using Prf.allE j hall

theorem one_le_sT (j D : PTm n) : Γ ⊢[PRAAx] le one (sT j D) :=
  le_trans (by ipra_le 𝔞 D + 1599) (s_ge j D)

/-- `1600 D ≤ 2^{D + 1600}`. -/
theorem z_bound (D : PTm n) : Γ ⊢[PRAAx] le (num 1600 * D) (pw two (D + num 1600)) := by
  ipra_le sl (mul_le2 (le_pow_self (num 1600)) (le_pow_self D)) with natEq (pw_add two D (num 1600))

/-! ## The stage formula as a bounded formula -/

/-- The source syntax of `Stage x Y D A K L`. -/
def stageSyntax (x Y D A K L : PTm n) : BFm n :=
  .all (succ x) (.imp (.le (Syn.shift Y) (var 0))
    (.le (Syn.shift D * absd (Psi wt (var 0) (Syn.shift (pairT K (fact L)))) (Syn.shift (fact L) * var 0))
      (Syn.shift A * (Syn.shift (fact L) * var 0))))

theorem stage_formula (x Y D A K L : PTm n) : formula (stageSyntax x Y D A K L) = Stage x Y D A K L := rfl

/-- The induction law: `j ≤ J → Stage X (2^{s_j}) D A_j K L`. -/
def lawS (X D K L J j : PTm n) : Fm PTm n := le j J ⟶ Stage X (pw two (sT j D)) D (Aj j D) K L

def lawSyn (X D K L J j : PTm n) : BFm n := .imp (.le j J) (stageSyntax X (pw two (sT j D)) D (Aj j D) K L)

theorem law_formula (X D K L J j : PTm n) : formula (lawSyn X D K L J j) = lawS X D K L J j := rfl

ipra_subst lawS [Stage, LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift', Fm.subst_all, Fm.subst_imp]

/-! ## Monotonicity in the level and the base stage -/

theorem stage_monoA {x Y D A A' K L : PTm n} (hA : Γ ⊢[PRAAx] le A A') (h : Γ ⊢[PRAAx] Stage x Y D A K L) :
    Γ ⊢[PRAAx] Stage x Y D A' K L :=
  .allI (.impI (.impI (le_trans (Prf.impE (Prf.impE h.allOpen.wk.wk Prf.hyp1) Prf.hyp0) (mul_le_mul_right _ (Order.shift_le hA).wk.wk))))

/-- The base stage: `D|ψ(m) − Fm| ≤ 4D Fm` for all `m ≤ X` (`ψ(m) ≤ 4Fm`, con:global). -/
theorem stage_base {X Y D K L : PTm n} (hK : Γ ⊢[PRAAx] le one K)
    (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * X))) L) : Γ ⊢[PRAAx] Stage X Y D (num 4 * D) K L := by
  have hP' : (Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift K * pw two (two * (two * Syn.shift X))) (Syn.shift L) := by
    simpa [Fm.shift, Syn.shift] using hP.shift
  refine .allI (.impI (.impI ?_))
  let Θ : List (Fm PTm (n + 1)) := le (Syn.shift Y) (var 0) :: lt (var 0) (Syn.shift (succ X)) :: Γ.map Fm.shift
  have ps := psi_le (Γ := Θ) (N := var 0) (shift_one_le hK).wk.wk (le_trans (le_scale _ (p4_mono (stage_index_le X))) hP'.wk.wk)
  have ab : Θ ⊢[PRAAx] le (absd (Psi wt (var 0) (pairT (Syn.shift K) (fact (Syn.shift L)))) (fact (Syn.shift L) * var 0))
      (num 4 * (fact (Syn.shift L) * var 0)) :=
    absd_le (by ipra_le sl ps + 𝔞 (fact (Syn.shift L)) * 𝔞 (var 0))
      (by ipra_le 3 * 𝔞 (fact (Syn.shift L)) * 𝔞 (var 0) + 𝔞 (Psi wt (var 0) (pairT (Syn.shift K) (fact (Syn.shift L)))))
  rw [show Syn.shift (pairT K (fact L)) = pairT (Syn.shift K) (fact (Syn.shift L)) by simp [Syn.shift],
    show Syn.shift (fact L) = fact (Syn.shift L) by simp [Syn.shift],
    show Syn.shift (num 4 * D) = num 4 * Syn.shift D by simp [Syn.shift]]
  ipra_le sl (le_scale (Syn.shift D) ab)

/-! ## The induction -/

theorem stages {p X K L : PTm n}
    (hK : Γ ⊢[PRAAx] le one K) (hX1 : Γ ⊢[PRAAx] le one X) (hX4 : Γ ⊢[PRAAx] le (Q4 X) K)
    (hL4 : Γ ⊢[PRAAx] le (K * Q4 X) L) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * X))) L)
    (hKx : Γ ⊢[PRAAx] le (K * X) L) (hxL : Γ ⊢[PRAAx] le X L) (hxK : Γ ⊢[PRAAx] le X K)
    (hNN : Γ ⊢[PRAAx] le (K * pw X X) L) (hF : Γ ⊢[PRAAx] le (two * X) (fact L))
    (h2K : Γ ⊢[PRAAx] le (two * (K * X)) (fact L)) (hF4 : Γ ⊢[PRAAx] le (num 4 * K + two) (fact L)) :
    Γ ⊢[PRAAx] Stage X (pw two (sT (Jst p) (Dq p))) (Dq p) (Aj (Jst p) (Dq p)) K L := by
  have b := (⟨hK, hX1, hX4, hL4, hP, hKx, hxL, hxK, hNN, hF, h2K, hF4⟩ : StageSizeBounds Γ X K L).shift
  have e30 : Γ ⊢[PRAAx] Aj zero (Dq p) ≐ num 4 * Dq p := (congrMonus (.eqRefl _) (by ipra_ring)).eqTrans (monus_zero _)
  have hD : Syn.shift (Dq p) = Dq (Syn.shift p) := by simp [Syn.shift, PTm.subst_num]
  have hJ : Syn.shift (Jst p) = Jst (Syn.shift p) := by simp [Syn.shift, PTm.subst_num]
  have all : Γ ⊢[PRAAx] .all (lawS (Syn.shift X) (Syn.shift (Dq p)) (Syn.shift K) (Syn.shift L) (Syn.shift (Jst p)) (var 0)) := by
    simpa only [law_formula] using (Foundations.BoundedSyntaxInduction.induction
      (lawSyn (Syn.shift X) (Syn.shift (Dq p)) (Syn.shift K) (Syn.shift L) (Syn.shift (Jst p)) (var 0)) (Γ := Γ)
      (by simp only [law_formula, subst_lawS, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
          exact .impI (stage_monoA (le_congr (.eqRefl _) e30.eqSymm (le_refl _)).wk (stage_base hK.wk hP.wk)))
      (by
        simp only [law_formula, subst_lawS, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let Δ : List (Fm PTm (n + 1)) := le (succ (var 0)) (Syn.shift (Jst p)) ::
          lawS (Syn.shift X) (Syn.shift (Dq p)) (Syn.shift K) (Syn.shift L) (Syn.shift (Jst p)) (var 0) :: Γ.map Fm.shift
        have hj : Δ ⊢[PRAAx] le (succ (var 0)) (Jst (Syn.shift p)) := by rw [← hJ]; exact Prf.hyp0
        have prev : Δ ⊢[PRAAx] Stage (Syn.shift X) (pw two (sT (var 0) (Dq (Syn.shift p)))) (Dq (Syn.shift p))
            (Aj (var 0) (Dq (Syn.shift p))) (Syn.shift K) (Syn.shift L) := by
          have h1 : Δ ⊢[PRAAx] lawS (Syn.shift X) (Syn.shift (Dq p)) (Syn.shift K) (Syn.shift L) (Syn.shift (Jst p)) (var 0) := Prf.hyp1
          rw [hD, hJ] at h1; exact Prf.impE h1 (le_trans (le_succ_self _) hj)
        have lf := level_facts hj
        have hD1 : Δ ⊢[PRAAx] le one (Dq (Syn.shift p)) := by
          ipra_le 1048576 * 𝔞 (Syn.shift p) ^ 3 + 3145728 * 𝔞 (Syn.shift p) ^ 2 + 3145728 * 𝔞 (Syn.shift p) + 1048575
        have adv := stage_advance (one_le_sT (var 0) (Dq (Syn.shift p))) (le_trans (le_add_right _ _) lf.andE₁) lf.andE₂.andE₁ hD1
          (ap_bound (le_trans (le_add_left _ _) lf.andE₁) lf.andE₂.andE₁)
          (le_trans (z_bound _) (pw_le_exp Common.two_pos (s_ge (var 0) (Dq (Syn.shift p)))))
          b.mesh_pos.wk.wk b.ceiling_pos.wk.wk b.fourth_power_le_mesh.wk.wk b.mesh_fourth_power.wk.wk
          b.mesh_exp.wk.wk b.mesh_ceiling.wk.wk b.ceiling_le_denominator.wk.wk b.ceiling_le_mesh.wk.wk
          b.mesh_self_power.wk.wk b.twice_ceiling.wk.wk b.twice_mesh_ceiling.wk.wk b.denominator_bound.wk.wk prev
        change Δ ⊢[PRAAx] Stage (Syn.shift X) (pw two (sT (succ (var 0)) (Syn.shift (Dq p)))) (Syn.shift (Dq p))
          (Aj (succ (var 0)) (Syn.shift (Dq p))) (Syn.shift K) (Syn.shift L)
        rw [hD]
        exact stage_monoA lf.andE₂.andE₂ (stage_mono (le_congr (.eqRefl _) (congrAp2 powF (s_succ _ _).eqSymm (.eqRefl two)) (le_refl _)) adv)))
  exact .impE (show Γ ⊢[PRAAx] lawS X (Dq p) K L (Jst p) (Jst p) by
    simpa only [subst_lawS, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE (Jst p)) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.StageInduction

export_ipra AnalyticNumberTheory.StageInduction (Jst)
