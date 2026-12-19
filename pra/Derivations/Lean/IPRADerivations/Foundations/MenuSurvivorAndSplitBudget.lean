import IPRADerivations.Core.Search
import IPRADerivations.Foundations.SignedNetBudget

/-!
# Bounded Menu Survivor Search, General-`E` Split Budget Equivalence, and Joint-Gain Cancellation

General embedded iPRA (`Prf PRAAx`) combinatorics and signed accounting infrastructure outside
`GRH/` (zero `GRH` imports, arbitrary variable arity `n`), formalizing three open general
constructions from the RH-in-iPRA blueprint:

1. **Bounded Menu Union-Bound & Sequential Conditioned Survivor Search
   (`sections/rh_reference.tex` lines 72–73)**:
   - Given a menu of size `M` (`t < M`) and `K` badness tests `bad(pairT i t, x)` (`i < K`, where
     `0` means pass and `≠ 0` means fail), defines the primitive-recursive survivor finder
     `firstMenuSurvivor bad K M x` (`Search.mu`), the survivor counter
     `menuSurvivorCount bad K M x`, the unconditioned test failure counter
     `menuTestFailCount bad i M x`, and the stage-conditioned drop counter
     `menuConditionedFailCount bad i M x`.
   - Proves the exact stage partition `menuSurvivorCount(i) = menuSurvivorCount(i + 1) +
     menuConditionedFailCount(i)` (`menu_stage_survivor_step`), the survivor correctness and
     minimality theorem (`menu_survivor_passes_all`), the sequential conditioned-survivor cascade
     (`sequential_menu_survivor_cascade`: `∑_{i<K} C_i < M` implies at least `M ∸ ∑_{i<K} C_i ≥ 1`
     survivors and `firstMenuSurvivor < M` passing all `K` tests simultaneously), and the union-bound
     corollary (`bounded_menu_survivor_of_failure_sum_lt`: `∑_{i<K} B_i < M` where
     `menuTestFailCount(i) ≤ B_i`).

2. **Full General-`E` Proposition `fr:prop:split` (`sections/rh_price.tex` lines 212–226 & 257)**:
   - Proves iterated and common-factor signed floor/ceiling/remainder laws (`zfloor_iterated`,
     `zfloor_scale_common`, `zceil_scale_common`).
   - Establishes both directions of Proposition `fr:prop:split` for arbitrary `1 ≤ E, 1 ≤ P, 1 ≤ F`
     (including `E = 2` for ordinary RH and `E = 2 φ(q)` for Dirichlet GRH): the three auxiliary
     prices `(A, B, G)` of `net_of_split` exist if and only if
     `arch ≤ perCopy + ⌊D r T_* / (E F)⌋ - ⌈D W / (P F)⌉`
     (`split_witnesses_necessary_general`, `split_witnesses_sufficient_general`).
   - Proves the exact `+1` vs `0` remainder dichotomy between `archMaximum` and `splitMaximum`
     over the common denominator `E P F` (`split_vs_unsplit_exact_dichotomy`).

3. **Exact Joint-Gain Cancellation Identity & Three-Budget `originalNet` Bridge
   (`sections/rh_price.tex` §3.4 lines 412–426)**:
   - Formalizes `commonSignedGain E D₀ H S h r ω k N xw xk = 2 E D₀ H S h r ∑_{p<N} ω_p k_p`
     and `gainFreeStackTerm H S h r m X_p L_p e_p t_p g_p ε_p`.
   - Proves the exact signed sum cancellation `E D₀ W(U) + G = E D₀ W(gainFree)` across all `p < N`
     for `U_p = stackFee_p + ε_p` regardless of the signs of `k_p` and `G`
     (`joint_gain_weighted_cancellation_eq`), and derives `originalNet` from the three cleared
     error budgets `E_A, E_P` and `W_R ≤ W_U` (`originalNet_of_joint_gain_budgets`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Foundations.MenuSurvivorAndSplitBudget

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.SignedFloor
  (zfloor zrem zceil zfloor_div_mod zfloor_bounds le_zfloor zfloor_unique
   zceil_bounds zceil_le zfloor_sub_split_gap zfloor_sub_split_gap_one
   zfloor_sub_split_gap_zero_of_rem_zero zfloor_sub_split_gap_zero_of_rem_lt
   signed_cancellation_le)
open LeanProofs.IPRA.Foundations.SignedPriceAccounting (zlt zle_congr)
open LeanProofs.IPRA.Foundations.SignedNetBudget
  (perCopy periodCredit originalNetT originalNet archMaximumT archMaximum
   zfloor_congr stackFee weightedNatZB weighted_defect_sum_decomposition)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (LeanProofs.IPRA.Q.mk Γ t)

/-! ## Section 1: Bounded Menu Union-Bound & Sequential Conditioned Survivor Search -/

/-- Test-failure indicator body `(i, t ⊕ x) ↦ sg(bad(i ⊕ t, x)) ∈ {0, 1}`. -/
def testFailAt (bad : PTm 2) : PTm 2 :=
  sg (inst2 bad (pairT (var 0) (fstT (var 1))) (sndT (var 1)))

/-- Joint failure count `(t, K ⊕ x) ↦ ∑_{i < K} sg(bad(i ⊕ t, x))` for menu entry `t`. -/
def menuJointFailBody (bad : PTm 2) : PTm 2 :=
  ap2 (sumF (testFailAt bad)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

/-- First menu survivor `< M` passing all `K` tests (`= M` if none exists). -/
def firstMenuSurvivor (bad : PTm 2) (K M x : PTm n) : PTm n :=
  Search.mu (menuJointFailBody bad) M (pairT K x)

/-- Failure indicator `(t, i ⊕ x) ↦ sg(bad(i ⊕ t, x))` of test `i` across menu entries `t`. -/
def menuFailCountBody (bad : PTm 2) : PTm 2 :=
  sg (inst2 bad (pairT (fstT (var 1)) (var 0)) (sndT (var 1)))

/-- Total number `# { t < M : bad(i ⊕ t, x) ≠ 0 }` of menu entries failing test `i`. -/
def menuTestFailCount (bad : PTm 2) (i M x : PTm n) : PTm n :=
  ap2 (sumF (menuFailCountBody bad)) M (pairT i x)

/-- Survival bit `(t, k ⊕ x) ↦ 1 ∸ sg(∑_{j < k} sg(bad(j ⊕ t, x))) ∈ {0, 1}`. -/
def menuSurviveBitBody (bad : PTm 2) : PTm 2 :=
  monus one (sg (inst2 (menuJointFailBody bad) (var 0) (var 1)))

/-- Number of menu entries `t < M` surviving the first `k` tests `0, ..., k - 1`. -/
def menuSurvivorCount (bad : PTm 2) (k M x : PTm n) : PTm n :=
  ap2 (sumF (menuSurviveBitBody bad)) M (pairT k x)

/-- Conditioned stage-`i` drop bit `(t, i ⊕ x)`: `1` iff `t` survived tests `< i` and fails test `i`. -/
def menuStageDropBody (bad : PTm 2) : PTm 2 :=
  inst2 (menuSurviveBitBody bad) (var 0) (var 1) *
    sg (inst2 bad (pairT (fstT (var 1)) (var 0)) (sndT (var 1)))

/-- Number of menu entries `t < M` that survived all tests `< i` and fail test `i`. -/
def menuConditionedFailCount (bad : PTm 2) (i M x : PTm n) : PTm n :=
  ap2 (sumF (menuStageDropBody bad)) M (pairT i x)

@[simp] theorem subst_firstMenuSurvivor {m : ℕ} (σ : Fin n → PTm m) (bad : PTm 2) (K M x : PTm n) :
    Syn.subst σ (firstMenuSurvivor bad K M x) =
      firstMenuSurvivor bad (Syn.subst σ K) (Syn.subst σ M) (Syn.subst σ x) := by
  simp only [firstMenuSurvivor, Search.mu, subst_ap2, subst_pairT]

@[simp] theorem subst_menuTestFailCount {m : ℕ} (σ : Fin n → PTm m) (bad : PTm 2) (i M x : PTm n) :
    Syn.subst σ (menuTestFailCount bad i M x) =
      menuTestFailCount bad (Syn.subst σ i) (Syn.subst σ M) (Syn.subst σ x) := by
  simp only [menuTestFailCount, subst_ap2, subst_pairT]

@[simp] theorem subst_menuSurvivorCount {m : ℕ} (σ : Fin n → PTm m) (bad : PTm 2) (k M x : PTm n) :
    Syn.subst σ (menuSurvivorCount bad k M x) =
      menuSurvivorCount bad (Syn.subst σ k) (Syn.subst σ M) (Syn.subst σ x) := by
  simp only [menuSurvivorCount, subst_ap2, subst_pairT]

@[simp] theorem subst_menuConditionedFailCount {m : ℕ} (σ : Fin n → PTm m) (bad : PTm 2) (i M x : PTm n) :
    Syn.subst σ (menuConditionedFailCount bad i M x) =
      menuConditionedFailCount bad (Syn.subst σ i) (Syn.subst σ M) (Syn.subst σ x) := by
  simp only [menuConditionedFailCount, subst_ap2, subst_pairT]

private theorem sg_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] sg a ≐ sg b :=
  congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)

private theorem sg_01 (a : PTm n) : Γ ⊢[PRAAx] (sg a ≐ zero) ⋎ (sg a ≐ one) := by
  refine .orE (zero_or_succ a) ?_ ?_
  · exact .orI₁ ((sg_congr Prf.hyp0).eqTrans sg_zero)
  · exact .orI₂ ((sg_congr Prf.hyp0).eqTrans (sg_succ _))

private theorem eq_zero_of_sg_zero {a : PTm n} (h : Γ ⊢[PRAAx] sg a ≐ zero) :
    Γ ⊢[PRAAx] a ≐ zero := by
  refine .orE (zero_or_succ a) Prf.hyp0 ?_
  have h1 : ((a ≐ succ (pred a)) :: Γ) ⊢[PRAAx] one ≐ zero :=
    (sg_succ (pred a)).eqSymm.eqTrans ((sg_congr Prf.hyp0.eqSymm).eqTrans h.wk)
  exact succ_ne_zero' _ h1

private theorem sg_eq_one_of_ne_zero {a : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ zero)) :
    Γ ⊢[PRAAx] sg a ≐ one := by
  refine .orE (zero_or_succ a) ?_ ?_
  · exact .botE _ (h.wk.impE Prf.hyp0)
  · exact (sg_congr Prf.hyp0).eqTrans (sg_succ _)

private theorem congr_pair {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pairT a b ≐ pairT a' b' := by
  simpa only [inst2, subst_pairT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    congrInst2 (pairT (var 0) (var 1)) ha hb

private theorem inst2_testFailAt (bad : PTm 2) (i t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (testFailAt bad) i (pairT t x) ≐ sg (inst2 bad (pairT i t) x) := by
  have e : inst2 (testFailAt bad) i (pairT t x) =
      sg (inst2 bad (pairT i (fstT (pairT t x))) (sndT (pairT t x))) := by
    change Syn.subst ![i, pairT t x] (testFailAt bad) = _
    simp only [testFailAt, sg, one, subst_inst2, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, subst_pairT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e]
  exact sg_congr (congrInst2 bad (congr_pair (.eqRefl i) (fst_pair t x)) (snd_pair t x))

private theorem inst2_menuJointFailBody (bad : PTm 2) (t k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (menuJointFailBody bad) t (pairT k x) ≐
      ap2 (sumF (testFailAt bad)) k (pairT t x) := by
  have e : inst2 (menuJointFailBody bad) t (pairT k x) =
      ap2 (sumF (testFailAt bad)) (fstT (pairT k x)) (pairT t (sndT (pairT k x))) := by
    simp only [menuJointFailBody, inst2, subst_ap2, subst_pairT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e]
  simpa only [inst2, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    congrInst2 (ap2 (sumF (testFailAt bad)) (var 0) (var 1))
      (fst_pair k x) (congr_pair (.eqRefl t) (snd_pair k x))

private theorem inst2_menuFailCountBody (bad : PTm 2) (t i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (menuFailCountBody bad) t (pairT i x) ≐ sg (inst2 bad (pairT i t) x) := by
  have e : inst2 (menuFailCountBody bad) t (pairT i x) =
      sg (inst2 bad (pairT (fstT (pairT i x)) t) (sndT (pairT i x))) := by
    change Syn.subst ![t, pairT i x] (menuFailCountBody bad) = _
    simp only [menuFailCountBody, sg, one, subst_inst2, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, subst_pairT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e]
  exact sg_congr (congrInst2 bad (congr_pair (fst_pair i x) (.eqRefl t)) (snd_pair i x))

private theorem inst2_menuSurviveBitBody (bad : PTm 2) (t k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (menuSurviveBitBody bad) t (pairT k x) ≐
      monus one (sg (ap2 (sumF (testFailAt bad)) k (pairT t x))) := by
  have e : inst2 (menuSurviveBitBody bad) t (pairT k x) =
      monus one (sg (inst2 (menuJointFailBody bad) t (pairT k x))) := by
    rw [menuSurviveBitBody, inst2_vars (menuJointFailBody bad)]
    simp only [inst2, one, sg, PTm.subst_monus,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  rw [e]
  exact congrMonus (.eqRefl one) (sg_congr (inst2_menuJointFailBody bad t k x))

private theorem inst2_menuStageDropBody (bad : PTm 2) (t i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (menuStageDropBody bad) t (pairT i x) ≐
      monus one (sg (ap2 (sumF (testFailAt bad)) i (pairT t x))) *
        sg (inst2 bad (pairT i t) x) := by
  have e : inst2 (menuStageDropBody bad) t (pairT i x) =
      inst2 (menuSurviveBitBody bad) t (pairT i x) *
        sg (inst2 bad (pairT (fstT (pairT i x)) t) (sndT (pairT i x))) := by
    change Syn.subst ![t, pairT i x] (menuStageDropBody bad) = _
    rw [menuStageDropBody, inst2_vars (menuSurviveBitBody bad)]
    simp only [sg, one, subst_inst2, PTm.subst_mul, PTm.subst_monus,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_pairT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  rw [e]
  exact congrMul (inst2_menuSurviveBitBody bad t i x)
    (sg_congr (congrInst2 bad (congr_pair (fst_pair i x) (.eqRefl t)) (snd_pair i x)))

/-- Before any test (`k = 0`), all `M` menu entries survive (`menuSurvivorCount bad 0 M x = M`). -/
theorem menu_survivor_count_zero_stage (bad : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] menuSurvivorCount bad zero M x ≐ M := by
  let P : Fm PTm (n + 1) := menuSurvivorCount bad zero (var 0) (Syn.shift x) ≐ var 0
  have atM : Γ ⊢[PRAAx] P.subst (Syn.inst M) := by
    refine qfIndUpTo M trivial ?_ ?_
    · simpa [P, menuSurvivorCount] using sum_zero (Γ := Γ) (menuSurviveBitBody bad) (pairT zero x)
    · simp only [P, Fm.subst_eq, subst_menuSurvivorCount, ConciseIPRA.PTm.subst_zero,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let x' := Syn.shift x
      let Δ := lt t (Syn.shift M) :: P :: Γ.map Fm.shift
      have hIH : Δ ⊢[PRAAx] menuSurvivorCount bad zero t x' ≐ t := Prf.hyp1
      have hStep := sum_succ' (Γ := Δ) (menuSurviveBitBody bad) t (pairT zero x')
      have hBit := (inst2_menuSurviveBitBody (Γ := Δ) bad t zero x').eqTrans
        ((congrMonus (.eqRefl one) ((sg_congr (sum_zero (testFailAt bad) (pairT t x'))).eqTrans
          sg_zero)).eqTrans (monus_zero one))
      exact hStep.eqTrans ((congrAdd hIH hBit).eqTrans (succ_eq_add_one t).eqSymm)
  simpa [P] using atM

/-- **Exact Stage Partition (`sections/rh_reference.tex` line 73)**:
At every test stage `i`, the stage-`i` survivors split into stage-`(i + 1)` survivors plus the
stage-`i` conditioned drops, and the conditioned drops never exceed the unconditioned failures of
test `i`. -/
theorem menu_stage_survivor_step (bad : PTm 2) (i M x : PTm n) :
    Γ ⊢[PRAAx]
      (menuSurvivorCount bad i M x ≐
        menuSurvivorCount bad (succ i) M x + menuConditionedFailCount bad i M x) ⋏
      le (menuConditionedFailCount bad i M x) (menuTestFailCount bad i M x) := by
  let P : Fm PTm (n + 1) :=
    (menuSurvivorCount bad (Syn.shift i) (var 0) (Syn.shift x) ≐
      menuSurvivorCount bad (succ (Syn.shift i)) (var 0) (Syn.shift x) +
        menuConditionedFailCount bad (Syn.shift i) (var 0) (Syn.shift x)) ⋏
    le (menuConditionedFailCount bad (Syn.shift i) (var 0) (Syn.shift x))
      (menuTestFailCount bad (Syn.shift i) (var 0) (Syn.shift x))
  have atM : Γ ⊢[PRAAx] P.subst (Syn.inst M) := by
    refine qfIndUpTo M ⟨trivial, le_QF _ _⟩ ?_ ?_
    · simp only [P, Fm.subst_and, Fm.subst_eq, subst_le, subst_menuSurvivorCount,
        subst_menuConditionedFailCount, subst_menuTestFailCount, PTm.subst_add,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have z1 := sum_zero (Γ := Γ) (menuSurviveBitBody bad) (pairT i x)
      have z2 := sum_zero (Γ := Γ) (menuSurviveBitBody bad) (pairT (succ i) x)
      have z3 := sum_zero (Γ := Γ) (menuStageDropBody bad) (pairT i x)
      have z4 := sum_zero (Γ := Γ) (menuFailCountBody bad) (pairT i x)
      exact .andI
        (z1.eqTrans ((add_zero zero).eqSymm.eqTrans (congrAdd z2.eqSymm z3.eqSymm)))
        (le_congr z3.eqSymm z4.eqSymm (le_refl zero))
    · simp only [P, Fm.subst_and, Fm.subst_eq, subst_le, subst_menuSurvivorCount,
        subst_menuConditionedFailCount, subst_menuTestFailCount, PTm.subst_add,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let i' := Syn.shift i
      let x' := Syn.shift x
      let Δ := lt t (Syn.shift M) :: P :: Γ.map Fm.shift
      have hIHeq : Δ ⊢[PRAAx] menuSurvivorCount bad i' t x' ≐
          menuSurvivorCount bad (succ i') t x' + menuConditionedFailCount bad i' t x' :=
        Prf.hyp1.andE₁
      have hIHle : Δ ⊢[PRAAx] le (menuConditionedFailCount bad i' t x')
          (menuTestFailCount bad i' t x') := Prf.hyp1.andE₂
      let Si := ap2 (sumF (testFailAt bad)) i' (pairT t x')
      let bi := sg (inst2 bad (pairT i' t) x')
      have eSi1 : Δ ⊢[PRAAx] ap2 (sumF (testFailAt bad)) (succ i') (pairT t x') ≐ Si + bi :=
        (sum_succ' (testFailAt bad) i' (pairT t x')).eqTrans
          (congrAdd (.eqRefl Si) (inst2_testFailAt bad i' t x'))
      have eSurvI := inst2_menuSurviveBitBody (Γ := Δ) bad t i' x'
      have eSurvI1 := (inst2_menuSurviveBitBody (Γ := Δ) bad t (succ i') x').eqTrans
        (congrMonus (.eqRefl one) (sg_congr eSi1))
      have eDrop := inst2_menuStageDropBody (Γ := Δ) bad t i' x'
      have eFail := inst2_menuFailCountBody (Γ := Δ) bad t i' x'
      have hTerm : Δ ⊢[PRAAx]
          (inst2 (menuSurviveBitBody bad) t (pairT i' x') ≐
            inst2 (menuSurviveBitBody bad) t (pairT (succ i') x') +
              inst2 (menuStageDropBody bad) t (pairT i' x')) ⋏
          le (inst2 (menuStageDropBody bad) t (pairT i' x'))
            (inst2 (menuFailCountBody bad) t (pairT i' x')) := by
        refine .orE (zero_or_succ Si) ?_ ?_
        · -- `Si = 0` (`t` survived `< i`): split on `bi ∈ {0, 1}`
          let Δ₀ := (Si ≐ zero) :: Δ
          have hSi0 : Δ₀ ⊢[PRAAx] Si ≐ zero := Prf.hyp0
          have hSg0 : Δ₀ ⊢[PRAAx] sg Si ≐ zero := (sg_congr hSi0).eqTrans sg_zero
          have hOneM0 : Δ₀ ⊢[PRAAx] monus one (sg Si) ≐ one :=
            (congrMonus (.eqRefl one) hSg0).eqTrans (monus_zero one)
          have hSumBi : Δ₀ ⊢[PRAAx] sg (Si + bi) ≐ sg bi :=
            sg_congr ((congrAdd hSi0 (.eqRefl bi)).eqTrans (zero_add bi))
          refine .orE (sg_01 (Γ := Δ₀) (inst2 bad (pairT i' t) x')) ?_ ?_
          · -- `bi = 0`
            let Δ₀₀ := (bi ≐ zero) :: Δ₀
            have hbi : Δ₀₀ ⊢[PRAAx] bi ≐ zero := Prf.hyp0
            have hSgBi : Δ₀₀ ⊢[PRAAx] sg (Si + bi) ≐ zero :=
              hSumBi.wk.eqTrans ((sg_congr hbi).eqTrans sg_zero)
            have v1 : Δ₀₀ ⊢[PRAAx] inst2 (menuSurviveBitBody bad) t (pairT i' x') ≐ one :=
              eSurvI.wk.wk.eqTrans hOneM0.wk
            have v2 : Δ₀₀ ⊢[PRAAx] inst2 (menuSurviveBitBody bad) t (pairT (succ i') x') ≐ one :=
              eSurvI1.wk.wk.eqTrans ((congrMonus (.eqRefl one) hSgBi).eqTrans (monus_zero one))
            have v3 : Δ₀₀ ⊢[PRAAx] inst2 (menuStageDropBody bad) t (pairT i' x') ≐ zero :=
              eDrop.wk.wk.eqTrans ((congrMul hOneM0.wk hbi).eqTrans (mul_zero one))
            have v4 : Δ₀₀ ⊢[PRAAx] inst2 (menuFailCountBody bad) t (pairT i' x') ≐ zero :=
              eFail.wk.wk.eqTrans hbi
            exact .andI
              (v1.eqTrans ((add_zero one).eqSymm.eqTrans (congrAdd v2.eqSymm v3.eqSymm)))
              (le_congr v3.eqSymm v4.eqSymm (le_refl zero))
          · -- `bi = 1`
            let Δ₀₁ := (bi ≐ one) :: Δ₀
            have hbi : Δ₀₁ ⊢[PRAAx] bi ≐ one := Prf.hyp0
            have hSgBi : Δ₀₁ ⊢[PRAAx] sg (Si + bi) ≐ one :=
              hSumBi.wk.eqTrans ((sg_congr hbi).eqTrans (sg_succ zero))
            have v1 : Δ₀₁ ⊢[PRAAx] inst2 (menuSurviveBitBody bad) t (pairT i' x') ≐ one :=
              eSurvI.wk.wk.eqTrans hOneM0.wk
            have v2 : Δ₀₁ ⊢[PRAAx] inst2 (menuSurviveBitBody bad) t (pairT (succ i') x') ≐ zero :=
              eSurvI1.wk.wk.eqTrans ((congrMonus (.eqRefl one) hSgBi).eqTrans (monus_self one))
            have v3 : Δ₀₁ ⊢[PRAAx] inst2 (menuStageDropBody bad) t (pairT i' x') ≐ one :=
              eDrop.wk.wk.eqTrans ((congrMul hOneM0.wk hbi).eqTrans (one_mul one))
            have v4 : Δ₀₁ ⊢[PRAAx] inst2 (menuFailCountBody bad) t (pairT i' x') ≐ one :=
              eFail.wk.wk.eqTrans hbi
            exact .andI
              (v1.eqTrans ((zero_add one).eqSymm.eqTrans (congrAdd v2.eqSymm v3.eqSymm)))
              (le_congr v3.eqSymm v4.eqSymm (le_refl one))
        · -- `Si = succ (pred Si)` (`t` already failed `< i`): all three survivor/drop bits are `0`
          let Δ₁ := (Si ≐ succ (pred Si)) :: Δ
          have hSiS : Δ₁ ⊢[PRAAx] Si ≐ succ (pred Si) := Prf.hyp0
          have hSg1 : Δ₁ ⊢[PRAAx] sg Si ≐ one := (sg_congr hSiS).eqTrans (sg_succ _)
          have hOneM1 : Δ₁ ⊢[PRAAx] monus one (sg Si) ≐ zero :=
            (congrMonus (.eqRefl one) hSg1).eqTrans (monus_self one)
          have hSumS : Δ₁ ⊢[PRAAx] Si + bi ≐ succ (pred Si + bi) :=
            (congrAdd hSiS (.eqRefl bi)).eqTrans (succ_add (pred Si) bi)
          have hSg1' : Δ₁ ⊢[PRAAx] sg (Si + bi) ≐ one := (sg_congr hSumS).eqTrans (sg_succ _)
          have v1 : Δ₁ ⊢[PRAAx] inst2 (menuSurviveBitBody bad) t (pairT i' x') ≐ zero :=
            eSurvI.wk.eqTrans hOneM1
          have v2 : Δ₁ ⊢[PRAAx] inst2 (menuSurviveBitBody bad) t (pairT (succ i') x') ≐ zero :=
            eSurvI1.wk.eqTrans ((congrMonus (.eqRefl one) hSg1').eqTrans (monus_self one))
          have v3 : Δ₁ ⊢[PRAAx] inst2 (menuStageDropBody bad) t (pairT i' x') ≐ zero :=
            eDrop.wk.eqTrans ((congrMul hOneM1 (.eqRefl bi)).eqTrans (zero_mul bi))
          exact .andI
            (v1.eqTrans ((add_zero zero).eqSymm.eqTrans (congrAdd v2.eqSymm v3.eqSymm)))
            (le_congr v3.eqSymm (.eqRefl _) (zero_le _))
      have s1 := sum_succ' (Γ := Δ) (menuSurviveBitBody bad) t (pairT i' x')
      have s2 := sum_succ' (Γ := Δ) (menuSurviveBitBody bad) t (pairT (succ i') x')
      have s3 := sum_succ' (Γ := Δ) (menuStageDropBody bad) t (pairT i' x')
      have s4 := sum_succ' (Γ := Δ) (menuFailCountBody bad) t (pairT i' x')
      have hNextEq : Δ ⊢[PRAAx]
          menuSurvivorCount bad i' (succ t) x' ≐
            menuSurvivorCount bad (succ i') (succ t) x' + menuConditionedFailCount bad i' (succ t) x' := by
        apply deriveNat
        have es1 := natEq s1; have es2 := natEq s2; have es3 := natEq s3
        have eIH := natEq hIHeq; have eT := natEq hTerm.andE₁
        dsimp only [menuSurvivorCount, menuConditionedFailCount] at eIH ⊢
        simp only [LeanProofs.IPRA.Q.mk_add, map_add] at es1 es2 es3 eIH eT ⊢
        linear_combination es1 + eIH + eT - es2 - es3
      have hNextLe : Δ ⊢[PRAAx]
          le (menuConditionedFailCount bad i' (succ t) x')
            (menuTestFailCount bad i' (succ t) x') := by
        refine le_of_comb (sl hIHle + sl hTerm.andE₂) ?_ (nn_add (nn_sl hIHle) (nn_sl hTerm.andE₂))
        have es3 := natEq s3; have es4 := natEq s4
        dsimp only [menuConditionedFailCount, menuTestFailCount]
        simp only [sl, menuConditionedFailCount, menuTestFailCount, LeanProofs.IPRA.Q.mk_add, map_add] at es3 es4 ⊢
        linear_combination es4 - es3
      exact .andI hNextEq hNextLe
  simpa [P] using atM

/-- **Survivor Correctness & Minimality (`sections/rh_reference.tex` line 72)**:
Whenever at least one survivor exists (`1 ≤ menuSurvivorCount bad K M x`),
`s := firstMenuSurvivor bad K M x` satisfies `s < M`, passes every test `i < K`
(`bad(i ⊕ s, x) = 0`), and every `t < s` fails at least one test `< K`. -/
theorem menu_survivor_passes_all (bad : PTm 2) (K M x : PTm n)
    (hPos : Γ ⊢[PRAAx] le one (menuSurvivorCount bad K M x)) :
    let s := firstMenuSurvivor bad K M x
    Γ ⊢[PRAAx]
      lt s M ⋏
      ((Fm.all (lt (var 0) (Syn.shift K) ⟶
        inst2 bad (pairT (var 0) (Syn.shift s)) (Syn.shift x) ≐ zero)) ⋏
       (Fm.all (lt (var 0) (Syn.shift s) ⟶
        le one (ap2 (sumF (testFailAt bad)) (Syn.shift K) (pairT (var 0) (Syn.shift x)))))) := by
  intro s
  have hSpec0 := Search.search_spec (Γ := Γ) (f := menuJointFailBody bad) M zero (pairT K x)
  have hsLe : Γ ⊢[PRAAx] le s M := hSpec0.andE₁
  have hsLt : Γ ⊢[PRAAx] lt s M := by
    refine .orE (lt_or_eq_of_le hsLe) Prf.hyp0 ?_
    -- If `s = M`, every `t < M` has `menuJointFailBody(t) ≠ 0`, so `menuSurvivorCount = 0`, contradicting `hPos`!
    let Δ := (s ≐ M) :: Γ
    have hsEq : Δ ⊢[PRAAx] s ≐ M := Prf.hyp0
    have hAllZero : Δ ⊢[PRAAx]
        Fm.all (lt (var 0) (Syn.shift M) ⟶
          inst2 (menuSurviveBitBody bad) (var 0) (Syn.shift (pairT K x)) ≐ zero) := by
      refine .allI (.impI ?_)
      let t : PTm (n + 1) := var 0
      let K' := Syn.shift K
      let M' := Syn.shift M
      let x' := Syn.shift x
      let s' := firstMenuSurvivor bad K' M' x'
      let Δ' := lt t M' :: Δ.map Fm.shift
      have hsEq' : Δ' ⊢[PRAAx] s' ≐ M' := by
        simpa only [s', s, K', M', x', Fm.shift, Syn.shift, Fm.subst_eq, subst_firstMenuSurvivor]
          using hsEq.shift.wk
      have htLtS : Δ' ⊢[PRAAx] lt t s' := lt_congr (.eqRefl t) hsEq'.eqSymm Prf.hyp0
      have hMin := (Search.search_spec (Γ := Δ') (f := menuJointFailBody bad) M' t (pairT K' x')).andE₂.andE₂.impE htLtS
      have hSg1 := sg_eq_one_of_ne_zero hMin
      have eBit : inst2 (menuSurviveBitBody bad) t (pairT K' x') =
          monus one (sg (inst2 (menuJointFailBody bad) t (pairT K' x'))) := by
        rw [menuSurviveBitBody, inst2_vars (menuJointFailBody bad)]
        simp only [inst2, one, sg, PTm.subst_monus,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      rw [shift_pairT, eBit]
      exact (congrMonus (.eqRefl one) hSg1).eqTrans (monus_self one)
    have hSum0 : Δ ⊢[PRAAx] menuSurvivorCount bad K M x ≐ zero :=
      sum_zero_of_bounded (menuSurviveBitBody bad) (pairT K x) M hAllZero
    have h1le0 : Δ ⊢[PRAAx] le one zero := le_congr (.eqRefl one) hSum0 hPos.wk
    exact succ_ne_zero' _ ((monus_zero one).eqSymm.eqTrans h1le0)
  have hJoint0 : Γ ⊢[PRAAx] ap2 (sumF (testFailAt bad)) K (pairT s x) ≐ zero :=
    (inst2_menuJointFailBody bad s K x).eqSymm.eqTrans (hSpec0.andE₂.andE₁.impE hsLt)
  have hPassAll : Γ ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift K) ⟶
        inst2 bad (pairT (var 0) (Syn.shift s)) (Syn.shift x) ≐ zero) := by
    refine .allI (.impI ?_)
    let i : PTm (n + 1) := var 0
    let K' := Syn.shift K
    let s' := Syn.shift s
    let x' := Syn.shift x
    let Δ := lt i K' :: Γ.map Fm.shift
    have hJ0' : Δ ⊢[PRAAx] ap2 (sumF (testFailAt bad)) K' (pairT s' x') ≐ zero := by
      simpa only [K', s', x', Fm.shift, Syn.shift, Fm.subst_eq, subst_ap2, subst_pairT,
        ConciseIPRA.PTm.subst_zero] using hJoint0.shift.wk
    have hTerm0 := sum_zero_elim (testFailAt bad) hJ0' Prf.hyp0
    have hSg0 := (inst2_testFailAt (Γ := Δ) bad i s' x').eqSymm.eqTrans hTerm0
    exact eq_zero_of_sg_zero hSg0
  have hMinAll : Γ ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift s) ⟶
        le one (ap2 (sumF (testFailAt bad)) (Syn.shift K) (pairT (var 0) (Syn.shift x)))) := by
    refine .allI (.impI ?_)
    let t : PTm (n + 1) := var 0
    let K' := Syn.shift K
    let M' := Syn.shift M
    let x' := Syn.shift x
    let s' := Syn.shift s
    let Δ := lt t s' :: Γ.map Fm.shift
    have hsDef : s' = firstMenuSurvivor bad K' M' x' := by
      simp only [s', s, K', M', x', Syn.shift, subst_firstMenuSurvivor]
    have htLt : Δ ⊢[PRAAx] lt t (firstMenuSurvivor bad K' M' x') := by
      rw [← hsDef]; exact Prf.hyp0
    have hNe0 := (Search.search_spec (Γ := Δ) (f := menuJointFailBody bad) M' t (pairT K' x')).andE₂.andE₂.impE htLt
    have hSumNe0 : Δ ⊢[PRAAx] neg (ap2 (sumF (testFailAt bad)) K' (pairT t x') ≐ zero) :=
      .impI (hNe0.wk.impE ((inst2_menuJointFailBody bad t K' x').wk.eqTrans Prf.hyp0))
    exact OrderTactics.one_le_of_ne_zero hSumNe0
  exact .andI hsLt (.andI hPassAll hMinAll)

/-- **Sequential Conditioned-Survivor Cascade (`sections/rh_reference.tex` lines 72–73)**:
If at each test stage `i < K`, at most `C(i, y)` of the *remaining* survivors fail test `i`,
then `M ≤ menuSurvivorCount bad K M x + ∑_{i < K} C(i, y)`. In particular, whenever
`∑_{i < K} C(i, y) < M`, at least `M ∸ ∑_{i < K} C(i, y) ≥ 1` survivors remain and
`firstMenuSurvivor bad K M x < M` passes all `K` tests simultaneously. -/
theorem sequential_menu_survivor_cascade (bad C : PTm 2) (K M x y : PTm n)
    (hStage : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      le (menuConditionedFailCount bad (var 0) (Syn.shift M) (Syn.shift x))
        (inst2 C (var 0) (Syn.shift y)))) :
    let totalDrop := ap2 (sumF C) K y
    let surv := menuSurvivorCount bad K M x
    let s := firstMenuSurvivor bad K M x
    Γ ⊢[PRAAx]
      le M (surv + totalDrop) ⋏
      (lt totalDrop M ⟶
        le (monus M totalDrop) surv ⋏
        (le one surv ⋏
          (lt s M ⋏
            Fm.all (lt (var 0) (Syn.shift K) ⟶
              inst2 bad (pairT (var 0) (Syn.shift s)) (Syn.shift x) ≐ zero)))) := by
  intro totalDrop surv s
  let P : Fm PTm (n + 1) :=
    le (Syn.shift M)
      (menuSurvivorCount bad (var 0) (Syn.shift M) (Syn.shift x) +
        ap2 (sumF C) (var 0) (Syn.shift y))
  have atK : Γ ⊢[PRAAx] P.subst (Syn.inst K) := by
    refine qfIndUpTo K (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, subst_menuSurvivorCount, PTm.subst_add, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have h0 := menu_survivor_count_zero_stage (Γ := Γ) bad M x
      have s0 := sum_zero (Γ := Γ) C y
      exact le_congr (.eqRefl M)
        ((congrAdd h0 s0).eqTrans (add_zero M)).eqSymm (le_refl M)
    · simp only [P, subst_le, subst_menuSurvivorCount, PTm.subst_add, subst_ap2,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let i : PTm (n + 1) := var 0
      let M' := Syn.shift M
      let x' := Syn.shift x
      let y' := Syn.shift y
      let Δ := lt i (Syn.shift K) :: P :: Γ.map Fm.shift
      have hIH : Δ ⊢[PRAAx] le M' (menuSurvivorCount bad i M' x' + ap2 (sumF C) i y') := Prf.hyp1
      have hCi : Δ ⊢[PRAAx] le (menuConditionedFailCount bad i M' x') (inst2 C i y') :=
        hStage.allOpen.wk.wk.impE Prf.hyp0
      have hPart := (menu_stage_survivor_step (Γ := Δ) bad i M' x').andE₁
      have hSumS := sum_succ' (Γ := Δ) C i y'
      refine le_of_comb (sl hIH + sl hCi) ?_ (nn_add (nn_sl hIH) (nn_sl hCi))
      have ep := natEq hPart; have es := natEq hSumS
      dsimp only [Δ, P, i, M', x', y'] at ep es ⊢
      simp only [sl_def, LeanProofs.IPRA.Q.mk_add, map_add] at ep es ⊢
      rw [ep, es]; ring
  have hMain : Γ ⊢[PRAAx] le M (surv + totalDrop) := by simpa [P, surv, totalDrop] using atK
  refine .andI hMain (.impI ?_)
  let Δ := lt totalDrop M :: Γ
  have hLt : Δ ⊢[PRAAx] lt totalDrop M := Prf.hyp0
  have hMain' : Δ ⊢[PRAAx] le M (surv + totalDrop) := hMain.wk
  have hDecomp := eq_add_of_le (le_of_lt hLt)
  have hMonusLe : Δ ⊢[PRAAx] le (monus M totalDrop) surv := by
    refine le_of_comb (sl hMain') ?_ (nn_sl hMain')
    have ed := natEq hDecomp
    simp only [sl_def, LeanProofs.IPRA.Q.mk_add, map_add] at ed ⊢
    rw [ed]; ring
  have h1leMonus : Δ ⊢[PRAAx] le one (monus M totalDrop) := by
    refine le_of_comb (sl hLt) ?_ (nn_sl hLt)
    have ed := natEq hDecomp
    simp only [sl, one, LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_succ,
      LeanProofs.IPRA.Q.mk_zero, map_add, map_one, map_zero] at ed ⊢
    rw [ed]; ring
  have h1leSurv : Δ ⊢[PRAAx] le one surv := le_trans h1leMonus hMonusLe
  have hPass := menu_survivor_passes_all (Γ := Δ) bad K M x h1leSurv
  exact .andI hMonusLe (.andI h1leSurv (.andI hPass.andE₁ hPass.andE₂.andE₁))

/-- **Union-Bound Menu Survivor Search (`sections/rh_reference.tex` line 72)**:
If test `i < K` fails on at most `B(i, y)` menu entries (`menuTestFailCount bad i M x ≤ B(i, y)`)
and `∑_{i < K} B(i, y) < M`, then at least `M ∸ ∑_{i < K} B(i, y) ≥ 1` entries pass every test
and `firstMenuSurvivor bad K M x < M` is an explicit survivor passing all `K` tests. -/
theorem bounded_menu_survivor_of_failure_sum_lt (bad B : PTm 2) (K M x y : PTm n)
    (hBounds : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      le (menuTestFailCount bad (var 0) (Syn.shift M) (Syn.shift x))
        (inst2 B (var 0) (Syn.shift y))))
    (hSumLt : Γ ⊢[PRAAx] lt (ap2 (sumF B) K y) M) :
    let totalFail := ap2 (sumF B) K y
    let surv := menuSurvivorCount bad K M x
    let s := firstMenuSurvivor bad K M x
    Γ ⊢[PRAAx]
      le (monus M totalFail) surv ⋏
      (le one surv ⋏
        (lt s M ⋏
          Fm.all (lt (var 0) (Syn.shift K) ⟶
            inst2 bad (pairT (var 0) (Syn.shift s)) (Syn.shift x) ≐ zero))) := by
  have hCond : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      le (menuConditionedFailCount bad (var 0) (Syn.shift M) (Syn.shift x))
        (inst2 B (var 0) (Syn.shift y))) := by
    refine .allI (.impI ?_)
    have h1 := (menu_stage_survivor_step
      (Γ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift)
      bad (var 0) (Syn.shift M) (Syn.shift x)).andE₂
    have h2 := hBounds.allOpen.wk.impE Prf.hyp0
    exact le_trans h1 h2
  exact (sequential_menu_survivor_cascade bad B K M x y hCond).andE₂.impE hSumLt

/-! ## Section 2: General-`E` Proposition `fr:prop:split` (`sections/rh_price.tex` lines 212–226 & 257) -/

/-- Iterated signed floor division: `⌊⌊X / F⌋ / E⌋ = ⌊X / (E * F)⌋` for `1 ≤ F, 1 ≤ E`. -/
theorem zfloor_iterated (X : ZT n) (F E : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] ZT.eq (zfloor (zfloor X F) E) (zfloor X (E * F)) := by
  let q := zfloor (zfloor X F) E
  have hEF := Common.one_le_mul E F hE hF
  have bF := zfloor_bounds X F hF
  have bE := zfloor_bounds (zfloor X F) E hE
  have hlo : Γ ⊢[PRAAx] zle (ZT.ofNat (E * F) * q) X := by
    refine zle_of_comb (𝔞(F) * zsl bE.andE₁ + zsl bF.andE₁) ?_
      (nn_add (nn_mul (nn_term _) (nn_zsl bE.andE₁)) (nn_zsl bF.andE₁))
    simp only [zsl_def, ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul]
    ring
  have hhi : Γ ⊢[PRAAx] zle (X + ZT.ofNat one) (ZT.ofNat (E * F) * (q + ZT.ofNat one)) := by
    refine zle_of_comb (zsl bF.andE₂ + 𝔞(F) * zsl bE.andE₂) ?_
      (nn_add (nn_zsl bF.andE₂) (nn_mul (nn_term _) (nn_zsl bE.andE₂)))
    simp only [zsl_def, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat,
      LeanProofs.IPRA.Q.mk_mul, map_mul]
    ring
  exact zfloor_unique q X (E * F) hEF hlo hhi

/-- Scaling both dividend and divisor of `zfloor` / `zrem` by `K ≥ 1`:
`⌊(K * X) / (K * D)⌋ = ⌊X / D⌋` and `zrem (K * X) (K * D) = K * zrem X D`. -/
theorem zfloor_scale_common (X : ZT n) (K D : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ZT.eq (zfloor (ZT.ofNat K * X) (K * D)) (zfloor X D) ⋏
      (zrem (ZT.ofNat K * X) (K * D) ≐ K * zrem X D) := by
  have hKD := Common.one_le_mul K D hK hD
  have dm := zfloor_div_mod X D hD
  have eX := ZT.toZ_eq dm.andE₁
  have hrLt : Γ ⊢[PRAAx] lt (zrem X D) D := dm.andE₂
  have hKrLt : Γ ⊢[PRAAx] lt (K * zrem X D) (K * D) := by
    refine le_of_comb (sl hK * sl hrLt + sl hK + sl hrLt) ?_
      (nn_add (nn_add (nn_mul (nn_sl hK) (nn_sl hrLt)) (nn_sl hK)) (nn_sl hrLt))
    simp only [sl, one, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ,
      LeanProofs.IPRA.Q.mk_zero, map_mul, map_add, map_one, map_zero]
    ring
  have hlo : Γ ⊢[PRAAx] zle (ZT.ofNat (K * D) * zfloor X D) (ZT.ofNat K * X) := by
    refine zle_of_comb (𝔞(K * zrem X D)) ?_ (nn_term _)
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul] at eX ⊢
    linear_combination 𝔞(K) * eX
  have hhi : Γ ⊢[PRAAx] zle (ZT.ofNat K * X + ZT.ofNat one)
      (ZT.ofNat (K * D) * (zfloor X D + ZT.ofNat one)) := by
    refine zle_of_comb (sl hKrLt) ?_ (nn_sl hKrLt)
    simp only [sl, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, one,
      LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
      map_mul, map_add, map_one, map_zero] at eX ⊢
    linear_combination - 𝔞(K) * eX
  have dmK := zfloor_div_mod (ZT.ofNat K * X) (K * D) hKD
  have hRemEq : Γ ⊢[PRAAx] zrem (ZT.ofNat K * X) (K * D) ≐ K * zrem X D := by
    have eKX := ZT.toZ_eq dmK.andE₁
    have eFl := ZT.toZ_eq (zfloor_unique (zfloor X D) (ZT.ofNat K * X) (K * D) hKD hlo hhi)
    apply deriveNat
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul] at eX eKX eFl ⊢
    linear_combination - eKX + 𝔞(K) * eX + 𝔞(K) * 𝔞(D) * eFl
  exact .andI
    (ZT.derive (ZT.toZ_eq (zfloor_unique (zfloor X D) (ZT.ofNat K * X) (K * D) hKD hlo hhi)).symm)
    hRemEq

/-- Scaling both dividend and divisor of `zceil` by `K ≥ 1`:
`⌈(K * X) / (K * D)⌉ = ⌈X / D⌉`. -/
theorem zceil_scale_common (X : ZT n) (K D : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ZT.eq (zceil (ZT.ofNat K * X) (K * D)) (zceil X D) := by
  have hKD := Common.one_le_mul K D hK hD
  have hNeg : Γ ⊢[PRAAx] ZT.eq (- (ZT.ofNat K * X)) (ZT.ofNat K * (- X)) :=
    ZT.derive (by simp only [ZT.toZ_neg, ZT.toZ_mul]; ring)
  have e1 := ZT.toZ_eq (zfloor_congr (K * D) hKD hNeg)
  have e2 := ZT.toZ_eq (zfloor_scale_common (- X) K D hK hD).andE₁
  apply ZT.derive
  unfold zceil
  simp only [ZT.toZ_neg]
  linear_combination - e1 - e2

private theorem zfloor_congr_den (X : ZT n) {D D' : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hDD' : Γ ⊢[PRAAx] D ≐ D') :
    Γ ⊢[PRAAx] ZT.eq (zfloor X D) (zfloor X D') ⋏ (zrem X D ≐ zrem X D') := by
  have hD' : Γ ⊢[PRAAx] le one D' := le_congr (.eqRefl one) hDD' hD
  have bD := zfloor_bounds X D hD
  have eD := natEq hDD'
  have hlo : Γ ⊢[PRAAx] zle (ZT.ofNat D' * zfloor X D) X := by
    refine zle_of_comb (zsl bD.andE₁) ?_ (nn_zsl bD.andE₁)
    simp only [zsl_def, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, ← eD]
  have hhi : Γ ⊢[PRAAx] zle (X + ZT.ofNat one) (ZT.ofNat D' * (zfloor X D + ZT.ofNat one)) := by
    refine zle_of_comb (zsl bD.andE₂) ?_ (nn_zsl bD.andE₂)
    simp only [zsl_def, ZT.toZ_sub, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, ← eD]
  have hFl := zfloor_unique (zfloor X D) X D' hD' hlo hhi
  have dm1 := zfloor_div_mod X D hD
  have dm2 := zfloor_div_mod X D' hD'
  have hRem : Γ ⊢[PRAAx] zrem X D ≐ zrem X D' := by
    have e1 := ZT.toZ_eq dm1.andE₁
    have e2 := ZT.toZ_eq dm2.andE₁
    have ef := ZT.toZ_eq hFl
    apply deriveNat
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, ← eD] at e1 e2 ef ⊢
    linear_combination - e1 + e2 - 𝔞(D) * ef
  exact .andI hFl hRem

private theorem zceil_congr_den (X : ZT n) {D D' : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hDD' : Γ ⊢[PRAAx] D ≐ D') :
    Γ ⊢[PRAAx] ZT.eq (zceil X D) (zceil X D') := by
  have ef := ZT.toZ_eq (zfloor_congr_den (- X) hD hDD').andE₁
  apply ZT.derive
  unfold zceil
  simp only [ZT.toZ_neg]
  linear_combination - ef

/-- General-`E` split ceiling threshold `perCopy + ⌊D r T / (E F)⌋ - ⌈D W / (P F)⌉`
(`sections/rh_price.tex` Proposition `fr:prop:split`, line 215). -/
def splitMaximumT (E F D P r v ℓ U : PTm n) (T W : ZT n) : ZT n :=
  ZT.ofNat (perCopy r v ℓ U) +
    zfloor (ZT.ofNat (D * r) * T) (E * F) -
    zceil (ZT.ofNat D * W) (P * F)

/-- General-`E` split ceiling threshold specialized to `T_* = periodCredit E m c H a p`. -/
def splitMaximum (E F D m c H a p P r v ℓ U : PTm n) (W : ZT n) : ZT n :=
  splitMaximumT E F D P r v ℓ U (periodCredit E m c H a p) W

/-- Optimal split witness `A_min = arch` for Proposition `fr:prop:split`. -/
def splitOptA (arch : ZT n) : ZT n := arch

/-- Optimal split witness `B_min = ⌈D W / (P F)⌉` for Proposition `fr:prop:split`. -/
def splitOptB (D P F : PTm n) (W : ZT n) : ZT n :=
  zceil (ZT.ofNat D * W) (P * F)

/-- Optimal split witness `G_min = E (arch + B_min - perCopy)` for Proposition `fr:prop:split`. -/
def splitOptG (E D P F r v ℓ U : PTm n) (arch W : ZT n) : ZT n :=
  ZT.ofNat E * (arch + splitOptB D P F W - ZT.ofNat (perCopy r v ℓ U))

/-- **Proposition `fr:prop:split`, Necessity for Arbitrary `E ≥ 1` (`sections/rh_price.tex` line 215)**:
For any `1 ≤ E, 1 ≤ P, 1 ≤ F` and *any* signed auxiliary prices `(A, B, G)` satisfying the four
split inequalities, `arch ≤ splitMaximum E F D m c H a p P r v ℓ U W`. -/
theorem split_witnesses_necessary_general (E F D m c H a p P r v ℓ U : PTm n)
    (arch W A B G : ZT n)
    (hE : Γ ⊢[PRAAx] le one E) (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] zle arch A)
    (hw : Γ ⊢[PRAAx] zle (ZT.ofNat D * W) (ZT.ofNat (P * F) * B))
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat E * (A + B - ZT.ofNat (perCopy r v ℓ U))) G)
    (period : Γ ⊢[PRAAx] zle (ZT.ofNat F * G)
      (ZT.ofNat (D * r) * (ZT.ofNat (m * c * H) - ZT.ofNat (E * a * c * p)))) :
    Γ ⊢[PRAAx] zle arch (splitMaximum E F D m c H a p P r v ℓ U W) := by
  let T := periodCredit E m c H a p
  have hPF := Common.one_le_mul P F hP hF
  have hG : Γ ⊢[PRAAx] zle G (zfloor (ZT.ofNat (D * r) * T) F) :=
    le_zfloor G (ZT.ofNat (D * r) * T) F hF period
  have hEab : Γ ⊢[PRAAx] zle (ZT.ofNat E * (A + B - ZT.ofNat (perCopy r v ℓ U)))
      (zfloor (ZT.ofNat (D * r) * T) F) := by
    ipra_zle zsl budget + zsl hG
  have hAb : Γ ⊢[PRAAx] zle (A + B - ZT.ofNat (perCopy r v ℓ U))
      (zfloor (zfloor (ZT.ofNat (D * r) * T) F) E) :=
    le_zfloor _ _ E hE hEab
  have hIter := zfloor_iterated (ZT.ofNat (D * r) * T) F E hF hE
  have hAbEF : Γ ⊢[PRAAx] zle (A + B - ZT.ofNat (perCopy r v ℓ U))
      (zfloor (ZT.ofNat (D * r) * T) (E * F)) :=
    zle_congr (ZT.derive rfl) hIter hAb
  have hB : Γ ⊢[PRAAx] zle (zceil (ZT.ofNat D * W) (P * F)) B :=
    zceil_le (ZT.ofNat D * W) B (P * F) hPF hw
  unfold splitMaximum splitMaximumT
  dsimp only [T] at hAbEF
  ipra_zle zsl ha + zsl hAbEF + zsl hB

/-- **Proposition `fr:prop:split`, Constructive Sufficiency for Arbitrary `E ≥ 1`
(`sections/rh_price.tex` lines 213–224)**:
Conversely, whenever `arch ≤ splitMaximum E F D m c H a p P r v ℓ U W` (`1 ≤ E, 1 ≤ P, 1 ≤ F`),
the explicit successive minima `(splitOptA, splitOptB, splitOptG)` satisfy all four split
inequalities (and therefore `originalNet`). -/
theorem split_witnesses_sufficient_general (E F D m c H a p P r v ℓ U : PTm n)
    (arch W : ZT n)
    (hE : Γ ⊢[PRAAx] le one E) (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F)
    (hCap : Γ ⊢[PRAAx] zle arch (splitMaximum E F D m c H a p P r v ℓ U W)) :
    let A := splitOptA arch
    let B := splitOptB D P F W
    let G := splitOptG E D P F r v ℓ U arch W
    Γ ⊢[PRAAx]
      zle arch A ⋏
      (zle (ZT.ofNat D * W) (ZT.ofNat (P * F) * B) ⋏
        (zle (ZT.ofNat E * (A + B - ZT.ofNat (perCopy r v ℓ U))) G ⋏
          (zle (ZT.ofNat F * G)
            (ZT.ofNat (D * r) * (ZT.ofNat (m * c * H) - ZT.ofNat (E * a * c * p))) ⋏
           originalNet E F D m c H a p P r v ℓ U arch W))) := by
  intro A B G
  have hPF := Common.one_le_mul P F hP hF
  have hEF := Common.one_le_mul E F hE hF
  have c1 : Γ ⊢[PRAAx] zle arch A := by
    dsimp only [A, splitOptA]; ipra_zle 0
  have c2 : Γ ⊢[PRAAx] zle (ZT.ofNat D * W) (ZT.ofNat (P * F) * B) :=
    (zceil_bounds (ZT.ofNat D * W) (P * F) hPF).andE₁
  have c3 : Γ ⊢[PRAAx] zle (ZT.ofNat E * (A + B - ZT.ofNat (perCopy r v ℓ U))) G := by
    dsimp only [A, B, G, splitOptA, splitOptG]; ipra_zle 0
  have hFlLo := (zfloor_bounds (ZT.ofNat (D * r) * periodCredit E m c H a p) (E * F) hEF).andE₁
  have c4 : Γ ⊢[PRAAx] zle (ZT.ofNat F * G)
      (ZT.ofNat (D * r) * (ZT.ofNat (m * c * H) - ZT.ofNat (E * a * c * p))) := by
    dsimp only [splitMaximum, splitMaximumT] at hCap
    dsimp only [G, splitOptG, B, splitOptB]
    dsimp only [periodCredit] at hCap hFlLo
    refine zle_of_comb (𝔞(E * F) * zsl hCap + zsl hFlLo) ?_
      (nn_add (nn_mul (nn_term _) (nn_zsl hCap)) (nn_zsl hFlLo))
    simp only [zsl_def, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat,
      LeanProofs.IPRA.Q.mk_mul, map_mul]
    ring
  have c5 := SignedNetBudget.net_of_split E F D m c H a p P r v ℓ U arch W A B G c1 c2 c3 c4
  exact .andI c1 (.andI c2 (.andI c3 (.andI c4 c5)))

/-- **Proposition `fr:prop:split`, Exact `+1` vs `0` Remainder Dichotomy for Arbitrary `E ≥ 1`
(`sections/rh_price.tex` lines 217–221 & `Frontier.split_gap`)**:
For `1 ≤ E, 1 ≤ P, 1 ≤ F` and any signed period credit `T` and residual `W`:
1. `splitMaximumT ≤ archMaximumT ≤ splitMaximumT + 1`;
2. `archMaximumT - splitMaximumT = 1` when `0 < E * zrem (D W) (P F) ≤ P * zrem (D r T) (E F)`;
3. `archMaximumT - splitMaximumT = 0` when `zrem (D W) (P F) = 0` or
   `P * zrem (D r T) (E F) < E * zrem (D W) (P F)`. -/
theorem split_vs_unsplit_exact_dichotomy (E F D P r v ℓ U : PTm n) (T W : ZT n)
    (hE : Γ ⊢[PRAAx] le one E) (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F) :
    let exactMax := archMaximumT E F D P r v ℓ U T W
    let splitMax := splitMaximumT E F D P r v ℓ U T W
    let rA := P * zrem (ZT.ofNat (D * r) * T) (E * F)
    let rB := E * zrem (ZT.ofNat D * W) (P * F)
    Γ ⊢[PRAAx]
      zle splitMax exactMax ⋏
      (zle exactMax (splitMax + ZT.ofNat one) ⋏
        ((lt zero rB ⋏ le rB rA ⟶ ZT.eq (exactMax - splitMax) (ZT.ofNat one)) ⋏
         ((zrem (ZT.ofNat D * W) (P * F) ≐ zero ⟶ ZT.eq (exactMax - splitMax) (ZT.ofNat zero)) ⋏
          (lt rA rB ⟶ ZT.eq (exactMax - splitMax) (ZT.ofNat zero))))) := by
  intro exactMax splitMax rA rB
  have hEF := Common.one_le_mul E F hE hF
  have hPF := Common.one_le_mul P F hP hF
  have hEPF := Common.one_le_mul E (P * F) hE hPF
  have hPEF := Common.one_le_mul P (E * F) hP hEF
  let XA := ZT.ofNat P * (ZT.ofNat (D * r) * T)
  let XB := ZT.ofNat E * (ZT.ofNat D * W)
  let M := E * P * F
  have eM1 : Γ ⊢[PRAAx] P * (E * F) ≐ M := by
    dsimp only [M]; apply deriveNat; simp only [LeanProofs.IPRA.Q.mk_mul, map_mul]; ring
  have eM2 : Γ ⊢[PRAAx] E * (P * F) ≐ M := by
    dsimp only [M]; apply deriveNat; simp only [LeanProofs.IPRA.Q.mk_mul, map_mul]; ring
  have hM : Γ ⊢[PRAAx] le one M := le_congr (.eqRefl one) eM2 hEPF
  have scA := zfloor_scale_common (ZT.ofNat (D * r) * T) P (E * F) hP hEF
  have cgA := zfloor_congr_den XA hPEF eM1
  have eFlA : ZT.toZ Γ (zfloor XA M) = ZT.toZ Γ (zfloor (ZT.ofNat (D * r) * T) (E * F)) :=
    (ZT.toZ_eq cgA.andE₁).symm.trans (ZT.toZ_eq scA.andE₁)
  have hRemA : Γ ⊢[PRAAx] zrem XA M ≐ rA :=
    cgA.andE₂.eqSymm.eqTrans scA.andE₂
  have scB := zfloor_scale_common (ZT.ofNat D * W) E (P * F) hE hPF
  have scCeilB := zceil_scale_common (ZT.ofNat D * W) E (P * F) hE hPF
  have cgB := zfloor_congr_den XB hEPF eM2
  have cgCeilB := zceil_congr_den XB hEPF eM2
  have eCeilB : ZT.toZ Γ (zceil XB M) = ZT.toZ Γ (zceil (ZT.ofNat D * W) (P * F)) :=
    (ZT.toZ_eq cgCeilB).symm.trans (ZT.toZ_eq scCeilB)
  have hRemB : Γ ⊢[PRAAx] zrem XB M ≐ rB :=
    cgB.andE₂.eqSymm.eqTrans scB.andE₂
  have hXeq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (D * P * r) * T - ZT.ofNat (E * D) * W) (XA - XB) := by
    apply ZT.derive
    dsimp only [XA, XB]
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul]
    ring
  have eFlDiff := ZT.toZ_eq (zfloor_congr M hM hXeq)
  have eGapEq : ZT.toZ Γ (exactMax - splitMax) =
      ZT.toZ Γ (zfloor (XA - XB) M - (zfloor XA M - zceil XB M)) := by
    change ZT.toZ Γ (archMaximumT E F D P r v ℓ U T W - splitMaximumT E F D P r v ℓ U T W) =
      ZT.toZ Γ (zfloor (XA - XB) M - (zfloor XA M - zceil XB M))
    unfold archMaximumT splitMaximumT
    change ZT.toZ Γ ((ZT.ofNat (perCopy r v ℓ U) +
        zfloor (ZT.ofNat (D * P * r) * T - ZT.ofNat (E * D) * W) M) -
      (ZT.ofNat (perCopy r v ℓ U) +
        zfloor (ZT.ofNat (D * r) * T) (E * F) - zceil (ZT.ofNat D * W) (P * F))) =
      ZT.toZ Γ (zfloor (XA - XB) M - (zfloor XA M - zceil XB M))
    simp only [ZT.toZ_sub, ZT.toZ_add]
    rw [eFlDiff, ← eFlA, ← eCeilB]
    ring
  have hGapPrf : Γ ⊢[PRAAx]
      ZT.eq (exactMax - splitMax) (zfloor (XA - XB) M - (zfloor XA M - zceil XB M)) :=
    ZT.derive eGapEq
  have hGapBounds := zfloor_sub_split_gap XA XB M hM
  have b1 : Γ ⊢[PRAAx] zle splitMax exactMax := by
    refine zle_of_comb (zsl hGapBounds.andE₁) ?_ (nn_zsl hGapBounds.andE₁)
    have eg := eGapEq
    simp only [zsl_def, ZT.toZ_sub] at eg ⊢
    linear_combination eg
  have b2 : Γ ⊢[PRAAx] zle exactMax (splitMax + ZT.ofNat one) := by
    refine zle_of_comb (zsl hGapBounds.andE₂) ?_ (nn_zsl hGapBounds.andE₂)
    have eg := eGapEq
    simp only [zsl_def, ZT.toZ_sub, ZT.toZ_add] at eg ⊢
    linear_combination - eg
  have b3 : Γ ⊢[PRAAx] lt zero rB ⋏ le rB rA ⟶ ZT.eq (exactMax - splitMax) (ZT.ofNat one) := by
    refine .impI ?_
    let Δ := (lt zero rB ⋏ le rB rA) :: Γ
    have h0 : Δ ⊢[PRAAx] lt zero rB ⋏ le rB rA := Prf.hyp0
    have hspos : Δ ⊢[PRAAx] lt zero (zrem XB M) := lt_congr (.eqRefl zero) hRemB.wk.eqSymm h0.andE₁
    have hsle : Δ ⊢[PRAAx] le (zrem XB M) (zrem XA M) := le_congr hRemB.wk.eqSymm hRemA.wk.eqSymm h0.andE₂
    have ho := ZT.toZ_eq (zfloor_sub_split_gap_one (Γ := Δ) XA XB M hM.wk hspos hsle)
    have eg := ZT.toZ_eq (hGapPrf.wk (ψ := lt zero rB ⋏ le rB rA))
    exact ZT.derive (eg.trans ho)
  have b4 : Γ ⊢[PRAAx] zrem (ZT.ofNat D * W) (P * F) ≐ zero ⟶
      ZT.eq (exactMax - splitMax) (ZT.ofNat zero) := by
    refine .impI ?_
    let Δ := (zrem (ZT.ofNat D * W) (P * F) ≐ zero) :: Γ
    have hs0 : Δ ⊢[PRAAx] zrem XB M ≐ zero :=
      hRemB.wk.eqTrans ((congrMul (.eqRefl E) Prf.hyp0).eqTrans (mul_zero E))
    have hz := ZT.toZ_eq (zfloor_sub_split_gap_zero_of_rem_zero (Γ := Δ) XA XB M hM.wk hs0)
    have eg := ZT.toZ_eq (hGapPrf.wk (ψ := zrem (ZT.ofNat D * W) (P * F) ≐ zero))
    exact ZT.derive (eg.trans hz)
  have b5 : Γ ⊢[PRAAx] lt rA rB ⟶ ZT.eq (exactMax - splitMax) (ZT.ofNat zero) := by
    refine .impI ?_
    let Δ := lt rA rB :: Γ
    have hlt : Δ ⊢[PRAAx] lt (zrem XA M) (zrem XB M) :=
      lt_congr hRemA.wk.eqSymm hRemB.wk.eqSymm Prf.hyp0
    have hz := ZT.toZ_eq (zfloor_sub_split_gap_zero_of_rem_lt (Γ := Δ) XA XB M hM.wk hlt)
    have eg := ZT.toZ_eq (hGapPrf.wk (ψ := lt rA rB))
    exact ZT.derive (eg.trans hz)
  exact .andI b1 (.andI b2 (.andI b3 (.andI b4 b5)))

/-! ## Section 3: Exact Joint-Gain Cancellation & Three-Budget `originalNet` Bridge (`rh_price.tex` §3.4) -/

/-- Gain-free stack summand `h r (m X H - L) + H S (2 (e + t) - g) + ε` (`sections/rh_price.tex`
line 423), obtained after cancelling `- 2 S H h r k` against the common signed gain `G`. -/
def gainFreeStackTerm (H S h r m X L : PTm n) (e t g ε : ZT n) : ZT n :=
  ZT.ofNat (h * r) * (ZT.ofNat (m * X * H) - ZT.ofNat L) +
    ZT.ofNat (H * S) * (ZT.ofNat two * (e + t) - g) + ε

/-- Common signed gain `G = 2 E D₀ H S h r ∑_{p < N} ω_p k_p` (`sections/rh_price.tex` line 416). -/
def commonSignedGain (E D₀ H S h r : PTm n) (ω : PTm 2) (k : ZB) (N xw xk : PTm n) : ZT n :=
  ZT.ofNat (two * E * D₀ * H * S * h * r) * (weightedNatZB ω k).sum N (pairT xw xk)

/-- Pointwise cancellation of the local gain `k` between `stackFee + ε` and `2 (H h) (S r) k`:
`gainFreeStackTerm = (stackFee + ε) + 2 (H * h) (S * r) * k`. -/
theorem gainFreeStackTerm_eq_stackFee_add_gain (H S h r m X L : PTm n) (k e t g ε : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (gainFreeStackTerm H S h r m X L e t g ε)
      ((stackFee H S h r m X L k e t g + ε) + ZT.ofNat (two * (H * h) * (S * r)) * k) := by
  apply ZT.derive
  unfold gainFreeStackTerm stackFee
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul]
  ring

/-- **Exact Weighted Joint-Gain Cancellation Identity (`sections/rh_price.tex` lines 420–424)**:
For any upper row `U` and gain-free row `C` satisfying
`C_p = U_p + 2 (H * h) (S * r) k_p` for every `p < N` (in particular when
`U_p = stackFee_p + ε_p` and `C_p = gainFreeStackTerm_p`),
`E D₀ W(U) + G = E D₀ W(C)` holds as an exact signed integer equality in `Prf PRAAx`,
even when `k_p` and `G` are negative. -/
theorem joint_gain_weighted_cancellation_eq (ω : PTm 2) (U C k : ZB)
    (N E D₀ H S h r xw xU xC xk : PTm n)
    (hRows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (C.val (var 0) (Syn.shift xC))
        (U.val (var 0) (Syn.shift xU) +
          ZT.ofNat (Syn.shift (two * (H * h) * (S * r))) * k.val (var 0) (Syn.shift xk)))) :
    let WU := (weightedNatZB ω U).sum N (pairT xw xU)
    let WC := (weightedNatZB ω C).sum N (pairT xw xC)
    let G := commonSignedGain E D₀ H S h r ω k N xw xk
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (E * D₀) * WU + G) (ZT.ofNat (E * D₀) * WC) := by
  intro WU WC G
  have hDecomp := weighted_defect_sum_decomposition ω C U k N (H * h) (S * r) xw xC xU xk hRows
  have ed := ZT.toZ_eq hDecomp
  apply ZT.derive
  dsimp only [WU, WC, G, commonSignedGain] at ed ⊢
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul] at ed ⊢
  linear_combination - 𝔞(E) * 𝔞(D₀) * ed

/-- **Three-Budget Joint-Gain Bridge to `originalNet` (`sections/rh_price.tex` §3.4 lines 414–426)**:
Given:
1. `W_R ≤ W_U` (weighted exact valuation row bounded by weighted upper row `U`),
2. `C_p = U_p + 2 (H * h) (S * r) k_p` for all `p < N` (so `E D₀ W_U + G = E D₀ W_C`),
3. Archimedean gain error budget: `E P F (arch - perCopy r v ℓ U₀) - G ≤ E_A`,
4. Prime/local error budget: `E D₀ W_C ≤ E_P`,
5. Combined period budget: `E_A + E_P ≤ D₀ P r (m_lifts c_places J - E a₀ c_places l_star)`,
derives `originalNet E F D₀ m_lifts c_places J a₀ l_star P r v ℓ U₀ arch W_R` in `Prf PRAAx`
without restriction on the sign of `G`, `E_A`, or `E_P`. -/
theorem originalNet_of_joint_gain_budgets (ω : PTm 2) (U C k : ZB)
    (N E F D₀ m_lifts c_places J a₀ l_star P H S h r v ℓ U₀ xw xU xC xk : PTm n)
    (arch WR EA EP : ZT n)
    (hWR : Γ ⊢[PRAAx] zle WR ((weightedNatZB ω U).sum N (pairT xw xU)))
    (hRows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (C.val (var 0) (Syn.shift xC))
        (U.val (var 0) (Syn.shift xU) +
          ZT.ofNat (Syn.shift (two * (H * h) * (S * r))) * k.val (var 0) (Syn.shift xk))))
    (hArch : Γ ⊢[PRAAx] zle
      (ZT.ofNat (E * P * F) * (arch - ZT.ofNat (perCopy r v ℓ U₀)) -
        commonSignedGain E D₀ H S h r ω k N xw xk) EA)
    (hPrime : Γ ⊢[PRAAx] zle
      (ZT.ofNat (E * D₀) * (weightedNatZB ω C).sum N (pairT xw xC)) EP)
    (hTotal : Γ ⊢[PRAAx] zle (EA + EP)
      (ZT.ofNat (D₀ * P * r) *
        (ZT.ofNat (m_lifts * c_places * J) - ZT.ofNat (E * a₀ * c_places * l_star)))) :
    Γ ⊢[PRAAx] originalNet E F D₀ m_lifts c_places J a₀ l_star P r v ℓ U₀ arch WR := by
  let WU := (weightedNatZB ω U).sum N (pairT xw xU)
  let G := commonSignedGain E D₀ H S h r ω k N xw xk
  have hCancel := joint_gain_weighted_cancellation_eq ω U C k N E D₀ H S h r xw xU xC xk hRows
  have hPrimeG : Γ ⊢[PRAAx] zle (ZT.ofNat (E * D₀) * WU + G) EP :=
    zle_congr (ZT.derive (ZT.toZ_eq hCancel).symm) (ZT.derive rfl) hPrime
  have hJoint := signed_cancellation_le
    (ZT.ofNat (E * P * F) * (arch - ZT.ofNat (perCopy r v ℓ U₀)))
    (ZT.ofNat (E * D₀) * WU) G EA EP _ hArch hPrimeG hTotal
  unfold originalNet
  refine zle_of_comb (zsl hJoint + 𝔞(E * D₀) * zsl hWR) ?_
    (nn_add (nn_zsl hJoint) (nn_mul (nn_term _) (nn_zsl hWR)))
  simp only [zsl_def, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat,
    LeanProofs.IPRA.Q.mk_mul, map_mul]
  ring

end LeanProofs.IPRA.Foundations.MenuSurvivorAndSplitBudget
