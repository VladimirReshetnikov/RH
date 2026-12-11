import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Two finite recurrences with the same multiplier of modulus at most
one accumulate only their initial discrepancy and the sum of the
individual cell errors. The induction is over the original arithmetic
formulas of the finite rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalApproximateRecurrence

open_ipra
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalRoundedPower (multiply_distance_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def step (f g m : PTm 2) (N x y z A C D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    let i := var 0
    let a := inst2 f i (Syn.shift x)
    let b := inst2 g i (Syn.shift y)
    let w := inst2 m i (Syn.shift z)
    bounded w one one ⋏
      (distanceBounded (inst2 f (succ i) (Syn.shift x)) (qmul w a) (Syn.shift A) (Syn.shift D) ⋏
       distanceBounded (inst2 g (succ i) (Syn.shift y)) (qmul w b) (Syn.shift C) (Syn.shift D)))

ipra_subst step [Syn.subst_shift,Syn.shift_subst,one,PTm.subst_succ,PTm.subst_zero]

theorem step_at (f g m : PTm 2) (N x y z A C D i : PTm n)
    (h : Γ ⊢[PRAAx] step f g m N x y z A C D) (hi : Γ ⊢[PRAAx] lt i N) :
    let w := inst2 m i z
    Γ ⊢[PRAAx] bounded w one one ⋏
      (distanceBounded (inst2 f (succ i) x) (qmul w (inst2 f i x)) A D ⋏
       distanceBounded (inst2 g (succ i) y) (qmul w (inst2 g i y)) C D) := by
  have atI := h.allE i
  simp only [Fm.subst_imp, Fm.subst_and, subst_lt, subst_bounded, subst_distanceBounded,
    subst_qmul, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_succ,
    PTm.subst_zero, one] at atI
  exact atI.impE hi

private theorem next_bound (u v u' v' w A C T D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] bounded w one one)
    (near : Γ ⊢[PRAAx] distanceBounded u v T D)
    (left : Γ ⊢[PRAAx] distanceBounded u' (qmul w u) A D)
    (right : Γ ⊢[PRAAx] distanceBounded v' (qmul w v) C D) :
    Γ ⊢[PRAAx] distanceBounded u' v' (T+(A+C)) D := by
  have mid := multiply_distance_bound w u v T D hD hw near
  have first := distance_triangle_same _ _ _ _ _ D hD left mid
  have all := distance_triangle_same _ _ _ _ _ D hD first (distance_symmetric _ _ _ _ hD right)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) all

private def invariant (f g : PTm 2) (i N x y T S D : PTm n) : Fm PTm n :=
  le i N ⟶ distanceBounded (inst2 f i x) (inst2 g i y) (T+i*S) D

ipra_subst invariant

/-- A prefix of a stable recurrence accumulates the two local errors
only through the selected endpoint. -/
theorem accumulated_error_at (f g m : PTm 2) (N i x y z T A C D : PTm n)
    (hi : Γ ⊢[PRAAx] le i N) (hD : Γ ⊢[PRAAx] le one D) (initial : Γ ⊢[PRAAx] distanceBounded (inst2 f zero x) (inst2 g zero y) T D)
    (rows : Γ ⊢[PRAAx] step f g m N x y z A C D) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 g i y) (T+i*(A+C)) D := by
  let sh (u : PTm n) := Syn.shift u
  have rows' : Γ.map Fm.shift ⊢[PRAAx] step f g m (sh N) (sh x) (sh y) (sh z) (sh A) (sh C) (sh D) := by
    simpa only [Fm.shift, Syn.shift, sh, subst_step] using rows.shift
  have all : Γ ⊢[PRAAx] .all (invariant f g (var 0) (sh N) (sh x) (sh y) (sh T) (sh A+sh C) (sh D)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_invariant, sh, PTm.subst_add]
    · have base : Γ ⊢[PRAAx] invariant f g zero N x y T (A+C) D :=
        .impI (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) initial.wk)
      simpa only [sh, Syn.subst_inst_shift, PTm.subst_add] using base
    · let i : PTm (n+1) := var 0
      let stepInv := invariant f g i (sh N) (sh x) (sh y) (sh T) (sh A+sh C) (sh D)
      let Δ := stepInv :: Γ.map Fm.shift
      have advance : Δ ⊢[PRAAx] invariant f g (succ i) (sh N) (sh x) (sh y) (sh T) (sh A+sh C) (sh D) := by
        ipra_enter [hi] using [invariant]
        have old : le (succ i) (sh N) :: Δ ⊢[PRAAx] stepInv := Prf.hyp1
        have ih := old.impE (le_trans (le_succ_self i) hi)
        have stepData := step_at f g m (sh N) (sh x) (sh y) (sh z) (sh A) (sh C) (sh D) i rows'.wk.wk hi
        have resultStep := next_bound _ _ _ _ _ _ _ _ _ (Order.shift_one_le hD).wk.wk
          stepData.andE₁ ih stepData.andE₂.andE₁ stepData.andE₂.andE₂
        exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) resultStep
      simpa only [i, sh, Δ, stepInv, subst_repl_shift] using advance
  have result : Γ ⊢[PRAAx] invariant f g i N x y T (A+C) D := by
    simpa only [subst_invariant, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, sh, PTm.subst_add] using all.allE i
  exact result.impE hi

theorem accumulated_error (f g m : PTm 2) (N x y z T A C D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (initial : Γ ⊢[PRAAx] distanceBounded (inst2 f zero x) (inst2 g zero y) T D)
    (rows : Γ ⊢[PRAAx] step f g m N x y z A C D) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f N x) (inst2 g N y) (T+N*(A+C)) D :=
  accumulated_error_at f g m N N x y z T A C D (le_refl N) hD initial rows

#print axioms accumulated_error

end LeanProofs.IPRA.Analysis.GaussianRationalApproximateRecurrence
