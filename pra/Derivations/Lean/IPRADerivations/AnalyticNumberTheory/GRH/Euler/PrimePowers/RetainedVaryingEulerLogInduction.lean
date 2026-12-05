import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-! Bounded object induction for growing Gaussian prefix comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogInduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open GaussianRationalMetric (distanceBounded subst_distanceBounded boundedSyntax qsub)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem extend_prefix (f g : PTm 2) (x y j A B E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hAB : Γ ⊢[PRAAx] le A B)
    (earlier : Γ ⊢[PRAAx] termsDistance f g j x y A E)
    (next : Γ ⊢[PRAAx] distanceBounded (inst2 f j x) (inst2 g j y) B E) :
    Γ ⊢[PRAAx] termsDistance f g (succ j) x y B E := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,PTm.subst_succ]
  let sh (w : PTm n) := Syn.shift w
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (sh j)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (succ (sh j)) := Prf.hyp0
  have hE' : Δ ⊢[PRAAx] le one (sh E) := (Order.shift_one_le hE).wk
  have hAB' : Δ ⊢[PRAAx] le (sh A) (sh B) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le] using hAB.shift.wk
  have earlier' : Δ ⊢[PRAAx] termsDistance f g (sh j) (sh x) (sh y) (sh A) (sh E) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_termsDistance] using earlier.shift.wk
  have next' : Δ ⊢[PRAAx] distanceBounded (inst2 f (sh j) (sh x))
      (inst2 g (sh j) (sh y)) (sh B) (sh E) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_distanceBounded,subst_inst2] using next.shift.wk
  refine .orE (Order.lt_succ_cases hi) ?_ ?_
  · exact distance_radius_mono_same hE'.wk hAB'.wk
      (term_distance_at f g _ _ _ _ _ i earlier'.wk Prf.hyp0)
  · exact distance_congr (congrInst2 f Prf.hyp0 (.eqRefl _)).eqSymm
      (congrInst2 g Prf.hyp0 (.eqRefl _)).eqSymm (.eqRefl _) (.eqRefl _) next'.wk

private def comparisonLaw (f g : PTm 2) (k x y C E j : PTm n) : Fm PTm n :=
  le j (succ k) ⟶ termsDistance f g j x y (pw C j) E

ipra_subst comparisonLaw [subst_termsDistance,pw,subst_ap2,PTm.subst_succ]

private def comparisonSyntax (f g : PTm 2) (k x y C E j : PTm n) : BFm n :=
  .imp (.le j (succ k)) (.all j
    (boundedSyntax (qsub (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))
      (Syn.shift (pw C j)) (Syn.shift E)))

/-- Reflect the bounded prefix comparison into an iPRA induction
invariant. The numerical order j ranges through the original data. -/
theorem comparison_induction (f g : PTm 2) (k x y C E : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E)
    (step : Γ ⊢[PRAAx] .all (let sh (w : PTm n) := Syn.shift w
      let j := var 0
      lt j (succ (sh k)) ⟶
      (termsDistance f g j (sh x) (sh y) (pw (sh C) j) (sh E) ⟶
        distanceBounded (inst2 f j (sh x)) (inst2 g j (sh y)) (pw (sh C) (succ j)) (sh E)))) :
    Γ ⊢[PRAAx] termsDistance f g (succ k) x y (pw C (succ k)) E := by
  let sh (w : PTm n) := Syn.shift w
  let j : PTm (n+1) := var 0
  let P := comparisonLaw f g (sh k) (sh x) (sh y) (sh C) (sh E) j
  let S := comparisonSyntax f g (sh k) (sh x) (sh y) (sh C) (sh E) j
  have syntaxEq : formula S = P := rfl
  have base : Γ ⊢[PRAAx] comparisonLaw f g k x y C E zero := by
    refine .impI (.allI ?_)
    rw [show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
    exact .impI (lt_zero_absurd _ Prf.hyp0)
  have atBase : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P,sh,j,subst_comparisonLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using base
  have nextP : P :: Γ.map Fm.shift ⊢[PRAAx] comparisonLaw f g (sh k) (sh x) (sh y) (sh C) (sh E) (succ j) := by
    refine .impI ?_
    let Δ := le (succ j) (succ (sh k)) :: P :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt j (succ (sh k)) := Prf.hyp0
    have prev : Δ ⊢[PRAAx] termsDistance f g j (sh x) (sh y) (pw (sh C) j) (sh E) :=
      .impE (show Δ ⊢[PRAAx] P from Prf.hyp1) (le_trans (le_succ_self j) hj)
    have follow : Δ ⊢[PRAAx] distanceBounded (inst2 f j (sh x)) (inst2 g j (sh y)) (pw (sh C) (succ j)) (sh E) :=
      .impE (.impE step.allOpen.wk.wk hj) prev
    exact extend_prefix f g _ _ _ _ _ _ (Order.shift_one_le hE).wk.wk
      (pw_le_pw_exp (Order.shift_one_le hC).wk.wk (le_succ_self j)) prev follow
  have atStep : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (repl (succ j)) := by
    simpa only [P,sh,j,subst_comparisonLaw,Syn.subst_var,Syn.repl_zero,subst_repl_shift] using nextP
  have all : Γ ⊢[PRAAx] .all P := by
    rw [← syntaxEq]
    exact induction_of_formula S syntaxEq atBase atStep
  have atK : Γ ⊢[PRAAx] comparisonLaw f g k x y C E (succ k) := by
    simpa only [P,sh,j,subst_comparisonLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE (succ k)
  exact .impE atK (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogInduction
