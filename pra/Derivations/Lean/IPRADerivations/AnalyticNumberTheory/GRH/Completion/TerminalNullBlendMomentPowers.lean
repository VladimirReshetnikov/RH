import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentReal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendProjection

/-! Use the same grid monomial matrix for arbitrary lists of exponent codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalReciprocal (power subst_power power_zero power_succ)
open MinorLift (points subst_points point_at)
open MonomialValue (monomial subst_monomial monomial_canonical digit_at)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalFiniteFubini (column)
open GaussianRationalFubini (column_entry)
open TerminalJetChain (first first_at sum_eq)
open RationalGaussianRealPart (realBody real_sum)
open RationalSumLinearity (scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powers (Q m b : PTm 1) (E : PTm 2) : PTm 3 :=
  let x := var 2
  let n := inst1 Q x
  fstT (monomial (points (inst1 m x) n (var 0)) (inst1 b x) n (inst2 E (var 1) x))

theorem powers_at (Q m b : PTm 1) (E : PTm 2) (u j x : PTm n) :
    inst3 (powers Q m b E) u j x = fstT
      (monomial (points (inst1 m x) (inst1 Q x) u) (inst1 b x) (inst1 Q x) (inst2 E j x)) := by
  simp only [powers,inst3,subst_fstT,subst_monomial,subst_points,subst_inst1,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

theorem real_moment_term (d F Q m b e u : PTm n) :
    Γ ⊢[PRAAx] inst2 (realBody MinorMoment.termBody) u (MinorMoment.data d F Q m b e) ≐
      multiply (fstT (MinorLift.weight d F Q u)) (fstT (monomial (points m Q u) b Q e)) := by
  have h := (congrFst (MinorMoment.term_at (Γ := Γ) d F Q m b e u)).eqTrans
    (project_monomial m Q u b e _)
  simpa only [realBody,inst2,subst_fstT] using h

theorem adjusted_read (d F Q h : PTm 1) (u x : PTm n) :
    inst2 (adjusted d F Q h) u x =
      multiply (inst1 h x) (fstT (MinorLift.weight (inst1 d x) (inst1 F x) (inst1 Q x) u)) := by
  simp only [adjusted,inst2,RationalArithmetic.subst_multiply,subst_fstT,MinorLift.subst_weight,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

#print axioms powers_at
#print axioms real_moment_term
#print axioms adjusted_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
