import IPRADerivations.Algebra.DividedPowers.DerivativeStep

/-! # A finite solution of the cleared curve equations

Write Z for any of the four unknown series and f for its right hand
side. The substitution z ↦ p z gives (i+1) Z[i+1] = p f[i].
The program builds these coefficients even at orders divisible by p. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis.ExponentialScalar
open LeanProofs.IPRA.Algebra
open Coefficients
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable [Coefficients] [ModularCoefficients]

theorem cleared_curve_initial (p k F R S a b N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] entry (clearedCurve p k F R S a b N) zero ≐ curveInitial (pw p k) F R S := by
  have row := curve_history_zero (Γ := Γ) (pw p k) F R S a b N
  refine (derivative_row_at _ _ _ _ _ _ (zero_le _)).eqTrans ?_
  refine Common.congrPairT (Common.congrPairT ?_ ?_) (Common.congrPairT ?_ ?_)
  · exact (scalar_right_congr _ _ _ (readX_row row)).eqTrans (scalar_zero_vec _ _ _)
  · exact (scalar_right_congr _ _ _ (readY_row row)).eqTrans (scalar_zero_vec _ _ _)
  · exact (scalar_right_congr _ _ _ (readV_row row)).eqTrans (scalar_zero_vec _ _ _)
  · exact (scalar_right_congr _ _ _ (readT_row row)).eqTrans
      ((derivative_weight_zero _ _ _ _ hp).eqTrans (coeff_unit_one _ _ _ _ hq hF hR))

def clearedStep (p k F R S a b C i : PTm n) :=
  let q := pw p k
  let scale := coeffScale q F p
  scaledRow q F (succ i) C (succ i) ≐
    curveRow (scale (nextX q F R S a C i)) (scale (taylorY q F R S a C i))
      (scale (nextV q F b C i)) (scale (taylorT q F R S C i))
omit [Coefficients] [ModularCoefficients] in
ipra_subst clearedStep [subst_scaledRow,subst_curveRow,subst_coeffScale,subst_nextX,
  subst_taylorY,subst_nextV,subst_taylorT,pw]

private theorem clear_component {p k F i A B U V : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (new : Γ ⊢[PRAAx] A ≐ coeffScale (pw p k) F (weight p k (succ i+succ i) (succ i)) B)
    (step : Γ ⊢[PRAAx] B ≐ U)
    (old : Γ ⊢[PRAAx] coeffScale (pw p k) F (weight p k (i+i) i) U ≐ V) :
    Γ ⊢[PRAAx] coeffScale (pw p k) F (succ i) A ≐ coeffScale (pw p k) F p V := by
  refine (scalar_right_congr _ _ _ new).eqTrans ((derivative_weight_step _ _ _ _ _ hp).eqTrans ?_)
  exact scalar_right_congr _ _ _ ((scalar_right_congr _ _ _ step).eqTrans old)

theorem cleared_curve_step (p k F R S a b N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] clearedStep p k F R S a b (clearedCurve p k F R S a b N) i := by
  have le := le_of_lt hi
  have step := curve_equations_at (curve_history_equations (pw p k) F R S a b N) hi
  have row := derivative_row_at p k F N (curveHistory (pw p k) F R S a b N) (succ i) hi
  refine Common.congrPairT (Common.congrPairT ?_ ?_) (Common.congrPairT ?_ ?_)
  · exact clear_component hp (readX_row row) (readX_row step)
      (derivative_next_X _ _ _ _ _ _ _ _ _ hp hF le)
  · exact clear_component hp (readY_row row) (readY_row step)
      (derivative_next_Y _ _ _ _ _ _ _ _ _ hp hq hF hR le)
  · exact clear_component hp (readV_row row) (readV_row step)
      (derivative_next_V _ _ _ _ _ _ _ hp hb le)
  · exact clear_component hp (readT_row row) (readT_row step)
      (derivative_next_T _ _ _ _ _ _ _ _ hp hF le)

def clearedEquations (p k F R S a b N C : PTm n) :=
  (entry C zero ≐ curveInitial (pw p k) F R S) ⋏
    Fm.all (lt (var 0) (Syn.shift N) ⟶ clearedStep (Syn.shift p) (Syn.shift k)
      (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift a) (Syn.shift b) (Syn.shift C) (var 0))
omit [Coefficients] [ModularCoefficients] in
ipra_subst clearedEquations [subst_entry,subst_curveInitial,subst_clearedStep,pw,Syn.subst_shift,Syn.shift_subst]

theorem cleared_curve_equations (p k F R S a b N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b) :
    Γ ⊢[PRAAx] clearedEquations p k F R S a b N (clearedCurve p k F R S a b N) := by
  refine .andI (cleared_curve_initial _ _ _ _ _ _ _ _ hp hq hF hR) ?_
  ipra_enter [hi] with [hp,hq,hF,hR,hb] using [subst_clearedCurve,subst_prime,subst_coeffScale,pw]
  exact cleared_curve_step _ _ _ _ _ _ _ _ _ hp hq hF hR hb hi

#print axioms cleared_curve_initial
#print axioms cleared_curve_step
#print axioms cleared_curve_equations

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
