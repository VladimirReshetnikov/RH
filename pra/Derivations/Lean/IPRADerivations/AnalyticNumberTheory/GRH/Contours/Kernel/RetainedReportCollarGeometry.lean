import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisGridDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalPoleOrdinateFloor

/-! Relate the two inequalities for the signed coordinate displacements
to the original report's circular neighborhood of the real-axis query. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportCollarGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr zabs_scale zabs_sq)
open PrincipalPoleOrdinateFloor (height)
open RetainedAxisGridDistance (axisDisplacement withinAxis)
open ComplexLogarithmRemainder (normSq normSq_code)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem doubled_height (S H j : PTm n) :
    Γ ⊢[PRAAx] height (two*j) (S*(two*H)) ≐ two*height j (S*H) :=
  (zabs_congr (v := ZT.ofNat two*(⟨j,S*H⟩ : ZT n)) (by
    rw [ZT.toZ_mul,ZT.toZ_ofNat]
    dsimp only [ZT.toZ]
    ipra_simps
    ring)).eqTrans (zabs_scale _ _)

/-- If both horizontal and vertical errors are within half of the
target radius, the vertex belongs to the exact Euclidean axis disk. -/
theorem within_axis_of_strip (S H i j D : PTm n)
    (x : Γ ⊢[PRAAx] le (two*D*height i S) S)
    (y : Γ ⊢[PRAAx] le (D*height (two*j) (S*(two*H))) S) :
    Γ ⊢[PRAAx] withinAxis S H i j D := by
  let X := height i S
  let Y := height j (S*H)
  let A := D*X+D*Y
  have y' : Γ ⊢[PRAAx] le (two*D*Y) S :=
    le_congr ((congrMul (.eqRefl _) (doubled_height S H j)).eqTrans (by ipra_ring)) (.eqRefl _) y
  have sum : Γ ⊢[PRAAx] le A S := by
    refine (le_total X Y).orE ?_ ?_
    · exact le_trans (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_right (D*Y) (mul_le_mul_left D Prf.hyp0))) y'.wk
    · exact le_trans (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_left (D*X) (mul_le_mul_left D Prf.hyp0))) x.wk
  have norm : Γ ⊢[PRAAx] normSq (axisDisplacement S H i j) ≐ X*X+Y*Y := by
    apply deriveNat
    dsimp only [axisDisplacement,X,Y,height]
    rw [normSq_code,Q.mk_add,map_add,zabs_sq,zabs_sq,pow_two,pow_two]
  have square : Γ ⊢[PRAAx] le ((D*D)*(X*X+Y*Y)) (A*A) :=
    le_of_eq_add (d := two*(D*D)*(X*Y)) (by dsimp only [A]; ipra_ring)
  exact le_congr (congrMul (.eqRefl _) norm.eqSymm) (.eqRefl _) (le_trans square (Common.mul_le_mul sum sum))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportCollarGeometry
