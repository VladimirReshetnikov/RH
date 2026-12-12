import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDisplacementControl
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHolomorphicIncrement

/-! Use the signed doubled real coordinate and signed vertical
coordinate directly. Their products with the mode index determine the
phase and radial orientations independently. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq zabs_scale)
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (ofGaussian ofGaussian_represents)
open GaussianRationalLowerBounds (lower lower_from_representation)
open TerminalVacuumJacobiCoefficient (root root_range)
open TerminalVacuumJacobiGaugeCoordinates (base holomorphicIndex radialSquare)
open TerminalVacuumJacobiHolomorphicIncrement (phase_increment radial_increment)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (halfIndex phaseOrder)
open TerminalVacuumJacobiVerticalPhase
open TerminalVacuumJacobiVerticalRadial

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def realCoordinate (u v : ZT n) := ZT.ofNat two*u+v
def size (u v : ZT n) := zabs (realCoordinate u v)+zabs v

def displacementNumerator (d h : PTm n) (u v : ZT n) :=
  code (ZT.ofNat (unit h)*realCoordinate u v) (ZT.ofNat (root d h)*v)

def displacement (d h N : PTm n) (u v : ZT n) :=
  ofGaussian (displacementNumerator d h u v) (N*(two*unit h))

/-- Independently read the signed phase increment of a signed step. -/
theorem phase_change (negative : Bool) (N g : PTm n) (a b u v i : ZT n)
    (sign : Γ ⊢[PRAAx] ZT.eq (halfIndex i*realCoordinate u v) (signed negative g)) :
    Γ ⊢[PRAAx] ZT.eq
      (signed negative (TerminalVacuumJacobiVerticalPhase.step N one g)+
        holomorphicIndex N a b i-holomorphicIndex N (a+u) (b+v) i)
      (ZT.ofNat (phaseOrder N)*ZT.ofNat zero) := by
  have changePhase := ZT.toZ_eq (phase_increment (Γ := Γ) N a b u v i)
  have read := ZT.toZ_eq sign
  apply ZT.derive
  cases negative <;>
    simp only [realCoordinate,base,TerminalVacuumJacobiVerticalPhase.step,signed,Bool.false_eq_true,
      if_false,if_true,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat] at changePhase read ⊢ <;>
    ipra_simps <;> linear_combination -changePhase-4*𝔞 N*read

/-- The radial change uses the product of the signed vertical
displacement and the signed Fourier mode. -/
theorem radial_change (negative : Bool) (N c H g : PTm n) (b v i : ZT n)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (sign : Γ ⊢[PRAAx] ZT.eq (halfIndex i*v) (signed negative g)) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (c*radialSquare N H (b+v) i)-ZT.ofNat (c*radialSquare N H b i))
      (signed negative (TerminalVacuumJacobiVerticalRadial.step N c one g)) := by
  have changeRadial := ZT.toZ_eq (radial_increment N H b v i early late)
  have read := ZT.toZ_eq sign
  apply ZT.derive
  cases negative <;>
    simp only [base,TerminalVacuumJacobiVerticalRadial.step,signed,Bool.false_eq_true,if_false,if_true,
      ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat] at changeRadial read ⊢ <;>
    ipra_simps <;> linear_combination 𝔞 c*changeRadial+4*𝔞 c*𝔞 N*read

private theorem axis_norm (x y : ZT n) :
    Γ ⊢[PRAAx] normSq (code x y) ≐ zabs x*zabs x+zabs y*zabs y := by
  apply deriveNat
  rw [normSq_code, Q.mk_add, map_add, zabs_sq,zabs_sq]
  ring

private theorem numerator_norm (d h : PTm n) (u v : ZT n) :
    Γ ⊢[PRAAx] normSq (displacementNumerator d h u v) ≐
      (unit h*zabs (realCoordinate u v))*(unit h*zabs (realCoordinate u v))+
        (root d h*zabs v)*(root d h*zabs v) := by
  unfold displacementNumerator
  exact (axis_norm _ _).eqTrans
    (congrAdd (congrMul (zabs_scale _ _) (zabs_scale _ _))
      (congrMul (zabs_scale _ _) (zabs_scale _ _)))

/-- Both mixed-sign and same-sign displacements have norm at least
one quarter of the summed absolute coordinates at scale N. -/
theorem displacement_lower (d h N : PTm n) (u v : ZT n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lower (displacement d h N u v) (size u v) (num 4*N) := by
  let R := root d h
  let U := unit h
  let E := N*(two*U)
  let D := num 4*N
  let A := zabs (realCoordinate u v)
  let B := zabs v
  let Z := displacementNumerator d h u v
  have hU : Γ ⊢[PRAAx] le one U := unit_positive h
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ hN (Common.one_le_mul _ _ Common.one_le_two hU)
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ (by ipra_le!) hN
  have leRoot : Γ ⊢[PRAAx] le U R :=
    le_trans (by ipra_le!) (root_range d h hd).andE₁
  have norm := numerator_norm (Γ := Γ) d h u v
  have r := mul_le_mul_right B leRoot
  have boundedNorm : Γ ⊢[PRAAx] le ((U*A)*(U*A)+(U*B)*(U*B)) (normSq Z) :=
    le_congr (.eqRefl _) norm.eqSymm (add_le_add_left _ (Common.mul_le_mul r r))
  apply lower_from_representation _ Z E _ D hE hD (ofGaussian_represents _ _ hE)
  have axis {Δ : List (Fm PTm n)} (x : PTm n) (b : Δ ⊢[PRAAx] le (size u v) (two*x))
      (bound : Δ ⊢[PRAAx] le ((U*x)*(U*x)) (normSq Z)) :
      Δ ⊢[PRAAx] le (size u v*size u v*(E*E)) (D*D*normSq Z) := by
    have square := Common.mul_le_mul b b
    exact le_trans (mul_le_mul_right (E*E) square)
      (le_congr (by unfold E D; ipra_ring) (.eqRefl _) (mul_le_mul_left (D*D) bound))
  refine .orE (le_total A B) ?_ ?_
  · apply axis B
    · change _ ⊢[PRAAx] le (A+B) (two*B)
      ipra_le sl Prf.hyp0
    · exact le_trans (le_add_left _ _) boundedNorm.wk
  · apply axis A
    · change _ ⊢[PRAAx] le (A+B) (two*A)
      ipra_le sl Prf.hyp0
    · exact le_trans (le_add_right _ _) boundedNorm.wk

#print axioms phase_change
#print axioms radial_change
#print axioms displacement_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedGeometry
