import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalArguments
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-! The real coordinate of a joint step controls its complex norm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDisplacementControl

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFieldTactics (normSq_code_ofNat)
open GaussianRationalHorner (ofGaussian_represents)
open GaussianRationalLowerBounds (lower lower_from_representation)
open TerminalVacuumJacobiCoefficient (root)
open TerminalVacuumJacobiVerticalArguments (displacement displacementNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- For nonnegative coordinate steps, the computed complex step is
bounded below by half their physical sum. -/
theorem displacement_lower (d h N u v : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lower (displacement d h N u v) (u+v) (two*N) := by
  let U := unit h
  let R := root d h
  let B := two*N
  let E := N*(two*U)
  let z := displacementNumerator d h u v
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ Common.one_le_two hN
  have hE : Γ ⊢[PRAAx] le one E :=
    Common.one_le_mul _ _ hN (Common.one_le_mul _ _ Common.one_le_two (unit_positive h))
  have image : Γ ⊢[PRAAx] normSq z ≐ (U*(two*u+v))*(U*(two*u+v))+(R*v)*(R*v) :=
    normSq_code_ofNat _ _
  apply lower_from_representation _ z E _ B hE hB (ofGaussian_represents _ _ hE)
  apply le_congr (.eqRefl _) (congrMul (.eqRefl _) image.eqSymm)
  unfold B E
  ipra_le 4*(𝔞 N)^2*((𝔞 U)^2*(3*(𝔞 u)^2+2*𝔞 u*𝔞 v)+(𝔞 R*𝔞 v)^2)

#print axioms displacement_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDisplacementControl
