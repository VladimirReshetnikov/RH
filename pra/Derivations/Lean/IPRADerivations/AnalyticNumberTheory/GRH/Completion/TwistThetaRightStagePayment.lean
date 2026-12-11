import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCutoffPayment

/-! Separate the spatial and clock errors of the native right-edge refinement. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightStagePayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianEulerCompactPowerMajorant (majorant)
open GaussianEulerCompactPowerVariation (lipschitz)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaRightCommonBudget (compactDen compactError)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightCompactVariation (cellError cellErrorDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cellSpace (C R E T z : PTm n) : PTm n :=
  lipschitz R E T*C+majorant R E T*(C+num 3*T*C*(two*T+one)*piBound z)

private def cellClock (R E T : PTm n) : PTm n := two+two*majorant R E T*T

def spatialCost (C R E T z : PTm n) : PTm n := num 15*T*cellSpace C R E T z

def roundingCost (C R E T V : PTm n) : PTm n :=
  T*(num 34+num 10*T+two*V+two*C*(two+num 11*T))+num 15*T*cellClock R E T

ipra_subst majorant [GaussianEulerCompactPowerMajorant.exponentRadius]
ipra_subst spatialCost [cellSpace, TwistThetaGaussianShiftIdentity.piBound]
ipra_subst roundingCost [cellClock]

private theorem common_cell_bound (C R E T V r z : PTm n)
    (hC : Γ ⊢[PRAAx] le C V) :
    let U := unit r
    let V₂ := V*V
    let U₃ := U*(U*U)
    Γ ⊢[PRAAx] le (cellError r r r r R E T (T*V) C V z)
      (cellSpace C R E T z*V₂*(U*U₃)+cellClock R E T*(V*V₂)*U₃) := by
  intro U V₂ U₃
  let M := majorant R E T
  let L := lipschitz R E T
  let pi := piBound z
  have width : Γ ⊢[PRAAx] le (two*(T*V)+C) ((two*T+one)*V) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (le_refl _) hC)
  let common := (L*C+M*C)*V₂*(U*U₃)+cellClock R E T*(V*V₂)*U₃
  let factor := M*num 3*T*C*pi*V*(U*U₃)
  have moved := add_le_add₂ (le_refl (Γ := Γ) common) (mul_le_mul_left factor width)
  exact le_congr
    (by
      dsimp only [common, factor, V₂, U₃, M, L, pi, U, cellClock, cellError,
        GaussianNamedInverseRate.rateNumerator, GaussianNamedInverseRate.rateDenominator,
        GaussianNamedSmallPerturbationTransport.budgetNumerator, GaussianNamedSmallPerturbationTransport.budgetDenominator,
        TwistThetaGaussianParityVariation.errorNumerator, TwistThetaGaussianShiftIdentity.squareIncrement]
      ipra_ring)
    (by dsimp only [common, factor, V₂, U₃, M, L, pi, cellSpace]; ipra_ring) moved

private theorem common_stage_bound (C R E T V r z : PTm n) (hC : Γ ⊢[PRAAx] le C V) :
    let U := unit r
    let V₄ := (V*V)*(V*V)
    let U₄ := (U*U)*(U*U)
    Γ ⊢[PRAAx] le (compactError C E T V R r r r r z)
      (spatialCost C R E T z*(V₄*(U*U₄))+roundingCost C R E T V*((V*V₄)*U₄)) := by
  intro U V₄ U₄
  let J := T*V
  let D := cellErrorDenominator r r r r V
  let base := J*(two*V+num 10*J+(two+two*V)*V+(C*(two*V+num 11*J))*two)*D+num 15*(J*two)*D*V
  let factor := num 15*T*V*V*U
  have h := add_le_add₂ (le_refl (Γ := Γ) base)
    (mul_le_mul_left factor (common_cell_bound C R E T V r z hC))
  exact le_congr
    (by dsimp only [compactError, base, J, factor, U, D]; ipra_ring)
    (by
      dsimp only [base, factor, J, D, V₄, U₄, U, spatialCost, roundingCost, cellErrorDenominator,
        GaussianNamedInverseRate.rateDenominator, GaussianNamedSmallPerturbationTransport.budgetDenominator]
      ipra_ring) h

/-- First pay the finite spatial mesh, then pay the clocks on that mesh.
All four observation clocks in this specialization are the same. -/
theorem native_stage_payment (C P R E T V r z : PTm n)
    (hC : Γ ⊢[PRAAx] le C V)
    (spatial : Γ ⊢[PRAAx] le (num 4*gridDemand C P*spatialCost C R E T z) V)
    (rounding : Γ ⊢[PRAAx] le (num 4*gridDemand C P*roundingCost C R E T V) (unit r)) :
    Γ ⊢[PRAAx] le (two*(gridDemand C P*compactError C E T V R r r r r z))
      (compactDen V r r r r) := by
  let U := unit r
  let V₄ := (V*V)*(V*V)
  let U₄ := (U*U)*(U*U)
  let a := V₄*(U*U₄)
  let b := (V*V₄)*U₄
  let S := gridDemand C P
  have upper := mul_le_mul_left (num 4*S) (common_stage_bound C R E T V r z hC)
  have pay : Γ ⊢[PRAAx] le
      (num 4*S*(spatialCost C R E T z*a+roundingCost C R E T V*b)) (two*compactDen V r r r r) :=
    le_congr (by ipra_ring)
      (by
        dsimp only [a, b, U, V₄, U₄, compactDen, cellErrorDenominator,
          GaussianNamedInverseRate.rateDenominator, GaussianNamedSmallPerturbationTransport.budgetDenominator]
        ipra_ring)
      (add_le_add₂ (mul_le_mul_right a spatial) (mul_le_mul_right b rounding))
  have twice : Γ ⊢[PRAAx] le (two*(two*(S*compactError C E T V R r r r r z)))
      (two*compactDen V r r r r) :=
    le_congr (by ipra_ring) (.eqRefl _) (le_trans upper pay)
  exact mul_le_cancel twice

#print axioms native_stage_payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightStagePayment
