import IPRADerivations.Algebra.FiniteSeries.MonicCoefficients
import IPRADerivations.Algebra.FiniteAlgebra.ResidueBasis

/-! # The unit of a monic quotient acts by reducing coordinates

First multiply the individual basis vectors. Extend this identity
to a packed vector by summing its scaled coordinate vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basisSumBody)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthMonicTensor (monicPowerWord)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate_basis_sum [CoordinateCoefficients] (q F A : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] coeffSum basisSumBody q F F (pairT q (pairT F A)) ≐ coeffScale q F one A := by
  rw [coordinate_sum, coordinate_scale]
  exact FiniteAlgebra.basis_sum q F A hq

theorem coordinate_basis_at [CoordinateCoefficients] (q F A i : PTm n) :
    Γ ⊢[PRAAx] inst2 basisSumBody i (pairT q (pairT F A)) ≐
      coeffScale q F (entry A i) (basis q F i) := by
  rw [coordinate_scale]
  exact FiniteAlgebra.basis_sum_at q F A i

variable [MonicCoefficients]

theorem unit_on_basis (q F R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (basis q F i) ≐ basis q F i := by
  refine (mul_pair_congr _ _ _ _ (unit_basis q F R S hq hF hR) (.eqRefl _)).eqTrans ?_
  refine (basis_product q F R S zero i hq hF hR hF hi).eqTrans ?_
  unfold monicPowerWord
  have e := (remAt_congr (.eqRefl q) (.eqRefl F) (.eqRefl F) (.eqRefl R)
    (congrAp2 powF (zero_add i) (.eqRefl q)) (.eqRefl F)).eqTrans
    (rem_of_low q F F R _ hq hR (pw_lt_exp hq hi))
  ipra_rw [e] using [residueWordVector,subst_digitRows]

variable [CoordinateCoefficients]

private theorem unit_on_sum (q F R S A N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hN : Γ ⊢[PRAAx] le N F) :
    let V := coeffSum basisSumBody q F N (pairT q (pairT F A))
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) V ≐ V := by
  dsimp only
  ipra_induct_upto N using [subst_coeffSum,subst_coeffMul,subst_coeffUnit]
  · ipra_rw [coeff_sum_zero] using [subst_coeffMul]
    exact empty_product _ _ _ _ _
  · ipra_step [ih,hi] with [hq,hF,hR,hN] using [subst_coeffSum,subst_coeffMul,subst_coeffUnit,pw]
    have pos := le_trans Common.one_le_two hq
    ipra_rw [coeff_sum_succ,mul_add_vec _ _ _ _ _ _ _ pos,ih] using [subst_coeffMul,subst_coeffAdd]
    refine sum_congr _ _ (.eqRefl _) ?_
    ipra_rw [coordinate_basis_at] using [subst_coeffMul]
    exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans
      (scalar_right_congr _ _ _ (unit_on_basis _ _ _ _ _ hq hF hR (lt_of_lt_of_le hi hN)))

theorem monic_unit_action (q F R S A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A := by
  have pos := le_trans Common.one_le_two hq
  have eq := coordinate_basis_sum q F A hq
  refine (one_product _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) eq.eqSymm).eqTrans
    ((unit_on_sum q F R S A F hq hF hR (le_refl _)).eqTrans eq)

#print axioms coordinate_basis_sum
#print axioms coordinate_basis_at
#print axioms unit_on_basis
#print axioms monic_unit_action

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
