import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalMultiplier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar

/-! # The local ratio after clearing its denominator

Multiplication by the prime norm gives the j-th power of the local
parameter. The identifications use P² = −p in the ramified case.
In degree two the ratios are 1 and −1 respectively, so the ramified
equation doubles its unknown even at finite precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (coeff_power_scaled_unit coeff_power_congr
  coeff_unit_one coeff_add_of_sub coeff_sub_of_add)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueAdd (sumVector sum_congr)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_ratio (q p D R S P j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hj : Γ ⊢[PRAAx] le two j) :
    Γ ⊢[PRAAx] scalarVector q D (p*p) (CurveBranch.inert.localRatio q p D R S P j) ≐
      monicPower q D R S (scalarVector q D p (unit (monicPacket q D R S))) j := by
  have split := (congrAp2 powF (eq_add_of_le hj) (.eqRefl p)).eqTrans
    ((pw_add _ _ _).eqTrans (congrMul (Common.pw_two _) (.eqRefl _)))
  refine (scalar_vector_multiply _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  refine Prf.eqTrans ?_ (coeff_power_scaled_unit q D R S p j hq hD hR).eqSymm
  ipra_rw [split] using [subst_scalarVector]

theorem ramified_ratio (q p D R S P j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (root : Γ ⊢[PRAAx] monicPower q D R S P two ≐
      scalarVector q D (pred q) (scalarVector q D p (unit (monicPacket q D R S))))
    (hj : Γ ⊢[PRAAx] le two j) :
    Γ ⊢[PRAAx] scalarVector q D p (CurveBranch.ramified.localRatio q p D R S P j) ≐
      monicPower q D R S P j := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqSymm ?_
  refine (coeff_power_congr q D R S (.eqRefl P) (eq_add_of_le hj)).eqTrans ?_
  refine (monic_power_add _ _ _ _ _ _ _ hq hD hR).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ root (.eqRefl _)).eqTrans ?_
  refine (monic_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_
  have act := (monic_scalar_left q D R S p (unit (monicPacket q D R S))
    (monicPower q D R S P (monus j two)) pos).eqTrans
    (scalar_right_congr _ _ _ (monic_power_unit _ _ _ _ _ _ hq hD hR))
  refine (scalar_right_congr _ _ _ act).eqTrans ((scalar_vector_multiply _ _ _ _ _ pos).eqTrans ?_)
  refine Prf.eqTrans ?_ (scalar_vector_multiply _ _ _ _ _ pos).eqSymm
  ipra_rw [mul_comm (pred q) p] using [subst_scalarVector]

theorem inert_ratio_two (q p D R S P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] CurveBranch.inert.localRatio q p D R S P two ≐ unit (monicPacket q D R S) := by
  simp only [CurveBranch.localRatio]
  ipra_rw [monus_self,pw_zero] using [subst_scalarVector,pw]
  exact coeff_unit_one q D R S hq hD hR

theorem ramified_ratio_two (q p D R S P : PTm n) :
    Γ ⊢[PRAAx] CurveBranch.ramified.localRatio q p D R S P two ≐
      scalarVector q D (pred q) (unit (monicPacket q D R S)) := by
  simp only [CurveBranch.localRatio]
  ipra_rw [monus_self,monic_power_zero] using [subst_scalarVector,subst_monicPower]

theorem ramified_ratio_double (q p D R S P B Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hB : Γ ⊢[PRAAx] scalarVector q D one B ≐ B)
    (hZ : Γ ⊢[PRAAx] scalarVector q D one Z ≐ Z) :
    (Γ ⊢[PRAAx] B ≐ sumVector q D Z (monicMul q D R S
      (CurveBranch.ramified.localRatio q p D R S P two) B)) ↔
    (Γ ⊢[PRAAx] sumVector q D B B ≐ Z) := by
  have pos := le_trans Common.one_le_two hq
  have neg := (mul_pair_congr q D R S (ramified_ratio_two (Γ := Γ) q p D R S P) (.eqRefl B)).eqTrans
    ((monic_scalar_left _ _ _ _ _ _ _ pos).eqTrans
      (scalar_right_congr _ _ _ ((monic_unit_action q D R S B hq hD hR).eqTrans hB)))
  have change := sum_congr q D (.eqRefl Z) neg
  exact ⟨fun eq => coeff_add_of_sub _ _ _ _ _ pos hB hZ (eq.eqTrans change),
    fun eq => (coeff_sub_of_add _ _ _ _ _ pos hB hB eq).eqTrans change.eqSymm⟩

#print axioms inert_ratio
#print axioms ramified_ratio
#print axioms inert_ratio_two
#print axioms ramified_ratio_two
#print axioms ramified_ratio_double

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
