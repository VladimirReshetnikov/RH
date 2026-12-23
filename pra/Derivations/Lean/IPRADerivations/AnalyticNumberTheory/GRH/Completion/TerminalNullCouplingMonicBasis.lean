import IPRADerivations.Algebra.FiniteAlgebra.Monic.PowerBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitDigits
import IPRADerivations.Algebra.PolynomialWords.BinomialReduction

/-! The searched unit and the action of the generator in a monic packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis

open_ipra
open HeckeColengthMonicTensor (monicPowerWord)
open HeckeColengthSelectedDeterminant (residueWordVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_basis (q D R S : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] unit (monicPacket q D R S) ≐ basis q D zero :=
  rawPresentation.unit_basis q D R S hq hD hR

theorem basis_product (q D R S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] monicMul q D R S (basis q D i) (basis q D j) ≐
      residueWordVector q D (monicPowerWord q D R i j) := by
  have e := rawPresentation.dimensions (Γ := Γ) q D R S
  exact basis_product_of_dimensions q D R _ i j e.andE₁ e.andE₂ hq hD hR hi hj

#print axioms unit_basis
#print axioms basis_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis
