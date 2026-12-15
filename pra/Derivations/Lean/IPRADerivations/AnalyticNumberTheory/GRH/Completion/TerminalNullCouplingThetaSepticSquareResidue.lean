import IPRADerivations.Algebra.DividedPowers.SepticThreeResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.DividedPowers.CurveNormalization
import IPRADerivations.Algebra.DividedPowers.SepticSquareResidue

/-! # The inert raw derivative criterion at 3

The packed unit acts by scaling by one. This fixes the computed
ordinate, so the constant-table identity returns an equality of codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_residue_three (k D R S a : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num 3) k) D))
    (ha : let c : TableContext Γ := ⟨pw (num 3) k, D, R, S, one,
      le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk), hD, hR⟩
      constantTable c a ^ 4 = 63) :
    Γ ⊢[PRAAx] primeSquareResidue (num 3) k D (inertDerivative (num 3) k D R S a)
      (actionScalar (pw (num 3) k) D R S two) :=
  TableRing.septic_square_residue_three k D R S a hk hD hR ha

#print axioms septic_square_residue_three

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
