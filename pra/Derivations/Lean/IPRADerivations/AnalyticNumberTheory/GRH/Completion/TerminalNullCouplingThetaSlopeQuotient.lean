import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelForward
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketWidth
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorEquation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs

/-! # Computing one coefficient of the correction

Solve c W = B at the original precision before dividing W by X^b.
If the first b coordinates of W vanish modulo p the second step
is exact. All solutions agree modulo p for the derivative weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slopeQuotient (q p D b R S V c B : PTm n) :=
  parameterQuotient q p D b R S V (solveVector q D c B) (digitRows q D zero)
ipra_subst slopeQuotient [subst_parameterQuotient,subst_solveVector,subst_digitRows]

theorem slope_quotient (q p D b R S U V c B : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D b R S U V)
    (eq : Γ ⊢[PRAAx] scalarVector q D c (solveVector q D c B) ≐ B)
    (z : Γ ⊢[PRAAx] scalarVector p b one (solveVector q D c B) ≐ digitRows p b zero) :
    Γ ⊢[PRAAx] scalarVector q D c (monicMul q D R S (generatorPower q D R S b)
      (slopeQuotient q p D b R S V c B)) ≐ B := by
  have hq := packet.andE₂.andE₁
  have pos := le_trans Common.one_le_two hq
  have hd := packet.andE₂.andE₂.andE₁
  have dim := packet.andE₂.andE₂.andE₂.andE₂
  have tail := dim.andE₂.andE₂
  have root := tail.andE₂.andE₂
  have lift := kernel_lift q p D b R S U V (solveVector q D c B) (digitRows q D zero)
    hq (le_trans Common.one_le_two packet.andE₁) hd dim.andE₂.andE₁ dim.andE₁ tail.andE₁
    root.andE₁ root.andE₂ (z.eqTrans (project_zero p q D b dim.andE₁).eqSymm)
  have act := lift.eqTrans (zero_add_product _ _ _ _ _ _ pos)
  refine (scalar_right_congr _ _ _ act.eqSymm).eqTrans ?_
  refine (scalar_vector_multiply _ _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ eq)
  ipra_rw [Common.mul_one_right] using [subst_scalarVector]

theorem slope_unique (p d j D b I R S U V A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le two j) (hd : Γ ⊢[PRAAx] le j d)
    (hi : Γ ⊢[PRAAx] le I D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D b R S U V)
    (eq : let q := pw p (d+d)
      let c := inst2 derivativeWeight j p
      let C := generatorPower q D R S b
      Γ ⊢[PRAAx] scalarVector q D c (monicMul q D R S C A) ≐
        scalarVector q D c (monicMul q D R S C B)) :
    Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B :=
  slope_cancel _ _ _ _ _ _ _ hp hj hd hi
    (replace_generator_factor _ _ _ _ _ _ _ _ _ _ _ packet eq)

#print axioms slope_quotient
#print axioms slope_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
