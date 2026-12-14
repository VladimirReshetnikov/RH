import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSlopeTwo
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedQuadraticLeading

/-! # Recover the ramified quadratic row from the Gaussian coefficient

Writing h = X^(p−1) A solves the degree-two equation directly
at A. Thus the raw multiplier is the projection of 2A, and the
halved coefficient is the projection of A. No condition on the
higher coefficients of the logarithm is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_quadratic_equation (p k D R S d a h A : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d)
    (hh : let q := pw p k
      Γ ⊢[PRAAx] h ≐ monicMul q D R S (generatorPower q D R S (pred p)) A) :
    let q := pw p k
    let y := slopeData p k D R S d a h
    Γ ⊢[PRAAx] scalarVector q D (inst2 derivativeWeight two p)
      (monicMul q D R S (generatorPower q D R S (p+one)) A) ≐
      slopeTarget q p D R S (CurveBranch.ramified.period p) y two := by
  let q := pw p k
  have pos := le_trans Common.one_le_two hq
  have split : Γ ⊢[PRAAx] p + one ≐ two + pred p :=
    (congrAdd (Common.pos_of_one_le (le_trans Common.one_le_two hp)) (.eqRefl _)).eqTrans
      (by ipra_ring)
  have weight : Γ ⊢[PRAAx] inst2 derivativeWeight two p ≐ p * two := by
    refine (derivative_weight_at _ _).eqTrans ?_
    ipra_rw [monus_self,pw_zero,Common.mul_one_right] using [pw]
  refine Prf.eqTrans ?_ (ramified_slope_two _ _ _ _ _ _ _ _ hp pos hD hd).eqSymm
  ipra_rw [weight] using [subst_scalarVector]
  refine scalar_right_congr _ _ _ ?_
  have power : Γ ⊢[PRAAx] generatorPower q D R S (p+one) ≐
      monicMul q D R S (generatorPower q D R S two) (generatorPower q D R S (pred p)) :=
    (coeff_power_congr q D R S (.eqRefl _) split).eqTrans (coeff_power_add _ _ _ _ _ _ _ hq hD hR)
  refine (mul_pair_congr _ _ _ _ power (.eqRefl _)).eqTrans ?_
  exact (coeff_mul_assoc _ _ _ _ _ _ _ hq hD hR).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) hh.eqSymm)

theorem ramified_quadratic_remainder (p d D I R S U V a h A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hh : let q := pw p (d+d)
      Γ ⊢[PRAAx] h ≐ monicMul q D R S (generatorPower q D R S (pred p)) A)
    (hj : Γ ⊢[PRAAx] lt two (succ d)) :
    let q := pw p (d+d)
    let y := slopeData p (d+d) D R S d a h
    let C := scalarVector p I two A
    let X := unit (monicPacket p I zero zero)
    Γ ⊢[PRAAx] slopeRemainder .ramified q p D I R S V d y C X two := by
  have hq := packet.andE₂.andE₁
  have hI := packet.andE₂.andE₂.andE₂.andE₁
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hd := Common.le_of_lt_succ hj
  refine slope_result _ _ _ _ _ _ _ _ _ _ _ A hp wide packet (le_refl _) hd
    (slope_target_reduced _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)) ?_ ?_
  · exact ramified_quadratic_equation _ _ _ _ _ _ _ _ _ hp.andE₁ hq hD dim.andE₂.andE₁
      (le_trans Common.one_le_two hd) hh
  exact (ramified_reduced_two _ _ _ _ hp hI odd hj).eqSymm

#print axioms ramified_quadratic_equation
#print axioms ramified_quadratic_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
