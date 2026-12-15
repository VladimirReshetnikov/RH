import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeTarget

/-! # Normalize the weighted Taylor sum on the local parameter

The vector only uses the two factorial weights and X^d. The rational
input can be any code identified with the original coefficient.
The integrality test follows from the computed agreement. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalFactorialIntegral (change_factor)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode)
open ModularArithmetic (clearingResidue)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open RationalArithmetic (multiply_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def taylorVector (p D d R S A h : PTm n) :=
  let q := pw p (d+d)
  let X := MonicBasis.basis q D one
  scalarVector q D (taylorSum p (d+d) d A h) (monicPower q D R S X d)

theorem taylor_agreement (p d A h y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] y ≐ RationalQuadraticExponential.coefficient p d A h) :
    let v := multiply (natCode (pw p d)) y
    Γ ⊢[PRAAx] integral p v ⋏ agreesAt p (d+d) v (natCode (taylorSum p (d+d) d A h)) := by
  have u := agree_congr (RationalAlgebra.multiply_congr (.eqRefl _) e.eqSymm) (.eqRefl _)
    (taylor_sum p (d+d) d A h hp)
  exact .andI (integral_of_scalar_agreement hp (multiply_guard _ _) (VectorJet.nat_integral _ _ hp) u) u

theorem taylor_target (p D I d R S U V A h y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (e : Γ ⊢[PRAAx] y ≐ RationalQuadraticExponential.coefficient p d A h) :
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    Γ ⊢[PRAAx] monicMul q D R S (degreeFactor q D R S X V D d)
        (taylorVector p D d R S A h) ≐ target p d D R S y := by
  intro q X
  let a := pw p d
  let r := taylorSum p (d+d) d A h
  have hq := le_trans Common.one_le_two packet.andE₂.andE₁
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) d
  have cost := le_congr (RationalPrimeValuation.val_prime_power p d hp).eqSymm (.eqRefl _) (le_refl d)
  have t := taylor_agreement p d A h y hp e
  have c := scalar_clearing p (d+d) d a y r hp (le_trans hd (le_add_right d d)) pos cost t.andE₁ t.andE₂
  have u := agree_congr (.eqRefl _) (GaussianRationalSyntheticBounds.natCode_congr c)
    (scalar_residue p (d+d) (multiply (natCode a) y) hp t.andE₁)
  have eq := SourceEvaluation.residues hp (q_agree_embed hp
    (agree_chain hp (VectorJet.reverse_agreement hp t.andE₂) u))
  refine Prf.eqTrans ?_ (derivative_target p D I d R S U V a y r hp hd packet pos cost t.andE₁ t.andE₂)
  exact mul_pair_congr q D R S (.eqRefl _) (scalar_residue_congr q D r _ _ hq eq)

#print axioms taylor_agreement
#print axioms taylor_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
