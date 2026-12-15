import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearingResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRescaledCoefficient

/-! # From a cleared derivative to the normalized coefficient

At total degree d take the residue of a times the rational coefficient,
for any positive a of valuation at most d. Multiply the recovered
residue of p^d times the coefficient by X^d directly. This avoids
dividing by a factorial in the finite algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def derivativeVector (p D d R S a r : PTm n) :=
  let q := pw p (d+d)
  let X := MonicBasis.basis q D one
  scalarVector q D (clearingResidue p (d+d) d a r) (monicPower q D R S X d)

theorem derivative_target (p D I d R S U V a y r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (ha : Γ ⊢[PRAAx] le one a) (cost : Γ ⊢[PRAAx] le (Valuation.val p a) d)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode a) y))
    (hr : Γ ⊢[PRAAx] agreesAt p (d+d) (multiply (natCode a) y) (natCode r)) :
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    Γ ⊢[PRAAx] monicMul q D R S (degreeFactor q D R S X V D d)
        (derivativeVector p D d R S a r) ≐ target p d D R S y := by
  intro q X
  have hq := packet.andE₂.andE₁
  have pos := le_trans Common.one_le_two hq
  have params := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two params.andE₁
  have hR := params.andE₂.andE₁
  have eqs := params.andE₂.andE₂.andE₂
  have part : Γ ⊢[PRAAx] monicPower q D R S X d ≐ parameterPart q D R S X U zero d := by
    refine (monic_power_unit q D R S X d hq hD hR).eqSymm.eqTrans ?_
    refine (monic_raw_product_vector_comm q D R S _ _ pos hD).eqTrans ?_
    exact product_congr _ _ _ (.eqRefl _) (monic_power_zero _ _ _ _ _).eqSymm
  have split := degree_factor_split q D R S p D d X U V zero d
    hq hD hR hD (by ipra_ring) eqs.andE₁ eqs.andE₂
  have c := scalar_clearing p (d+d) d a y r hp (le_trans hd (le_add_right d d)) ha cost hi hr
  have drop := (scalar_drop p d zero y hp (zero_le _)
    (change_factor p a _ y hp ha (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)
      (le_congr (.eqRefl _) (RationalPrimeValuation.val_prime_power p (d+zero) hp).eqSymm
        (le_trans cost (le_add_right d zero))) hi)).andE₂
  ipra_rw [add_zero,c] at drop using [subst_scalarResidue,RationalArithmetic.subst_multiply,
    GaussianRationalSyntheticBounds.subst_natCode,pw,rem]
  refine (monic_scalar_right _ _ _ _ _ _ _ pos hD).eqTrans ?_
  refine (scalar_right_congr _ _ _ ((product_congr _ _ _ (.eqRefl _) part).eqTrans split)).eqTrans ?_
  exact (scalar_vector_multiply _ _ _ _ _ pos).eqTrans (scalar_residue_congr _ _ _ _ _ pos drop)

#print axioms derivative_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
