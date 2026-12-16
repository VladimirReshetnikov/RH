import IPRADerivations.Algebra.DividedPowers.ScalarActionLeading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction

/-! # Recover the full action from one leading-row calculation

For a parameter with a scalar power, compute the multiplication
polynomial in the small binomial algebra modulo p. Evaluation at
the projected parameter transfers the leading term to the target. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared
open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients CoordinateCoefficients MonicCoefficients PackedMonicCoefficients OrdinaryRing
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_action_of_leading (p k F R S d a i b e C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] le two e)
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S a e ≐ coeffScalar (pw p k) F R S C)
    (lead : Γ ⊢[PRAAx] scalarLeading p e (weightedRoot p C one) zero d (basis p e one) p (succ i) b) :
    let q := pw p k
    let U := residueRelation q p F R
    Γ ⊢[PRAAx] projectedCurveAction p k F i F R S U zero d a (coeffScalar q F R S p) b
      (scalarAction q F R S d a p) := by
  intro q U
  have pos := le_trans Common.one_le_two hp.andE₁
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hu := residue_relation_lt q p F R pos
  let c : TableContext Γ := ⟨q,F,R,S,d,hq,hF,hR⟩
  let t : TableContext Γ := ⟨p,F,U,zero,d,hp.andE₁,hF,hu⟩
  let A := inst2 projectBody a (pairT p F)
  have hom := full_hom q p F R S zero hq hp.andE₁ (base_divides_power p k hp.andE₁ hk) hF hR
  have pow : Γ ⊢[PRAAx] coeffPower p F U zero A e ≐ coeffScalar p F U zero C :=
    (coeff_map_power _ _ _ _ _ _ _ _ _ _ a e hom).eqSymm.eqTrans
      ((congrInst2 projectBody root (.eqRefl _)).eqTrans
        (map_scalar_value _ _ _ _ _ _ _ _ _ _ _ (table_modulus_pos c) pos hom))
  have fixed : Γ ⊢[PRAAx] coeffMul p F U zero (coeffUnit p F U zero) A ≐ A := by
    refine (monic_unit_action _ _ _ _ _ hp.andE₁ hF hu).eqTrans ?_
    refine (scalar_right_congr _ _ _ (project_body p F a)).eqTrans ?_
    rw [coordinate_scale]
    exact (shrink_scalar _ _ _ _ pos (le_refl _)).eqTrans (project_body _ _ _).eqSymm
  have rows := scalar_leading_root _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hu he fixed pow lead
  have eq := scalar_action_map c t _ _ a p hom
  dsimp only [scalarLeading, A] at rows
  dsimp only [c,t,U] at eq
  ipra_rw [← eq] at rows using [subst_jetVanish,subst_entry]
  exact .andI (translated_scalar_action p k F R S d a p hp hq hF hR hd pos) rows

#print axioms projected_action_of_leading

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
