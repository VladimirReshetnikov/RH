import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentNode

/-! Interpolate a monomial at one site. Its contribution is exactly
the integer indicator for the selected exponent after spacing. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianLagrangeInterpolation (cellBody cell_body_at original_coefficient)
open MinorSubst (linearMonomial subst_linearMonomial linear_monomial_value linear_monomial_length)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open MinorLift (gate subst_gate kernel subst_kernel left subst_left scalarBody scalar_at)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalReciprocal (power subst_power power_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def indicator (W l j : PTm n) := eqb (rem l W) zero * eqb (quo l W) j
ipra_subst indicator

def observation (j U k : PTm n) :=
  GaussianLagrangeInterpolation.data (linearMonomial qone j U) U k
ipra_subst observation [GaussianLagrangeInterpolation.subst_data]

theorem observation_at (W l j U u : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody cellBody) u (pairT (gate W l) (observation j U (quo l W))) ≐
      qmul (kernel W l U u) (power (gridPoint u) j) := by
  refine (multiply_body_at _ _ _ _).eqTrans ?_
  have read : Γ ⊢[PRAAx] GaussianLagrangeInterpolation.observation (linearMonomial qone j U) u ≐
      power (gridPoint u) j :=
    (linear_monomial_value _ _ _ _).eqTrans ((qmul_commutative _ _).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ (power_canonical _ _)))
  refine (qmul_congr (.eqRefl _) ((cell_body_at _ _ _ _).eqTrans
    ((qmul_congr read (.eqRefl _)).eqTrans (qmul_commutative _ _)))).eqTrans ?_
  exact (qmul_associative _ _ _).eqSymm

theorem read_indicator (W l j U : PTm n) (hj : Γ ⊢[PRAAx] le j U)
    (hl : Γ ⊢[PRAAx] le (quo l W) U) :
    Γ ⊢[PRAAx] visibleNat (indicator W l j) ≐
      GaussianRationalFiniteSum.sum (multiplyBody cellBody) (succ U)
        (pairT (gate W l) (observation j U (quo l W))) := by
  refine (visible_mul _ _).eqTrans (Prf.eqTrans ?_ (sum_multiply _ _ _ _).eqSymm)
  exact qmul_congr (.eqRefl _) ((coefficient U j _ hj hl).eqSymm.eqTrans
    (original_coefficient _ U _ (linear_monomial_length _ _ _ hj) hl))

#print axioms observation_at
#print axioms read_indicator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
