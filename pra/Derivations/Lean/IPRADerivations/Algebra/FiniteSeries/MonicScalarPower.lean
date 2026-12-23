import IPRADerivations.Algebra.FiniteSeries.PackedScalarPower
import IPRADerivations.Algebra.FiniteSeries.EvaluationHom

/-! # Evaluating a monic packet from the relation for its highest power

Suppose that W^k is the sum of the lower powers of W with coefficients
given by a program r. Storing those k coefficients in increasing order
gives the vector for the generator relation. Evaluation then preserves
multiplication, including when the two packets have different widths. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- Reduction of the stored vector modulo q leaves its evaluation unchanged. -/
theorem monic_eval_generator_vector (q k B S0 F R S W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le two k) :
    Γ ⊢[PRAAx] packedEval q F R S W k
      (coeffPower q k (generatorRelation q k B) S0 (basis q k one) k) ≐
      packedEval q F R S W k B := by
  have pos := le_trans Common.one_le_two hq
  refine (monic_eval_congr _ _ _ _ _ _ (generator_vector q k S0 B hq hk)).eqTrans ?_
  exact (monic_eval_scale _ _ _ _ _ _ _ _ pos).eqTrans (monic_eval_reduced _ _ _ _ _ _ _ pos)

private theorem scalar_power_root (r : PTm 2) (q k x S0 F R S W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le two k)
    (rel : Γ ⊢[PRAAx] scalarPowerSum r q F R S W k x ≐ coeffPower q F R S W k) :
    Γ ⊢[PRAAx] packedEval q F R S W k
      (coeffPower q k (generatorRelation q k (sequence r k x)) S0 (basis q k one) k) ≐
      coeffPower q F R S W k :=
  (monic_eval_generator_vector _ _ _ _ _ _ _ _ hq hk).eqTrans
    ((scalar_power_sum_eq_packed_eval r q F R S W k x).eqSymm.eqTrans rel)

theorem monic_eval_hom_of_scalar_power (r : PTm 2) (q k x S0 F R S W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le two k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rel : Γ ⊢[PRAAx] scalarPowerSum r q F R S W k x ≐ coeffPower q F R S W k) :
    Γ ⊢[PRAAx] coeffHom packedEvalBody q k (generatorRelation q k (sequence r k x)) S0
      q F R S (packedEvalData q F R S W k) :=
  monic_eval_hom _ _ _ _ _ _ _ _ hq hk (generator_relation_lt _ _ _ (le_trans Common.one_le_two hq))
    hF hR (scalar_power_root r q k x S0 F R S W hq hk rel)

theorem monic_eval_mul_of_scalar_power (r : PTm 2) (q k x S0 F R S W A C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le two k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rel : Γ ⊢[PRAAx] scalarPowerSum r q F R S W k x ≐ coeffPower q F R S W k) :
    Γ ⊢[PRAAx] packedEval q F R S W k
      (coeffMul q k (generatorRelation q k (sequence r k x)) S0 A C) ≐
      coeffMul q F R S (packedEval q F R S W k A) (packedEval q F R S W k C) :=
  monic_eval_mul _ _ _ _ _ _ _ _ _ _ hq hk (generator_relation_lt _ _ _ (le_trans Common.one_le_two hq))
    hF hR (scalar_power_root r q k x S0 F R S W hq hk rel)

#print axioms monic_eval_generator_vector
#print axioms monic_eval_hom_of_scalar_power
#print axioms monic_eval_mul_of_scalar_power

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
