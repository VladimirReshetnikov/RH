import IPRADerivations.Algebra.FiniteSeries.FrobeniusRoot
import IPRADerivations.Algebra.FiniteSeries.ScalarPackedEval
import IPRADerivations.Algebra.FiniteSeries.EvaluationHom
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling

/-! # The residue field inside the tower packet of prime modulus

Let `f₀ = T^a + Σ_{i<a} A_i T^i` with coded coefficients `A` (`A_a = 1`). The
field packet of `k = 𝔽_p[w]/(f₀)` has the relation `w^a = v₀(w)` with
`v₀ = (p − 1)·A` on the first `a` coordinates (`residueVector`). In the tower
packet `𝔽_p[Y]/(f₀(Y)^D)` of `monic_substitution`, the element
`w = Y^(p^m)` (`p^m ≥ D`) satisfies that relation (`residue_root`), so
evaluation at `w` is a coefficient homomorphism from the field packet into the
tower packet (`residue_inclusion`, by `EvaluationHom.monic_eval_hom`). This is
the inclusion of constants `k → k[X]/(X^D)` of the repair by the residue field. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation generator_relation_lt)
open MonicCoefficients (generator_vector monic_eval_hom)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- The lower coefficients of the relation `w^a = v₀(w)` of the residue field. -/
def residueVector (p a A : PTm n) := scalarVector p a (pred p) A

theorem one_scaled_power (q F R S Z k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffPower q F R S Z k) ≐ coeffPower q F R S Z k := by
  have e := (power_exponent_congr q F R S Z (Common.pos_of_one_le hk)).eqTrans (coeff_power_succ q F R S Z (pred k))
  exact (scalar_right_congr q F one e).eqTrans ((one_product q F R S _ _ hq).eqTrans e.eqSymm)

/-- Packed evaluation of a scalar vector over its own length. -/
theorem packed_eval_scalar_vector (q J r s X F c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q J r s X F (scalarVector q F c A) ≐ coeffScale q J c (packedEval q J r s X F A) := by
  refine packed_eval_scale q J r s X F c A _ hq ?_
  ipra_enter [hi] with [hq] using [subst_scalarVector]
  exact scalar_vector_at _ _ _ _ _ hi

/-- In the tower packet of prime modulus, `w = Y^(p^m)` satisfies `w^a = v₀(w)`. -/
theorem residue_root (p F N A D a S m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (ha : Γ ⊢[PRAAx] le one a) (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove p F N (scalarImage p F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage p F N A) a ≐ basis p F zero)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one) (hm : Γ ⊢[PRAAx] le D (pw p m)) :
    let R := generatorRelation p F (substitutionVector p F N A D (coeffZero p F))
    let w := coeffPower p F R S (basis p F one) (pw p m)
    Γ ⊢[PRAAx] coeffPower p F R S w a ≐ packedEval p F R S w a (residueVector p a A) := by
  intro R w
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw p F) := generator_relation_lt p F _ pos
  have root := frobenius_root p F N A D a S m hp hF hFD size hA top hm
  -- cut to the support and pass to packed evaluation
  have cut := tower_eval_bound p F R S w N (scalarImage p F N A) (succ a) h2 hF1 hR
    (bound_of_vanish_above _ _ _ _ _ hA) haN
  have packed := (cut.eqSymm.eqTrans root)
  have pk : Γ ⊢[PRAAx] packedEval p F R S w (succ a) A ≐ coeffZero p F :=
    (tower_eval_packed p F R S w (succ a) N A h2 hF1 hR haN).eqSymm.eqTrans packed
  -- split off the top term
  have topTerm : Γ ⊢[PRAAx] inst2 packedEvalTerm a (crossData p F R S w A zero) ≐ coeffPower p F R S w a :=
    (monic_eval_term _ _ _ _ _ _ _).eqTrans ((scale_scalar_congr p F _ hA1).eqTrans (one_scaled_power p F R S w a pos ha))
  have sum0 : Γ ⊢[PRAAx] coeffAdd p F (coeffPower p F R S w a) (packedEval p F R S w a A) ≐ coeffZero p F := by
    refine (add_comm_vec _ _ _ _).eqTrans ((sum_congr _ _ (.eqRefl _) topTerm.eqSymm).eqTrans ?_)
    unfold packedEval at pk ⊢
    exact (coeff_sum_succ _ _ _ _ _).eqSymm.eqTrans pk
  have wa := coeff_sub_of_add p F _ _ _ pos (one_scaled_power p F R S w a pos ha)
    (monic_eval_reduced _ _ _ _ _ _ _ pos) sum0
  refine wa.eqTrans ((zero_scalar p F _ _ pos).eqTrans ?_)
  unfold residueVector
  exact (packed_eval_scalar_vector p F R S w a (pred p) A pos).eqSymm

/-- Evaluation at `w = Y^(p^m)` maps the field packet of `k` into the tower packet. -/
theorem residue_inclusion (p F N A D a S S0 m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove p F N (scalarImage p F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage p F N A) a ≐ basis p F zero)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one) (hm : Γ ⊢[PRAAx] le D (pw p m)) :
    let R := generatorRelation p F (substitutionVector p F N A D (coeffZero p F))
    let w := coeffPower p F R S (basis p F one) (pw p m)
    let R0 := generatorRelation p a (residueVector p a A)
    Γ ⊢[PRAAx] coeffHom packedEvalBody p a R0 S0 p F R S (packedEvalData p F R S w a) := by
  intro R w R0
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hF1 := le_trans Common.one_le_two hF
  have ha1 := le_trans Common.one_le_two ha
  have hR : Γ ⊢[PRAAx] lt R (pw p F) := generator_relation_lt p F _ pos
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw p a) := generator_relation_lt p a _ pos
  refine monic_eval_hom p a R0 S0 F R S w h2 ha hR0 hF1 hR ?_
  have src := generator_vector p a S0 (residueVector p a A) h2 ha
  refine (monic_eval_congr p F R S w a src).eqTrans ?_
  rw [CoordinateCoefficients.coordinate_scale]
  refine (packed_eval_scalar_vector p F R S w a one _ pos).eqTrans ?_
  refine (monic_eval_reduced _ _ _ _ _ _ _ pos).eqTrans ?_
  exact (residue_root p F N A D a S m hp hF hFD size ha1 haN hA top hA1 hm).eqSymm

#print axioms residue_root
#print axioms residue_inclusion

end LeanProofs.IPRA.Algebra.FiniteSeries
