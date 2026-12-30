import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianLinearRecovery
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicPrimitiveInverse

/-! # Uniform linear bounds from primitive phase observations

The recovery factor depends only on the conductor, even when the
numerator of the observation bound is an unbounded lattice parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianCyclotomicRecovery

open_ipra

open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Totient (phi)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open TerminalVacuumCyclotomicPairSeparation (clock)
open TerminalVacuumCyclotomicPrimitiveInverse (matrix inverse certified entryCap)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes nodes_length)
open TerminalVacuumCyclotomicVandermondeEval (valuesBounded coefficients coefficient_at residual_of_values)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amplification (P : PTm n) := phi P * entryCap P

theorem coefficient_bound (C p P E D i : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hp : Γ ⊢[PRAAx] le (clock P) p) (hC : Γ ⊢[PRAAx] length C ≐ phi P)
    (hi : Γ ⊢[PRAAx] lt i (phi P)) (hD : Γ ⊢[PRAAx] le one D)
    (values : Γ ⊢[PRAAx] valuesBounded C (nodes p P) (phi P) E D) :
    Γ ⊢[PRAAx] bounded (coefficient C (pred (phi P)) i) (amplification P * E) D := by
  have cert := certified p P hP hp
  have hm := Common.one_le_of_pos (Order.phi_pos (Common.pos_of_one_le hP))
  have rows := residual_of_values C (nodes p P) (phi P) E D hm hC (nodes_length p P) values
  exact bound_congr (coefficient_at C (phi P) i hi) (mul_assoc _ _ _).eqSymm (.eqRefl _)
    (GaussianLinearRecovery.recover (inverse p P) (matrix p P) (coefficients C (phi P))
      (phi P) (entryCap P) E D i cert.andE₁ cert.andE₂.andE₂ rows hD hi)

#print axioms coefficient_bound

end LeanProofs.IPRA.Analysis.GaussianCyclotomicRecovery
