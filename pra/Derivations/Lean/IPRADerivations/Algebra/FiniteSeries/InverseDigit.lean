import IPRADerivations.Algebra.FiniteSeries.ClassZeroInverse
import IPRADerivations.Algebra.FiniteSeries.UnitReduction
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling

/-! # Vanishing of the first possible nonconstant term of a reciprocal

Project the boundary terms of the inverse identity modulo p. Only
the normalization of the unit and the coordinate operations matter. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_multiply scalar_residue_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (scalar_zero_vec project_scale project_zero)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [UnitReduction]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_digit_residue (q p D R S N I B W : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le two q)
    (div : Γ ⊢[PRAAx] dvd p q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hI : Γ ⊢[PRAAx] le one I) (live : Γ ⊢[PRAAx] lt I N)
    (supp : Γ ⊢[PRAAx] congruenceSupport q D N I zero B)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q D R S)
    (hW : Γ ⊢[PRAAx] entry W zero ≐ coeffUnit q D R S)
    (inv : Γ ⊢[PRAAx] jetMul q D R S N W B ≐ jetUnit q D R S N)
    (z : Γ ⊢[PRAAx] scalarVector p D one (entry B I) ≐ digitRows p D zero) :
    Γ ⊢[PRAAx] scalarVector p D one (entry W I) ≐ digitRows p D zero := by
  have pos := le_trans Common.one_le_two hq
  have e := class_zero_inverse q D R S N I B W pos hD hI live supp hB hW inv
    (fun A => UnitReduction.unit_action q D R S A hq hD hR)
  rw [coordinate_scale, coordinate_scale] at e
  have pr := (project_scale p q D D one (entry W I) hp pos div (le_refl D)).eqSymm
  refine Prf.eqTrans ?_ ((scalar_vector_multiply p D one one _ hp).eqSymm.eqTrans (pr.eqTrans ?_))
  · ipra_rw [one_mul] using [subst_scalarVector]
  ipra_rw [e, project_scale p q D D (pred q) (entry B I) hp pos div (le_refl D), z]
    using [subst_scalarVector]
  exact scalar_zero_vec _ _ _

#print axioms inverse_digit_residue

end LeanProofs.IPRA.Algebra.FiniteSeries
