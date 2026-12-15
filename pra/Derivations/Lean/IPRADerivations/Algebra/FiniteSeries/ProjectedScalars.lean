import IPRADerivations.Algebra.FiniteSeries.JetMapScale
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.HalfReduction

/-! # Projection with different representatives of a scalar

The two scalar codes only need to agree at the smaller modulus.
In particular the inverse of two can be computed at either precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (halfUnit half_reduction scalar_residue_congr)
open Coefficients CoordinateCoefficients

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_scale_residues (p Q D I a b : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (hD : Γ ⊢[PRAAx] le I D)
    (eq : Γ ⊢[PRAAx] rem a p ≐ rem b p) :
    Γ ⊢[PRAAx] homScale projectBody Q D p I (pairT p I) a b := by
  unfold homScale
  ipra_enter with [hp,hQ,hdiv,hD,eq] using [dvd,rem]
  refine (project_body _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (project_body _ _ _).eqSymm)
  rw [coordinate_scale, coordinate_scale]
  exact (FiniteAlgebra.project_scale _ _ _ _ _ _ hp hQ hdiv hD).eqTrans
    (scalar_residue_congr _ _ _ _ _ hp eq)

theorem half_projection (p Q D I : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (hD : Γ ⊢[PRAAx] le I D)
    (op : Γ ⊢[PRAAx] rem p two ≐ one) (oQ : Γ ⊢[PRAAx] rem Q two ≐ one) :
    Γ ⊢[PRAAx] homScale projectBody Q D p I (pairT p I) (halfUnit Q) (halfUnit p) :=
  project_scale_residues p Q D I _ _ hp hQ hdiv hD (half_reduction _ _ hp hQ hdiv op oQ)

#print axioms project_scale_residues
#print axioms half_projection

end LeanProofs.IPRA.Algebra.FiniteSeries
