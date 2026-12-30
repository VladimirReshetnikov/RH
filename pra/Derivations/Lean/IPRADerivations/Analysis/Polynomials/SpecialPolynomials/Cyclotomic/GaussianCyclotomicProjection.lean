import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.GaussianCyclotomicMatrixMeasurement
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedCoordinateProjection

/-! # Primitive phase measurements by coordinate projection

If every phase value is already a coordinate of a regular vector,
the corresponding selector gives its measuring row. The radius budget
depends only on the coordinate addresses and the vector length. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianCyclotomicProjection

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianConstantName (constantF)
open GaussianCyclotomicMatrixMeasurement (samples)
open GaussianGeneralPolynomialValueName (subst_nameData)
open GaussianNameEquivalence (subst_crossEquivalent cross_symm cross_trans)
open GaussianNamedCoordinateProjection (selector project)
open GaussianNamedCyclotomicMeasure (subst_point identities measurements budget measurements_of_identities)
open GaussianNamedFiniteProductFamily (regularRows subst_regularRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem evaluate (a : PR 3) (f : PR 2) (t q : PTm 2) (N x Y P d U z : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x)
    (obs : Γ ⊢[PRAAx] samples a f t q N x Y P d U z) :
    Γ ⊢[PRAAx] identities a f constantF t selector q N x Y P d U z := by
  unfold identities
  ipra_enter [hj] with [hf] using [subst_regularRows,subst_nameData,
    subst_crossEquivalent,subst_point,GaussianNamedLinearForm.subst_data,phi,subst_ap2]
  have sample := Prf.impE obs.allOpen.wk hj
  exact .andI (GaussianNamedCoordinateProjection.regular _ _)
    (cross_trans _ _ _ _ _ _ sample.andE₂
      (cross_symm _ _ _ _ (project f t _ _ _ hf sample.andE₁)))

theorem measure (a : PR 3) (f : PR 2) (t q b : PTm 2) (N x Y L i P d U z : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hi : Γ ⊢[PRAAx] lt i L)
    (obs : Γ ⊢[PRAAx] samples a f t q N x (inst2 b i Y) P d U z) :
    Γ ⊢[PRAAx] measurements a f constantF t selector q N x (inst2 b i Y)
      (budget constantF selector q b N (phi P) L Y) P d U z :=
  measurements_of_identities _ _ _ _ _ _ b _ _ Y L i _ _ _ _ hi
    (evaluate a f t q N x _ P d U z hf obs)

#print axioms evaluate
#print axioms measure

end LeanProofs.IPRA.Analysis.GaussianCyclotomicProjection
