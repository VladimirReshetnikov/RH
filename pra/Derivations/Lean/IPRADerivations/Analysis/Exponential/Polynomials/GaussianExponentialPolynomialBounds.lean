import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialPolynomialSum
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalVariableHornerBudget
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Foundations.CeilingDivision

/-! # Integer bounds on the unit disk for a family of polynomials

Round each Horner size up after division by the common coefficient
denominator. Taking the maximum over the rows keeps the bound independent
of repeated entries and gives zero on the empty family. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum

open_ipra

open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv ceilDiv_mul)
open LeanProofs.IPRA.Foundations.RangeMaximum (mx le_mx)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalVariableHornerBudget (size size_prefix denominator denominator_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : PTm n}

def diskCost (C : PTm n) := ceilDiv (size C one (length C)) (denominator C)
def cost (f : PTm 2) (N x : PTm n) := mx (diskCost f) N x

ipra_subst diskCost
ipra_subst cost [mx,subst_ap2]

theorem disk_bound (C z : PTm n) (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] bounded (evaluate C z) (diskCost C) one :=
  bounded_radius_mono _ _ _ _ _ (denominator_positive C) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _)
      (ceilDiv_mul _ _ (denominator_positive C)))
    (size_prefix C one z (length C) hz (le_refl _))

theorem cost_bound (f : PTm 2) (N x z i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] bounded (evaluate (inst2 f i x) z) (cost f N x) one := by
  have cap := le_mx (diskCost f) (x := x) hi
  simp only [inst2,subst_diskCost] at cap
  exact bounded_radius_mono_one cap (disk_bound _ z hz)

theorem row_bounds (f : PTm 2) (N x z i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hz : Γ ⊢[PRAAx] bounded z one one)
    (ha : Γ ⊢[PRAAx] le (cost (fstT f) N x) A) (hb : Γ ⊢[PRAAx] le (cost (sndT f) N x) B) :
    Γ ⊢[PRAAx] bounded (evaluate (fstT (inst2 f i x)) z) A one ⋏
      bounded (evaluate (sndT (inst2 f i x)) z) B one := by
  have a := cost_bound (fstT f) N x z i hi hz
  have b := cost_bound (sndT f) N x z i hi hz
  simp only [inst2,subst_fstT,subst_sndT] at a b
  exact .andI (bounded_radius_mono_one ha a) (bounded_radius_mono_one hb b)

#print axioms disk_bound
#print axioms cost_bound
#print axioms row_bounds

end LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum
