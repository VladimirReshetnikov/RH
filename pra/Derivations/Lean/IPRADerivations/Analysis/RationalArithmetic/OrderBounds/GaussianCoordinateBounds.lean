import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # Radius bounds on the embedded coordinates of a Gaussian rational -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open GaussianCoordinateRadius (raw_coordinates)
open GaussianRationalL1 (raw_den_positive raw_represents)
open GaussianRationalMetric (bounded)

theorem coordinates_bound {n : ℕ} {Γ : List (Fm PTm n)} {z A B : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] bounded z A B) :
    Γ ⊢[PRAAx] bounded (embed (fstT z)) A B ⋏ bounded (embed (sndT z)) A B := by
  have both := raw_coordinates z A B hB h
  have den := raw_den_positive (Γ := Γ) z
  have rep := raw_represents (Γ := Γ) z
  exact .andI
    ((bounded_fraction_iff A den hB rep.andE₁).iffMpr
      (le_congr (mul_comm B _) (.eqRefl _) both.andE₁))
    ((bounded_fraction_iff A den hB rep.andE₂).iffMpr
      (le_congr (mul_comm B _) (.eqRefl _) both.andE₂))

#print axioms coordinates_bound

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
