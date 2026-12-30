import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianBinaryErrors
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianBinaryReciprocal

/-! # Per-term and tail estimates at the selected word

The selection uses only the first finite table. The comparison
coefficients may be different, and the remaining error can include
all terms omitted from the table. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData product_distance)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameReciprocal (anchor nameF nameData)
open GaussianNameRingLaws (oneF)
open GaussianRationalConjugation (point point_bound point_distance)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRationalRoundedPower (distance_mul_right_one)
open GaussianRationalRowBudgetSum (rowBounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A perturbation before squaring costs the sum of the two size bounds. -/
theorem diagonal_error (B : PTm 3) (g h : PTm 2) (j x A C R D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hg : Γ ⊢[PRAAx] bounded (inst2 g j x) A one) (hh : Γ ⊢[PRAAx] bounded (inst2 h j x) C one)
    (err : Γ ⊢[PRAAx] distanceBounded (inst2 g j x) (inst2 h j x) R D) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (diagonal B g) j x) (inst2 (diagonal B h) j x)
      (R*(A+C)) D := by
  rw [diagonal_at,diagonal_at,phase_at]
  have sq := product_distance _ _ _ _ _ _ _ _ _ hd (point_distance _ _ _ _ hd err) err hg
    (point_bound _ _ _ (le_refl one) hh)
  have hs := distance_mul_right_one hd (unit_bounded _ (phase_unit (inst3 B j j x))) sq
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) hs

theorem name_inverse_of_rows (B : PTm 3) (g d a : PTm 2) (N x u E T D : PTm n)
    (f : PR 2) (y k : PTm n) (hf : Γ ⊢[PRAAx] pointCN f y)
    (hk : Γ ⊢[PRAAx] le (anchor one) k) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rowBounds (diagonal B g) d a N x x u E D)
    (tail : Γ ⊢[PRAAx] distanceBounded (value (phase B) d N N x (selected B g N x))
      (ap2 f k y) T D)
    (budget : Γ ⊢[PRAAx] le ((ap2 (sumF a) N u*E+T)*num 4) D) :
    Γ ⊢[PRAAx] pointCN (nameF f) (nameData one y) ⋏
      crossEquivalent (multiplyF f (nameF f)) oneF (multiplyData f (nameF f) y (nameData one y)) y := by
  have head := value_error B (diagonal B g) d a N N x (selected B g N x) u E D hd h
  exact name_inverse B g N x f y k hf hk (distance_radius_mono _ _ _ _ _ _ hd (by ipra_pos)
    (le_congr (.eqRefl _) (one_mul D).eqSymm budget) (distance_triangle_same _ _ _ _ _ _ hd head tail))

#print axioms diagonal_error
#print axioms name_inverse_of_rows

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
