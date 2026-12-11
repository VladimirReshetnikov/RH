import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourContradiction
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalUniformFirstOrderPolynomial

/-! The weighted window argument at unit tolerance. Compute caps directly
from the three polynomial tables. The disk radius and the accuracy for
the four sides do not depend on the mesh, so the mesh can be refined
after the window table has been chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourWindowCosts

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq_code)
open ContourJoinTwoLists (leftOn widthOn heightOn)
open FinitePolePilotChain (diskCap)
open GaussianRationalHorner (ofGaussian_represents)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalMonicReconstruction (monus_le_left)
open GaussianRationalUniformFirstOrderPolynomial (mass subst_mass value_bound)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalContourGeometry (centered rowCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The original polynomial has the computed Horner cap. -/
theorem disk_cap (P R : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] diskCap P R one (mass P R) one := by
  unfold diskCap
  ipra_enter [hw] using [subst_mass]
  exact value_bound _ _ _ (Order.shift_one_le hR).wk hw

def radius (J H : PTm n) := anchor J+num 4+num 3*H
def baseCap (J S X U : PTm n) := X+S*anchor J+U

/-- The sum of the unsigned coordinates bounds the lower left corner. -/
theorem base_bound (J S X U : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (centered J X S zero U) (baseCap J S X U) S := by
  unfold centered baseCap
  refine bounded_of_cleared _ _ _ _ _ hS hS (ofGaussian_represents _ _ hS) ?_
  ipra_le 𝔞 S*𝔞 S*(4*𝔞 X*𝔞 S*𝔞 (anchor J)+2*𝔞 U*(𝔞 X+𝔞 S*𝔞 (anchor J))) using
    (rw [normSq_code]; simp only [ZT.toZ]; (try ipra_simps); ring)

theorem radius_positive (J H : PTm n) : Γ ⊢[PRAAx] le one (radius J H) := by
  ipra_pos using [radius]

theorem radius_fits (J H S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le two (radius J H*S) := by
  ipra_le! with [hS] using [radius]

theorem room (J H A S X U : PTm n)
    (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] le (baseCap J (A*S) (leftOn A X) (A*U)+(widthOn A S X+heightOn A U))
      (radius J H*(A*S)) := by
  have w : Γ ⊢[PRAAx] le (widthOn A S X) (two*(A*S)) := monus_le_left _ _
  ipra_le! with [w,mul_le_mul_left A hX,mul_le_mul_left A hU] using [radius,baseCap,leftOn,heightOn]

/-- A single mesh bound suffices for the polynomial rectangle cost:
absorb both side lengths into the available disk radius. -/
theorem payment (K W H R S B : PTm n)
    (h : Γ ⊢[PRAAx] le (K+(W+H)) (R*S)) (hB : Γ ⊢[PRAAx] le (num 16*B) S) :
    Γ ⊢[PRAAx] le ((H*(W*(num 16*B)))*one) (one*(S*((R*S)*(R*S)))) := by
  have wh := le_trans (le_add_left _ _) h
  have hw := le_trans (le_add_right _ _) wh
  have hh := le_trans (le_add_left _ _) wh
  exact le_congr (by ipra_ring) (by ipra_ring)
    (Common.mul_le_mul hh (Common.mul_le_mul hw hB))

def accuracy (Mw H : PTm n) := one+Mw*(two+two*H)

theorem perimeter (Mw H S X U : PTm n) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] le (((Mw*one)*(two*(rowCount S X+two*U)))*one) (two*(accuracy Mw H*S)) := by
  have w : Γ ⊢[PRAAx] le (rowCount S X) (two*S) := monus_le_left _ _
  ipra_le! with [mul_le_mul_left Mw w,mul_le_mul_left Mw hU] using [accuracy]

#print axioms disk_cap
#print axioms base_bound
#print axioms room
#print axioms payment
#print axioms perimeter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourWindowCosts
