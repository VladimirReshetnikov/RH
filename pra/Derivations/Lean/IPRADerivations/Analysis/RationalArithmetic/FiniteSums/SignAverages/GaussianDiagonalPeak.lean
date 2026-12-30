import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianDiagonalSigns
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianRealPartLower

/-! # A denominator from an arbitrary parity table

For every square table B and every vector g the selected sum
D = 1 + ∑ⱼ |gⱼ|² (-1)^(Bⱼⱼ) ∏ᵢ (-1)^(Bᵢⱼ wᵢ)
has real part at least one. This includes the empty table.
A perturbation by at most one half has inverse bounded by two. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (inverse_bound reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qone)
open GaussianRealMaximum (real_one lower_of_real inverse_of_real)
open RationalArgmin (rationalLE rationalLE_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selected (B : PTm 3) (g : PTm 2) (N x : PTm n) :=
  word (phase B) (diagonal B g) N N x

def denominator (B : PTm 3) (g : PTm 2) (N x : PTm n) :=
  value (phase B) (diagonal B g) N N x (selected B g N x)
ipra_subst selected
ipra_subst denominator

theorem selected_lt (B : PTm 3) (g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] lt (selected B g N x) (pw two N) := word_lt _ _ _ _ _

theorem diagonal_peak (B : PTm 3) (g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] rationalLE (fstT qone) (fstT (denominator B g N x)) :=
  peak _ _ _ _ _ _ (diagonal_valid B g N x)

theorem denominator_inverse (B : PTm 3) (g : PTm 2) (N x : PTm n) :
    let D := denominator B g N x
    Γ ⊢[PRAAx] qmul D (reciprocal D) ≐ qone ⋏ bounded (reciprocal D) one one := by
  intro D
  have h := lower_of_real D one one (le_refl _)
    (rationalLE_congr real_one (.eqRefl _) (diagonal_peak (Γ := Γ) B g N x))
  exact .andI (reciprocal_identity_of_lower _ _ _ (le_refl _) (le_refl _) h)
    (inverse_bound _ _ _ (le_refl _) (le_refl _) h)

theorem nearby_inverse (B : PTm 3) (g : PTm 2) (N x v : PTm n)
    (err : Γ ⊢[PRAAx] distanceBounded (denominator B g N x) v one two) :
    Γ ⊢[PRAAx] qmul v (reciprocal v) ≐ qone ⋏ bounded (reciprocal v) two one :=
  inverse_of_real _ _ (diagonal_peak B g N x) err

#print axioms selected_lt
#print axioms diagonal_peak
#print axioms denominator_inverse
#print axioms nearby_inverse

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
