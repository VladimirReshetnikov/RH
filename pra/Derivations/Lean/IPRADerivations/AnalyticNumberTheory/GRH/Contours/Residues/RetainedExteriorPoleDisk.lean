import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedHalfPlanePoleDisk

/-! # A fixed rational disk for the exterior pole at zero on the report rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPoleDisk

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal qone power bound_congr)
open GaussianRationalDistanceOrder (distance_congr)
open RetainedHorizontalContourGeometry (point)
open RetainedHalfPlanePoleDisk (diskContractionDen diskContractionNum diskInverseScale diskChart diskDerivativeSample
  disk_chart_contracts disk_chart_complement disk_derivative_identity disk_pole_error)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def scaleDenominator (H : PTm n) : PTm n := num 8*((H+two)*(H+two))
def contractionNumerator (H : PTm n) : PTm n := monus (num 8*scaleDenominator H) one

/-- 1−z/C at the original physical query, expressed in the common
positive integer denominator. -/
def chart (H x S a b : PTm n) : PTm n := diskChart (scaleDenominator H) x S a b

theorem scale_lower (H : PTm n) : Γ ⊢[PRAAx] le two (scaleDenominator H) := by
  have h₂ : Γ ⊢[PRAAx] le two (H+two) := le_add_left two H
  have h₄ := mul_le_mul_left (num 8) (Common.mul_le_mul h₂ h₂)
  refine le_trans ?_ h₄
  exact le_of_eq_add (d := num 30) (by ipra_ring)

private theorem contraction_den_eq (H : PTm n) :
    Γ ⊢[PRAAx] diskContractionDen (scaleDenominator H) (num 4) ≐ num 8*scaleDenominator H := by
  unfold diskContractionDen
  ipra_ring

private theorem contraction_num_eq (H : PTm n) :
    Γ ⊢[PRAAx] diskContractionNum (scaleDenominator H) (num 4) ≐ contractionNumerator H :=
  congrMonus (contraction_den_eq H) (.eqRefl one)

private theorem exterior_box (H x S a b : PTm n)
    (hx : Γ ⊢[PRAAx] le x (two*S)) (ht : Γ ⊢[PRAAx] le (ad b a) (H*S)) :
    Γ ⊢[PRAAx] le (num 4*(x*x+ad b a*ad b a)) (scaleDenominator H*(S*S)) := by
  have hxs := Common.mul_le_mul hx hx
  have hts := Common.mul_le_mul ht ht
  have hh : Γ ⊢[PRAAx] le (x*x+ad b a*ad b a) ((H+two)*(H+two)*(S*S)) := by
    apply le_trans (add_le_add₂ hxs hts)
    ipra_le 4*𝔞 H*𝔞 S^2
  have h48 : Γ ⊢[PRAAx] le (num 4) (num 8) := le_of_eq_add (d := num 4) (by ipra_ring)
  exact le_trans (mul_le_mul_left (num 4) hh)
    (le_congr (.eqRefl _) (by unfold scaleDenominator; ipra_ring)
      (mul_le_mul_right ((H+two)*(H+two)*(S*S)) h48))

/-- The disk contains every original physical query of the selected
rectangle. The explicit contraction is independent of the mesh. -/
theorem chart_contracts (H x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*x)) (ht : Γ ⊢[PRAAx] le (ad b a) (H*S)) :
    Γ ⊢[PRAAx] bounded (chart H x S a b) (contractionNumerator H) (num 8*scaleDenominator H) :=
  bound_congr (.eqRefl _) (contraction_num_eq H) (contraction_den_eq H)
    (disk_chart_contracts (scaleDenominator H) (num 4) x S a b
      (le_trans Common.one_le_two (scale_lower H)) (Common.one_le_succ (num 3)) hS
      (le_trans hx (mul_le_mul_right S (scale_lower H)))
      (exterior_box H x S a b hx ht) hl)

theorem complement (H x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S)) :
    Γ ⊢[PRAAx] qsub qone (chart H x S a b) ≐ qmul (ofGaussian oneCode (scaleDenominator H)) (point x S a b) :=
  disk_chart_complement (scaleDenominator H) x S a b (le_trans Common.one_le_two (scale_lower H)) hS
    (le_trans hx (mul_le_mul_right S (scale_lower H)))

/-- A specific finite polynomial approximation to the exterior pole,
namely λ⁻¹ times the first N powers of the disk coordinate. -/
def derivativeSample (H x S a b N : PTm n) : PTm n :=
  diskDerivativeSample (scaleDenominator H) x S a b N

theorem derivative_identity (H x S a b N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S)) :
    Γ ⊢[PRAAx] qmul (point x S a b) (derivativeSample H x S a b N) ≐
      qsub qone (power (chart H x S a b) N) :=
  disk_derivative_identity (scaleDenominator H) x S a b N (le_trans Common.one_le_two (scale_lower H)) hS
    (le_trans hx (mul_le_mul_right S (scale_lower H)))

/-- The derivative polynomial approaches the bare pole at zero
uniformly on the original rectangle with an explicit rational rate. -/
theorem exterior_pole_error (H x S a b N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*x)) (ht : Γ ⊢[PRAAx] le (ad b a) (H*S)) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (point x S a b)) (derivativeSample H x S a b N)
      (num 4*contractionNumerator H) (contractionNumerator H+N) :=
  distance_congr (.eqRefl _) (.eqRefl _)
    (congrMul (.eqRefl (num 4)) (contraction_num_eq H))
    (congrAdd (contraction_num_eq H) (.eqRefl N))
    (disk_pole_error (scaleDenominator H) (num 4) x S a b N
      (le_trans Common.one_le_two (scale_lower H)) (Common.one_le_succ (num 3)) hS
      (le_trans hx (mul_le_mul_right S (scale_lower H)))
      (exterior_box H x S a b hx ht) hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPoleDisk
