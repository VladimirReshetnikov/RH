import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorHankel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorImages
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalReconstruction

/-! A uniform rounding precision that preserves Hankel rank.
The determinant of VᵀV is det(V)². Its inverse is bounded by
Q^(2m²), without reference to any sampling denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorRank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (oneCode normSq_one)
open GaussianApproximateDeterminantConjugation (reciprocalBound)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianRationalFiberVandermonde (W)
open GaussianRationalHorner (qzero qmul qmul_canonical ofGaussian_represents)
open GaussianRationalMetric (bounded distanceBounded bounded_to_cleared)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalReciprocal
  (bound_congr reciprocal reciprocal_identity bounded_product_one bounded_product_one_right)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalSyntheticDivision (qone qsub_congr qmul_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarDeterminantVariation (determinant_distance)
open GaussianVandermondeSeparationReciprocal (reciprocal_of_separated_roots)
open TerminalGeneratorBounds (height)
open TerminalGeneratorHankel (product rounded radius close images distances bounds)
open TerminalTraceGenerator (regular)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseBound (m Q : PTm n) := pw (pw Q m) m
def denominator (m H Q : PTm n) :=
  succ (sensitivity m (radius m H) * (inverseBound m Q * inverseBound m Q))

ipra_subst inverseBound
ipra_subst denominator

private theorem tiny_one (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded qone A D) : Γ ⊢[PRAAx] le D A := by
  have e := bounded_to_cleared qone oneCode one A D (le_refl one) hD
    (ofGaussian_represents _ _ (le_refl _)) h
  exact Common.le_of_sq_le (le_congr ((congrMul (.eqRefl _) normSq_one).eqTrans
    (Common.mul_one_right _)) (by ipra_ring) e)

theorem survives (x y L S D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] qmul x (reciprocal x) ≐ qone)
    (hb : Γ ⊢[PRAAx] bounded (reciprocal x) L one)
    (e : Γ ⊢[PRAAx] distanceBounded (qmul x x) y S D)
    (p : Γ ⊢[PRAAx] lt (S*(L*L)) D) : Γ ⊢[PRAAx] neg (y ≐ qzero) := by
  ipra_enter [hy] with [hD,h,hb,e,p]
  have z := (qsub_congr (.eqRefl (qmul x x)) hy).eqTrans (qsub_zero_right _ (qmul_canonical _ _))
  have small := bounded_product_one_right hD
    (bound_congr z (.eqRefl _) (.eqRefl _) e) (bounded_product_one hb hb)
  have unit := (qmul_shuffle x x (reciprocal x) (reciprocal x)).eqTrans
    ((qmul_congr h h).eqTrans (qmul_one_right qone qone_canonical))
  exact le_lt_absurd _ (tiny_one _ _ hD (bound_congr unit (.eqRefl _) (.eqRefl _) small)) p

theorem certified (A m H Q D : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hH : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images A m H) (sep : Γ ⊢[PRAAx] separation A Q)
    (pay : Γ ⊢[PRAAx] le (denominator m H Q) D)
    (ok : Γ ⊢[PRAAx] close A m D) : Γ ⊢[PRAAx] regular A m := by
  have hD := le_trans (Common.one_le_succ _) pay
  have r : Γ ⊢[PRAAx] reciprocalBound (W A m) m (inverseBound m Q) :=
    reciprocal_of_separated_roots A m Q ha hQ sep
  have e := distances A m D ha ok
  have b := bounds A m H D ha hH h hD e
  have d := determinant_distance _ _ _ _ _ _ hD b.andE₁ b.andE₂ e
  have prod := (scalar_det_multiply (Γ := Γ) (GaussianRationalRowIndependence.transpose (W A m) m m)
    (W A m) m).eqTrans (qmul_congr (scalar_det_transpose _ _) (.eqRefl _))
  have near := GaussianRationalDistanceOrder.distance_congr prod (.eqRefl _)
    (Common.mul_one_right _) (.eqRefl _) d
  exact full_rank_of_nonzero (rounded A m) m (RationalRowSpanGaussianEmbedding.matrix_shape _ _ _)
    (survives _ _ _ _ _ hD (reciprocal_identity _ r.andE₁) r.andE₂ near pay)

theorem of_tuples (X F m k R Q D : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] TerminalGeneratorImages.caps X m k R)
    (hf : Γ ⊢[PRAAx] TerminalGeneratorImages.marks X F m k Q)
    (pay : Γ ⊢[PRAAx] le (denominator m (height k R Q) Q) D)
    (ok : Γ ⊢[PRAAx] close (TerminalGeneratorImages.images X m k R Q) m D) :
    Γ ⊢[PRAAx] regular (TerminalGeneratorImages.images X m k R Q) m := by
  refine certified _ _ (height k R Q) Q D (TerminalGeneratorImages.count _ _ _ _ _)
    (Common.one_le_mul _ _ (TerminalGeneratorBounds.positive _ _ _) hR) hQ ?_
    (TerminalGeneratorImages.distinct X F m k R Q hR hQ hx hf) pay ok
  unfold images
  ipra_enter [hi] with [hx]
  exact TerminalGeneratorImages.size _ _ _ _ _ _ hx hi

#print axioms certified
#print axioms of_tuples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorRank
