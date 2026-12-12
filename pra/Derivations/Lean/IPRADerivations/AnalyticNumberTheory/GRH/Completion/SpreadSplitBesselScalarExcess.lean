import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarMean
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRationalRead

/-! The scalar test permits a uniform error B/D in the
p−1 term means. No bound on an individual diagonal entry of
a matrix and no separate phase table are required. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors field nonempty)
open SpreadDualVolume (dimension subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient)
open SpreadClassPairing (character character_at coeff hermitian_star model_trace symmetrize)
open SpreadGramError (inner subst_inner sub_congr subst_centered)
open SpreadMatrixTrace (tr subst_tr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_natural
  positive_congr subst_positive)
open SpreadMatrixCompression (subst_energy)
open SpreadClassPairing (average average_at orbit_at)
open SpreadClassMass (matchesAt inner_eq pick pick_at repack repack_at
  selected_pair pred_pos)
open Dilation (selector key select_at subst_key)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalConjugation (point_bound)
open GaussianRationalRoundedPower (distance_mul_left_one)
open SpreadGramError (mixed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orbitError (Y : PTm 2) (p r k s y B D : PTm n) :=
  let N := dimension r k
  let G := survivors p N s
  closeMeans (scalarMean (front Y)) normalizedPhase G B D
    (scalarArgs G p N s (key p r k s y)) (key p r k s zero)

ipra_subst orbitError

theorem scalar_excess (Y : PTm 2) (p r k s A m K y B D : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one D) :
    let N := dimension r k
    let G := survivors p N s
    let P := RegularFrame.ideal p N s A m
    (Γ ⊢[PRAAx] le (G*(two*B)) D) →
    (Γ ⊢[PRAAx] capped coeff G two (pairT K P)) →
    (Γ ⊢[PRAAx] orbitError Y p r k s y B D) →
    (Γ ⊢[PRAAx] excess (pairing Y G K P y) (rationalValue p r k s K P)) := by
  intro N G P fit cap err
  have e := pairing_error coeff (scalarMean (front Y)) normalizedPhase G two B D (pairT K P)
    (scalarArgs G p N s (key p r k s y)) (key p r k s zero) hd cap err
  refine excess_of_unit _ _ (distance_radius_mono _ _ _ _ _ _ hd (le_refl one) ?_
    (distance_congr (scalar_pair Y p r k s A m K y hp).eqSymm (.eqRefl _)
      (.eqRefl _) (.eqRefl _) e))
  ipra_le sl fit

#print axioms scalar_excess

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
