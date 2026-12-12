import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCharacterBound

/-! A character can be compared with any supported vanishing
cycle, including a corrected table of finite samples. The error
budget applies to the whole trace at each group element. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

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

theorem cycle_excess (X Y Z : PTm 2) (p r k s A m K x y B W : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hw : Γ ⊢[PRAAx] le one W)
    (law : Γ ⊢[PRAAx] Phase.tableLaw Z p y)
    (h : Γ ⊢[PRAAx] Dilation.raw Y Z p r k s y) :
    let N := dimension r k
    let G := survivors p N s
    let P := RegularFrame.ideal p N s A m
    (Γ ⊢[PRAAx] le (G*(two*B)) W) →
    (Γ ⊢[PRAAx] capped coeff G two (pairT K P)) →
    (Γ ⊢[PRAAx] closeMeans X Y G B W x y) →
    (Γ ⊢[PRAAx] excess (pairing X G K P x) (rationalValue p r k s K P)) := by
  intro N G P fit cap hxy
  have e := pairing_error coeff X Y G two B W (pairT K P) x y hw cap hxy
  have v := cycle_pair Y Z p r k s A m K y hp law h
  refine excess_of_unit _ _ (distance_radius_mono _ _ _ _ _ _ hw (le_refl one) ?_
    (distance_congr (.eqRefl _) v (.eqRefl _) (.eqRefl _) e))
  ipra_le sl fit

#print axioms cycle_excess

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
