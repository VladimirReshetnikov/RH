import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCycleError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTraceDivision

/-! The unmodified finite samples already give an approximate
character criterion. The comparison is on a single trace per
group element, at a precision independent of the matrix size. -/

set_option autoImplicit false
set_option maxHeartbeats 325000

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
open SpreadSingular (groupWord subst_groupWord)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleData (p r k s q : PTm n) := pairT (pairT p (pairT r k)) (pairT s q)

def supportedSample : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let p := fstT x
  let r := fstT (sndT x)
  let k := sndT (sndT x)
  native p r k (fstT y) (sndT y) (groupWord p (dimension r k) (fstT y) (var 0))

ipra_subst sampleData

theorem supported_at (p r k s q i : PTm n) :
    Γ ⊢[PRAAx] inst2 supportedSample i (sampleData p r k s q) ≐
      native p r k s q (groupWord p (dimension r k) s i) := by
  unfold sampleData
  ipra_eval [supportedSample,subst_native,subst_groupWord,subst_dimension]

theorem sample_close (U : PTm 2) (p r k s W : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hw : Γ ⊢[PRAAx] le one W) :
    let q := precision p W
    let G := survivors p (dimension r k) s
    let x := sampleData p r k s q
    let y := pairT one (datum p r k s one q zero)
    Γ ⊢[PRAAx] closeMeans supportedSample (character (action U)) G one W x y := by
  dsimp only [closeMeans]
  ipra_enter [_hi] with [hp,hw] using [subst_distanceBounded,subst_precision,subst_datum,subst_sampleData]
  exact distance_congr (supported_at _ _ _ _ _ _).eqSymm
    (character_read U _ _ _ _ _ _ _ _ (le_refl _)).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hw (entry_error _ _ _ _ _ _ _ _ hp hw))

theorem close_trans (X Y Z : PTm 2) (G B C W x y z : PTm n)
    (hw : Γ ⊢[PRAAx] le one W) (h : Γ ⊢[PRAAx] closeMeans X Y G B W x y)
    (e : Γ ⊢[PRAAx] closeMeans Y Z G C W y z) :
    Γ ⊢[PRAAx] closeMeans X Z G (B+C) W x z := by
  unfold closeMeans
  ipra_enter [hi] with [hw] using [subst_distanceBounded]
  exact distance_triangle_same _ _ _ _ _ _ hw (h.allOpen.wk.impE hi) (e.allOpen.wk.impE hi)

#print axioms supported_at
#print axioms sample_close
#print axioms close_trans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
