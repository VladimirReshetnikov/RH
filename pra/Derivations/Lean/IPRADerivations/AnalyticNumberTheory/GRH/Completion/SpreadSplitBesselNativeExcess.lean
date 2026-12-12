import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselNativeCharacter

/-! Use the original sampled character with error B/W.
Correcting the residue cycle costs another 1/W regardless
of the source dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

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

theorem native_excess (X : PTm 2) (p r k s A m K x B W : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hw : Γ ⊢[PRAAx] le one W) :
    let N := dimension r k
    let G := survivors p N s
    let P := RegularFrame.ideal p N s A m
    let y := sampleData p r k s (precision p W)
    (Γ ⊢[PRAAx] le (G*(two*(B+one))) W) →
    (Γ ⊢[PRAAx] capped coeff G two (pairT K P)) →
    (Γ ⊢[PRAAx] closeMeans X supportedSample G B W x y) →
    (Γ ⊢[PRAAx] excess (pairing X G K P x) (rationalValue p r k s K P)) := by
  intro N G P y fit cap e
  let q := precision p W
  let u := packet r k one q zero
  let z := pairT one (datum p r k s one q zero)
  have a := sample_close X p r k s W hp.andE₁ hw
  have near := close_trans X supportedSample (character (action X)) G B one W x y z hw e a
  exact cycle_excess X (character (action X)) (table clockProgram) p r k s A m K x z
    (B+one) W hp hw (law _ p N s u one hp.andE₁)
    (original X p r k s one q zero (le_refl _)) fit cap near

def tracePrecision (G : PTm n) := succ (G*num 4)

ipra_subst tracePrecision

theorem native_traces (F E : PTm 2) (p r k s A m K d a h : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one d) :
    let N := dimension r k
    let G := survivors p N s
    let P := RegularFrame.ideal p N s A m
    let W := tracePrecision G
    let y := sampleData p r k s (precision p W)
    let X := character (remainderModel F E)
    let x := pairT d (rawData d a h)
    (Γ ⊢[PRAAx] capped coeff G two (pairT K P)) →
    (Γ ⊢[PRAAx] traceErrors F E supportedSample G d a h y one W) →
    (Γ ⊢[PRAAx] excess (pairing X G K P x) (rationalValue p r k s K P)) := by
  intro N G P W y X x cap e
  have hw : Γ ⊢[PRAAx] le one W := Common.one_le_succ _
  exact native_excess X p r k s A m K x one W hp hw (by ipra_le! using [W,tracePrecision])
    cap (trace_errors F E supportedSample G d a h y one W hd hw e)

#print axioms native_excess
#print axioms native_traces

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
