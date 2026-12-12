import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarMean
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRationalRead

/-! Every supported phase table with value one at zero and
vanishing total gives exactly the same projection pairing. This
holds before taking real parts and without a precision bound. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cycle_pair (Y Z : PTm 2) (p r k s A m K y : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (law : Γ ⊢[PRAAx] Phase.tableLaw Z p y)
    (h : Γ ⊢[PRAAx] Dilation.raw Y Z p r k s y) :
    let N := dimension r k
    let G := survivors p N s
    let P := RegularFrame.ideal p N s A m
    Γ ⊢[PRAAx] pairing Y G K P y ≐ rationalValue p r k s K P := by
  intro N G P
  let z := key p r k s y
  let u := input p N s (normalizedInput p r k s)
  have rows := Dilation.tests (front Y) (front Z) p r k s y hp
    (law_front Z p y u law) (raw_front Y Z p r k s y u h)
  have trace := Phase.trace _ _ _ _ _ _ _ _ hp rows
  have mean := SpreadClassMass.torus_sample (front Y) normalizedPhase conjugate selector Phase.residue
    G G p (parameters p N s) z hp.andE₁ trace.andE₁ trace.andE₂
  have eq := inner_eq coeff normalizedPhase coeff (scalarMean (front Y)) G
    (pairT K P) z (pairT K P) (scalarArgs G p N s z) (.allI (.impI (.eqRefl _))) mean.andE₂.andE₂
  exact (scalar_pair Y p r k s A m K y hp).eqTrans
    (eq.eqSymm.eqTrans (rational_value_at p r k s K P y).eqSymm)

#print axioms cycle_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
