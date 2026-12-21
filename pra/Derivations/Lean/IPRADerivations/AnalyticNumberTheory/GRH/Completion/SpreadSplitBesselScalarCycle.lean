import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarMean
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRationalRead

/-! Every supported phase table with value one at zero and
vanishing total gives exactly the same projection pairing. This
holds before taking real parts and without a precision bound. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadClassPairing (coeff)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (subst_tr)
open GaussianRationalNaturalScale (subst_naturalPoint)
open GaussianRationalHorner (subst_qadd subst_qmul)
open GaussianRationalConjugation (subst_point)
open GaussianRationalMetric (subst_qsub)
open GaussianPositiveRealArithmetic (subst_positive)
open SpreadClassMass (inner_eq)
open SpreadSplit.Dilation (selector key subst_key)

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
