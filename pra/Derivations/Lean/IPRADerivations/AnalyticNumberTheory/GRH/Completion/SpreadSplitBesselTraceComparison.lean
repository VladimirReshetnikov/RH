import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselNativeExcess

/-! Two tests on the traces before the central pairing.
One permits cancellation over all nonzero scalar conjugations.
The other measures the discrepancy from the ordinary samples
directly on the two original amplitude traces. -/

set_option autoImplicit false
set_option maxHeartbeats 335000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceComparison (F E : PTm 2) (p r k s d a h : PTm n) :=
  let G := survivors p (dimension r k) s
  let W := tracePrecision G
  let y := sampleData p r k s (precision p W)
  let X := character (remainderModel F E)
  let x := pairT d (rawData d a h)
  orbitError X p r k s x one (succ (G*two)) ⋎ traceErrors F E supportedSample G d a h y one W

ipra_subst traceComparison

theorem comparison (F E : PTm 2) (p r k s A m K d a h : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one d) :
    let G := survivors p (dimension r k) s
    let P := RegularFrame.ideal p (dimension r k) s A m
    let X := character (remainderModel F E)
    let x := pairT d (rawData d a h)
    (Γ ⊢[PRAAx] capped coeff G two (pairT K P)) →
    (Γ ⊢[PRAAx] traceComparison F E p r k s d a h) →
    (Γ ⊢[PRAAx] excess (pairing X G K P x) (rationalValue p r k s K P)) := by
  intro G P X x cap h'
  refine .orE h' ?_ (native_traces F E p r k s A m K d a h hp.wk hd.wk cap.wk Prf.hyp0)
  exact scalar_excess X p r k s A m K x one (succ (G*two)) hp.wk
    (Common.one_le_succ _) (by ipra_le!) cap.wk Prf.hyp0

#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
