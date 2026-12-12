import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeAllowance

/-! Use the regular block action to test a scalar correction. Both
tables can be rectangular and their common width is arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_congr
  positive_natural subst_positive)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadMatrixTrace (same subst_same read chain pre post flip tr subst_tr trace_eq)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadClassPairing (combination subst_combination character character_at coeff symmetrize)
open SpreadGramError (inner subst_inner)
open SpreadLevelScale (coefficient share)
open SpreadSingular (field survivors)
open SpreadDualVolume (dimension)
open SpreadRamifiedBudget (accuracy)
open SpreadClassMass (price)
open Labels.PrimeFactors (block bits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def regularRows := operators (onBlocks translate)
def probeRows (p N s C : PTm n) := pairT (C*survivors p N s) (blockData p N s zero)
def measured (D : PTm 2) := observations (amplitude D) regularRows

theorem prime_observed (U D : PTm 2) (p r k s A m b H M d G Y Z y z C l V F J L : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (e : Γ ⊢[PRAAx] complement p r k s A m H)
    (hl : Γ ⊢[PRAAx] le one L) :
    let N := dimension r k
    let K := coefficient b
    let S := survivors p N s
    let B := C*S
    let a := observedAt J d (frameData Z M d y) V F B l (probeRows p N s C)
    let W := isqrt (num 8*S)+one
    (Γ ⊢[PRAAx] le (K*K*s*(one+H+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] unitary D S M (parameters p N s) y) →
    (Γ ⊢[PRAAx] commuting U D G S M z y) →
    (Γ ⊢[PRAAx] same Y (stretch Z M d (accuracy b)) M d) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint (L*(J*d))) (massSq V B l))) →
    (Γ ⊢[PRAAx] price (J*d) (L*K*K) (massSq F B l)) →
    (Γ ⊢[PRAAx] meanSquare (measured D) p r k s a ⋎
      closeMeans (measured D) supportedSample S one W a (sampleData p r k s (precision p W))) →
    (Γ ⊢[PRAAx] retainedTests U (retained D p N s A m M y) G M d z Y) := by
  intro N K S B a W size places rep commute scale hv hf test
  have f : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have ref := rational_price p r k s A m b H (J*d) hp hb hh hn e size places
  have cap := coeff_energy_bound p r k s A m b H hp hb hh hn e size places
  have aux := row_unitary _ _ _ _ _ _ (block_action p N s C zero f)
  refine probe_retained U D regularRows p N s A m b M d G Y Z y z V F B l (probeRows p N s C) J L _
    f hj hd hl rep aux commute scale hv hf ref ?_
  have hw : Γ ⊢[PRAAx] le one W := le_add_left _ _
  have fit : Γ ⊢[PRAAx] le (num 8*S) (W*W) := le_of_lt (lt_isqrt_succ_sq _)
  exact .orE test (mean_excess (measured D) p r k s A m K a hp.wk cap.wk Prf.hyp0)
    (native_square (measured D) p r k s A m K a W hp.wk hw.wk fit.wk cap.wk Prf.hyp0)

#print axioms prime_observed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
