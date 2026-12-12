import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeTranslate

/-! A determinant level test on the two scalar sums and local
matrix entries. The regular correction action is constructed here. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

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

theorem prime_entries (U f inv : PTm 2) (p r k s A m b H M d G Y Z y z C l V F J L : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (e : Γ ⊢[PRAAx] complement p r k s A m H)
    (hl : Γ ⊢[PRAAx] le one L) :
    let N := dimension r k
    let K := coefficient b
    let S := survivors p N s
    let B := C*S
    let W := isqrt (num 8*S)+one
    (Γ ⊢[PRAAx] le (K*K*s*(one+H+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] rowAction f inv S M (parameters p N s) y) →
    (Γ ⊢[PRAAx] preservesAll f U G S M z y) →
    (Γ ⊢[PRAAx] same Y (stretch Z M d (accuracy b)) M d) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint (L*(J*d))) (massSq V B l))) →
    (Γ ⊢[PRAAx] price (J*d) (L*K*K) (massSq F B l)) →
    (Γ ⊢[PRAAx] surveyErrors f (onBlocks translate) supportedSample
      S J d Z M y B l F V (blockData p N s zero) (sampleData p r k s (precision p W)) one W) →
    (Γ ⊢[PRAAx] retainedTests U (retained (operators f) p N s A m M (pairT M y)) G M d z Y) := by
  intro N K S B W size places rows keep scale hv hf test
  have fieldN : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have hw : Γ ⊢[PRAAx] le one W := le_add_left _ _
  have aux := block_action p N s C zero fieldN
  have close := survey_bound f inv _ _ supportedSample _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Common.one_le_mul J d hj hd) hw rows aux test
  exact prime_observed U (operators f) p r k s A m b H M d G Y Z (pairT M y) z C l V F J L
    hp hb hh hd hj hn e hl size places (row_unitary _ _ _ _ _ _ rows)
    (row_commuting _ _ _ _ _ _ _ _ _ rows keep) scale hv hf (.orI₂ close)

#print axioms prime_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
