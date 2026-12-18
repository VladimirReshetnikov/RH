import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitComputedCharts

/-! Bound the conjugacy average of the normalized chain phase
extended by zero. The estimate uses only primality and the
number of split places. All basis counts are computed here. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support upper)
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open SpreadClassPairing (meanEnergy)
open GaussianRationalHorner (qmul)
open SpreadClassMass (correlations)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open ChainList (computed computed_tests chainInput)

def normalizedInput (p r k s : PTm n) := blockPayload p r k s (chainForm p r k s)

def normalizedPhase := extension blockDigits blockReader

ipra_subst normalizedInput [subst_blockPayload,subst_chainForm]

theorem normalized_tally (p r k s D : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let T := tally (matrixCode blockDigits) (formCode blockDigits) blockDual
    Γ ⊢[PRAAx] le (support p r k s * ap2 (sumF T) D (chainInput p r k s))
      (D * (survivors p (dimension r k) s * two)) :=
  computed.install.counts.aggregate _ _ _ _ _ _ pr.andE₁ hs
    (computed.counts _ _ _ _ _ pr (computed_tests p r k s D pr))

def basisDen (p r k s : PTm n) := pred p * dualLength p r k s

def basisSum (p r k s : PTm n) :=
  let T := tally (matrixCode blockDigits) (formCode blockDigits) blockDual
  support p r k s * ap2 (sumF T) (basisDen p r k s) (chainInput p r k s)

theorem basisDen_pos (p r k s : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (basisDen p r k s) :=
  Common.one_le_mul _ _ (SpreadClassMass.pred_pos hp)
    (pw_one_le (le_trans Common.one_le_two hp) (capacity (dimension r k) s))

theorem normalized_count (p r k s d : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p) :
    let N := dimension r k
    let G := survivors p N s
    let y := pairT d (input p N s (normalizedInput p r k s))
    Γ ⊢[PRAAx] qmul (naturalPoint (basisDen p r k s))
      (correlations normalizedPhase conjugate G G (parameters p N s) y) ≐
      naturalPoint (basisSum p r k s) := by
  intro N G y
  let B := chainForm p r k s
  let H := dualLength p r k s
  let D := pred p * H
  let V := support p r k s
  let u := normalizedInput p r k s
  have hn : Γ ⊢[PRAAx] le one N := by ipra_le! using [N,dimension]
  have f : Γ ⊢[PRAAx] field p N := .andI pr.andE₁ (.andI hn pr)
  have e := layout_restrictions blockDigits blockReader blockDual p N s (upper r k*s) B
    (blockParams r k s) H d f (blocks_triangular _ _ _) (block_addresses _ _ _)
    (block_inversion p r k s B d pr)
  have size : Γ ⊢[PRAAx] pw p (upper r k*s) ≐ V := (pw_pow p (upper r k) s).eqSymm
  ipra_rw [size] at e using [subst_restrictions]
  exact correlation_count (matrixCode blockDigits) (formCode blockDigits) blockDual normalizedPhase
    (reverseIndex blockDigits blockReader) p N s V H u y f e
    (support_complete blockDigits blockDual p r k s B (blockParams r k s) D G pr)

theorem normalized_mass (p r k s d : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let N := dimension r k
    let G := survivors p N s
    let y := pairT d (input p N s (normalizedInput p r k s))
    Γ ⊢[PRAAx] positive (qsub (naturalPoint two)
      (meanEnergy normalizedPhase conjugate G G (parameters p N s) y)) := by
  intro N G y
  let D := basisDen p r k s
  have h := computed.counts _ _ _ _ _ pr (computed_tests p r k s D pr)
  refine mass computed.install.counts normalizedPhase p r k s D (chainInput p r k s) y
    pr.andE₁ pr hs (basisDen_pos _ _ _ _ pr.andE₁) h ?_
  exact GaussianPositiveRealArithmetic.positive_congr
    (GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _) (normalized_count p r k s d pr).eqSymm)
    (SpreadGramError.natural_order _ _ (le_refl _))

#print axioms basisDen_pos
#print axioms normalized_count
#print axioms normalized_tally
#print axioms normalized_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
