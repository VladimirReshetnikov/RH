import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBasisProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScanMultiplier

/-! # A real estimate for the multiplier of a completed basis

Construct the auxiliary columns and the rational multiplier.
All prime tests then follow from the signed entry scans. The
remaining estimate compares the multiplier with the lift. -/

set_option autoImplicit false
set_option maxHeartbeats 5510000
set_option maxRecDepth 56800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open RHEndpointUnit (cutoff)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalDivision (divide rationalEq_refl)
open RationalGaussianEmbedding (embed)
open RationalOrthogonalBasis (completeBasis)
open RationalPrimeValuation (nonzero nonzero_left)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {D : PRAModel} {t : D.V} (q : Request) (r v e M G X : PTm 1)

def scanEstimate (Ω : Set (Fm PTm 1)) : Prop :=
  let m := e*v
  let A := gramMatrix G (completeBasis G X m (e*r)) m
  let y := entryMultiplier q r v e M A m
  comparisonRanks q r v e M Ω ∧ shortColumnBounds q r v e G X ∈ Ω ∧
    bounded (embed (divide y (chosenLift q v e))) one one ∈ Ω

theorem product_of_scan_estimate
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D t)
    (h : scanEstimate q r v e M G X (theory D t)) :
    let m := e*v
    let A := gramMatrix G (completeBasis G X m (e*r)) m
    let y := entryMultiplier q r v e M A m
    productComparison q r v e M (multiply (determinant A m) y) (theory D t) := by
  intro m A y
  obtain ⟨ranks,cols,price⟩ := h
  have realBound : (nonzero (multiply (determinant A m) y) ⋏
      shortProductBound q r v e (multiply (determinant A m) y)) ∈ theory D t := by
    obtain ⟨hr,rv,_,he,_⟩ := ranks
    ipra_derive [guard,he,hr,rv,cols,price]
    have basis := product_of_short_basis q r v e G X y hN guard he (le_trans hr rv)
      (.andI cols (.andI (entryMultiplier_nonzero q r v e M A m) price))
    exact basis.andE₂.andE₂
  obtain ⟨nz,cap⟩ := mem_and_iff.mp realBound
  refine ⟨ranks,nz,cap,?_⟩
  intro p hp _
  refine ⟨determinant A m,y,of_derivation .nil (rationalEq_refl _),?_⟩
  ipra_derive [hp,nz]
  exact entryMultiplier_split q r v e M A m hp (nonzero_left nz)

def scanInputs (u : PTm 1) : Prop :=
  let s := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (t : D.V), Generated D t → dominates D t →
    ∃ r v e M G X, scanEstimate s r v e M G X (theory D t)

theorem rh_of_scan_estimates_at_cutoff (h : scanInputs cutoff) : RHDerivable := by
  apply rh_of_short_products_at_cutoff
  intro D t gen dom
  let s := (ordinary cutoff).actual cutoff cutoff
  obtain ⟨r,v,e,M,G,X,est⟩ := h D t gen dom
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) s.N := le_add_left _ _
  exact ⟨r,v,e,M,_,product_of_scan_estimate s r v e M G X hN (dom.ordinary_supply cutoff) est⟩

#print axioms product_of_scan_estimate
#print axioms rh_of_scan_estimates_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
