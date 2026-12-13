import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOuterPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedCoupling

/-! Decompose the price into the frame cost and the number of
neighbor charges. Each source height contributes its own degree
times the charge, and the partner variable is counted once. -/

set_option autoImplicit false
set_option maxHeartbeats 1730000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open TerminalNullChoice (neighborCharge subst_neighborCharge)

def sourceChargeData (C u v b : PTm n) := pairT C (pairT u (pairT v b))
ipra_subst sourceChargeData

def sourceChargeBody : PTm 2 :=
  let h := succ (var 0)
  let a := sndT (var 1)
  totalDegree (entry (fstT (var 1)) h) h *
    neighborCharge (fstT a) (fstT (sndT a)) (sndT (sndT a)) h

theorem source_charge_body_at (C u v b i : PTm n) :
    Γ ⊢[PRAAx] inst2 sourceChargeBody i (sourceChargeData C u v b) ≐
      totalDegree (entry C (succ i)) (succ i) * neighborCharge u v b (succ i) := by
  ipra_eval [sourceChargeBody,sourceChargeData,totalDegree,subst_entry,subst_neighborCharge]

private theorem split_source_height (p F S m J N U M K A B E r s t C b R h : PTm n) :
    Γ ⊢[PRAAx] sourceHeightPrice p F S m J N U M K A B E r s t C b R h ≐
      sourceHeightPrice p F S m J N U M K A B E r s t C b zero h +
        R * (totalDegree (entry C h) h * neighborCharge (entry M s) (entry M t) b h) := by
  let x := siteAt U M K A B E r s
  let y := siteAt U M K A B E r t
  let Z := x.priceWord p F S m J N h
  let c := neighborCharge x.mark y.mark b h
  refine (monomial_price_shift (entry C h) h Z (R*c)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAdd (monomial_price_shift (entry C h) h Z (zero*c)) (.eqRefl _)).eqSymm
  change Γ ⊢[PRAAx] _ ≐ _ + R * (totalDegree (entry C h) h * c)
  ipra_ring

theorem split_height_sum (p F S m J N U M K A B E r s t C b R L : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF sourceHeightBody) L (sourceHeightData p F S m J N U M K A B E r s t C b R) ≐
      ap2 (sumF sourceHeightBody) L (sourceHeightData p F S m J N U M K A B E r s t C b zero) +
        R * ap2 (sumF sourceChargeBody) L (sourceChargeData C (entry M s) (entry M t) b) := by
  ipra_sum_lin on L [_hi] using [subst_sourceHeightData,subst_sourceChargeData,subst_entry]
  ipra_rw [source_height_body_at,source_height_body_at,source_charge_body_at]
  exact split_source_height _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

def outerFrameCost (p F S m J N U M K A B E r s t h' C j b : PTm n) :=
  let y := siteAt U M K A B E r t
  ap2 (sumF sourceHeightBody) N (sourceHeightData p F S m J N U M K A B E r s t C b zero) +
    y.cost p F S m J N h' j

def outerNeighborCost (N M s t h' C b : PTm n) :=
  ap2 (sumF sourceChargeBody) N (sourceChargeData C (entry M s) (entry M t) b) +
    neighborCharge (entry M t) (entry M s) b h'
ipra_subst outerNeighborCost
ipra_subst outerFrameCost [siteAt,Site.cost,Site.tests,Site.fees,Site.columns,subst_sourceHeightData,
  subst_rowPrice,subst_matrix,subst_edgePrices,subst_rightFactor,subst_oppositeList,
  subst_incidentFlags,subst_incidentExponents,subst_entry]

theorem outer_price_split (p F S m J N U M K A B E r s t h' C j b R : PTm n) :
    Γ ⊢[PRAAx] outerPrice p F S m J N U M K A B E r s t h' C j b R ≐
      outerFrameCost p F S m J N U M K A B E r s t h' C j b +
        R * outerNeighborCost N M s t h' C b := by
  dsimp only [outerPrice,outerFrameCost,outerNeighborCost,siteAt]
  ipra_rw [split_height_sum]
  ipra_ring

#print axioms source_charge_body_at
#print axioms split_height_sum
#print axioms outer_price_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
