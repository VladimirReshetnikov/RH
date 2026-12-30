import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDefaultGrid

/-! # A scalar sufficient condition using the actual ordinary coset lattice

Only the grid and the degree are chosen in the model. Full rank,
the real Gram estimate, and all local comparisons follow from the
supply guard and the definition of the multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open RHEndpointUnit (cutoff)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_refl)
open RationalPrimeValuation (nonzero)

variable {D : PRAModel} {t : D.V} (u : GaussianWitness) (q : Request) (e : PTm 1)

theorem GaussianWitness.coset_ranks
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D t) (he : le one e ∈ theory D t) :
    comparisonRanks q (u.measuredRank q) (u.measuredDimension q) e (u.measuredMesh q)
      (theory D t) := by
  have ranks := of_derivation (ipra_uses [guard]) (u.coset_lift_ranks q hN).andE₁
  simp only [liftRanks, mem_and_iff] at ranks
  exact ⟨ranks.2.2.1,ranks.2.2.2.1,ranks.2.2.2.2.1,he,ranks.1⟩

theorem GaussianWitness.coset_product
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D t) (he : le one e ∈ theory D t)
    (price : u.cosetPrice q e ∈ theory D t) :
    let Q := multiply (u.measuredPower q e) (u.cosetMultiplier q e)
    productComparison q (u.measuredRank q) (u.measuredDimension q) e (u.measuredMesh q) Q
      (theory D t) := by
  intro Q
  have bound : (nonzero Q ⋏ shortProductBound q (u.measuredRank q) (u.measuredDimension q) e Q)
      ∈ theory D t := by
    ipra_derive [guard,price]
    exact u.coset_bound q e hN guard price
  obtain ⟨nz,cap⟩ := mem_and_iff.mp bound
  refine ⟨u.coset_ranks q e hN guard he,nz,cap,?_⟩
  intro p hp _
  refine ⟨u.measuredPower q e,u.cosetMultiplier q e,of_derivation .nil (rationalEq_refl _),?_⟩
  ipra_derive [guard,hp]
  exact u.coset_split q e hN guard hp

theorem rh_of_coset_price_at_cutoff
    (h : let s := (ordinary cutoff).actual cutoff cutoff
         ∀ (D : PRAModel) (t : D.V), Generated D t → dominates D t →
           ∃ j d : PTm 1, (GaussianWitness.forGrid j).cosetPrice s (succ d) ∈ theory D t) :
    RHDerivable := by
  apply rh_of_short_products_at_cutoff
  intro D t gen dom
  let s := (ordinary cutoff).actual cutoff cutoff
  obtain ⟨j,d,price⟩ := h D t gen dom
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) s.N := le_add_left _ _
  exact ⟨_,_,_,_,_,(GaussianWitness.forGrid j).coset_product s (succ d) hN
    (dom.ordinary_supply cutoff) (of_derivation .nil (Common.one_le_succ d)) price⟩

#print axioms GaussianWitness.coset_ranks
#print axioms GaussianWitness.coset_product
#print axioms rh_of_coset_price_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
