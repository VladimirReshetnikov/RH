import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftDirection

/-! The source frame cost is the weight of the actual direction
multiplied by the Frobenius exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private priceBody from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialPrice
open TerminalNullChoice (neighborCharge subst_neighborCharge)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceRowCost (p F S m J N U M K A B E r s h i : PTm n) :=
  (siteAt U M K A B E r s).cost p F S m J N (succ h) i
ipra_subst sourceRowCost [siteAt,Site.cost,Site.tests,Site.fees,Site.columns,subst_rowPrice,
  subst_matrix,subst_edgePrices,subst_rightFactor,subst_oppositeList,subst_incidentFlags,
  subst_incidentExponents,subst_entry]

theorem source_row_cost_at (p F S m J N U M K A B E r s t h i b q j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ h)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] sourceHeightPrice p F S m J N U M K A B E r s t (heightPoint N h i q) b zero (succ j) ≐
      eqb h j * (q * sourceRowCost p F S m J N U M K A B E r s h i) := by
  let x := siteAt U M K A B E r s
  let y := siteAt U M K A B E r t
  let Z := x.priceWord p F S m J N (succ j)
  change Γ ⊢[PRAAx] monomialPrice (entry (heightPoint N h i q) (succ j)) (succ j) Z
    (zero * neighborCharge x.mark y.mark b (succ j)) ≐ _
  ipra_rw [height_point_at N h i q j hj,zero_mul] using [subst_monomialPrice]
  ipra_cases (eq_or_ne h j) as [eq,ne] with [hi]
  · ipra_rw [eqb_of_eq eq,one_mul,one_mul,eq] using [subst_monomialPrice,subst_pointPowers,subst_sourceRowCost]
    ipra_rw [eq] at hi
    exact (point_price _ _ _ _ _ hi).eqTrans (congrMul (.eqRefl _) (add_zero _))
  ipra_rw [eqb_of_ne ne,zero_mul,zero_mul] using [subst_monomialPrice,subst_pointPowers]
  exact zero_price _ _ _ _

theorem source_row_sum (p F S m J N U M K A B E r s t h i b q : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hi : Γ ⊢[PRAAx] lt i (succ h)) :
    Γ ⊢[PRAAx] ap2 (sumF sourceHeightBody) N
      (sourceHeightData p F S m J N U M K A B E r s t (heightPoint N h i q) b zero) ≐
      q * sourceRowCost p F S m J N U M K A B E r s h i := by
  apply sum_point _ _ _ _ _ hh
  ipra_enter [hj] with [hi] using [subst_sourceHeightData,subst_heightPoint,subst_sourceRowCost]
  exact (source_height_body_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (source_row_cost_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hj)

#print axioms source_row_cost_at
#print axioms source_row_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
