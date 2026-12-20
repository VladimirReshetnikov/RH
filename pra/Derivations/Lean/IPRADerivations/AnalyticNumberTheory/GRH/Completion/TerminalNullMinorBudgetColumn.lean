import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetFees

/-! Account for every selected entry and determinant within one
site. Repeated labels are charged with multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open GaussianScalarDeterminant (scalarDet)
open GaussianPolynomialDeterminantTerms (cell)
open MinorSubst (weightProduct factorAt factorProduct)
open GaussianRationalFiniteProduct (product_canonical)

variable {M : PRAModel} {x : M.V}

def columnData (p G C t W s v : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  priced p (scalarDet (cell G s (sndT v)) (sndT v)) (cell t s (sndT v)) ∈ Ω ∧
  ∀ i : PTm 1, lt i (sndT v) ∈ Ω →
    priced p (cell (entry C s) (sndT v) (entry (fstT v) i))
      (cell (entry W s) (sndT v) (entry (fstT v) i)) ∈ Ω

theorem column_price (p G C t W s v : PTm 1)
    (hp : prime p ∈ theory M x) (h : columnData p G C t W s v (theory M x)) :
    priced p (factorAt G C s v) (cell t s (sndT v) + boxCharge (entry W s) v) ∈ theory M x := by
  have w : priced p (weightProduct (entry C s) v) (boxCharge (entry W s) v) ∈ theory M x := by
    unfold weightProduct boxCharge
    refine product_in_model MinorSubst.weightBody MinorSubst.weightBody p (sndT v) (pairT (entry C s) v)
      (pairT (entry W s) v) hp ?_
    intro i hi
    exact of_derivation (ipra_uses [h.2 i hi]) (priced_congr (MinorSubst.weight_at (entry C s) v i)
      (MinorSubst.weight_at (entry W s) v i) Prf.hyp0)
  unfold factorAt
  exact of_derivation (ipra_uses [hp, h.1, w]) (priced_mul Prf.hyp0
    (product_canonical MinorSubst.weightBody (sndT v) (pairT (entry C s) v)) Prf.hyp1 Prf.hyp2)

theorem site_price (p G C t W s V r : PTm 1)
    (hp : prime p ∈ theory M x)
    (h : ∀ j : PTm 1, lt j r ∈ theory M x → columnData p G C t W s (entry V j) (theory M x)) :
    priced p (factorProduct G C (MinorSource.repeatSite s r) V r)
      (localSum detBody (entry t s) V r + localSum chargeBody (entry W s) V r) ∈ theory M x := by
  unfold factorProduct localSum
  refine split_in_model MinorSubst.factorBody detBody chargeBody p r
    (MinorSubst.actionData zero zero G C zero (MinorSource.repeatSite s r) V)
    (pairT (entry t s) V) (pairT (entry W s) V) hp ?_
  intro j hj
  exact of_derivation (ipra_uses [hj, column_price p G C t W s _ hp (h j hj)]) (priced_congr (Blend.repeated_factor G C s V r j Prf.hyp0)
    (congrAdd (determinant_at (entry t s) V j) (charge_at (entry W s) V j)) Prf.hyp1)

#print axioms column_price
#print axioms site_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
