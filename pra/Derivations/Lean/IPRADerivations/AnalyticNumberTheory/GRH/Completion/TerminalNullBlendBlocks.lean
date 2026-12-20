import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendNonzero
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! Reduce nonvanishing at a site to the determinant and the selected label weights in each block. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteProduct (product_canonical)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open GaussianScalarDeterminant (scalarDet)

export LeanProofs.IPRA.Analysis.GaussianRealProducts (product_in_model)

variable {M : PRAModel} {x : M.V}

def block (G C s V : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  realNonzero (scalarDet (GaussianPolynomialDeterminantTerms.cell G s (sndT V)) (sndT V)) ∈ Ω ∧
  ∀ i : PTm 1, lt i (sndT V) ∈ Ω →
    realNonzero (GaussianPolynomialDeterminantTerms.cell (entry C s) (sndT V) (entry (fstT V) i)) ∈ Ω

theorem block_product (G C s V : PTm 1)
    (h : block G C s V (theory M x)) :
    realNonzero (MinorSubst.factorAt G C s V) ∈ theory M x := by
  have w : realNonzero (MinorSubst.weightProduct (entry C s) V) ∈ theory M x := by
    refine product_in_model _ _ _ ?_
    intro i hi
    exact of_derivation (ipra_uses [h.2 i hi]) (realNonzero_congr (MinorSubst.weight_at _ _ _) Prf.hyp0)
  exact of_derivation (ipra_uses [h.1, w]) (realNonzero_mul (product_canonical _ _ _) Prf.hyp0 Prf.hyp1)

theorem site_product (G C S V r : PTm 1)
    (h : ∀ j : PTm 1, lt j r ∈ theory M x →
      block G C (entry S j) (entry V j) (theory M x)) :
    realNonzero (MinorSubst.factorProduct G C S V r) ∈ theory M x := by
  refine product_in_model _ _ _ ?_
  intro j hj
  exact of_derivation (ipra_uses [block_product _ _ _ _ (h j hj)]) (realNonzero_congr
    (MinorSubst.factor_body_at zero zero G C zero S V j) Prf.hyp0)

#print axioms block_product
#print axioms site_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
