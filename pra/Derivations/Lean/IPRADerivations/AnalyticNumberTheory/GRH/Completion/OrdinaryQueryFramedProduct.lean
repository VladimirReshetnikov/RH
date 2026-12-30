import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectedProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalNormalizedProduct

/-! # Using a real Gram presentation for the projected determinant

The real test supplies short and auxiliary columns for the projected
determinant and a bound on the extra rational factor. Neither this
basis nor its metric needs to occur in the local comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded subst_bounded)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open RationalDeterminantGramMatrix (gram_matrix_nonzero)
open RHEndpointUnit (cutoff)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalGaussianEmbedding (embed embed_equal normalized_product_bound)
open RationalGramDiagonal (certified_bounded certified_nonzero)
open RationalPrimeValuation (nonzero nonzero_iff_of_rationalEq nonzero_multiply)

theorem NormPair.bounded_of_columns {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)
    (weights : PTm 2) (L Y p : PTm 1)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension)
    (hr : Γ ⊢[PRAAx] le w.rank w.dimension)
    (hb : Γ ⊢[PRAAx] le one (shortCapDen q)) (hf : Γ ⊢[PRAAx] le one (auxiliaryDen q))
    (h : Γ ⊢[PRAAx] w.frameBounds q weights L Y p
      (shortNum q) (shortDen q) (auxiliaryNum q) (auxiliaryDen q)) :
    Γ ⊢[PRAAx] nonzero w.gram ⋏ bounded (embed w.gram)
      (frameNum q w.rank w.dimension w.degree) (frameDen q w.rank w.dimension w.degree) := by
  dsimp only [NormPair.frameBounds] at h
  ipra_rcases h as ⟨pos,hl,hy,eq,short,aux⟩
  have nz := gram_matrix_nonzero (certified_nonzero weights L (w.degree*w.dimension) p pos hl) hy
  refine .andI ((nonzero_iff_of_rationalEq eq).iffMpr nz) ?_
  have split : Γ ⊢[PRAAx] w.degree*w.dimension ≐
      w.degree*w.rank+w.degree*monus w.dimension w.rank :=
    (congrMul (.eqRefl w.degree) (eq_add_of_le hr)).eqTrans (by ipra_ring)
  have sub := (congrMonus split (.eqRefl (w.degree*w.rank))).eqTrans (add_monus' _ _)
  unfold frameNum frameDen
  ipra_rw [embed_equal _ _ eq,← sub] using [subst_bounded]
  exact certified_bounded weights L Y (w.degree*w.dimension) (w.degree*w.rank) p
    (shortCapNum q) (shortCapDen q) (auxiliaryNum q) (auxiliaryDen q)
    (Common.one_le_mul _ _ he hv) (mul_le_mul_left w.degree hr) hb hf short aux

variable {Γ : List (Fm PTm 1)} (a : MarkedTest) (q : Request) (r v e M y : PTm 1)

def MarkedTest.realFrame (weights : PTm 2) (L Y p : PTm 1) :=
  let w := clearingPair q r v e (a.det q) y
  nonzero y ⋏ bounded (embed (divide y (chosenLift q v e))) one one ⋏
    w.frameBounds q weights L Y p (shortNum q) (shortDen q) (auxiliaryNum q) (auxiliaryDen q)

theorem MarkedTest.product_of_frame (weights : PTm 2) (L Y p : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one e) (hv : Γ ⊢[PRAAx] le one v) (hr : Γ ⊢[PRAAx] le r v)
    (frame : Γ ⊢[PRAAx] a.realFrame q r v e y weights L Y p) :
    let Q := multiply (a.det q) y
    Γ ⊢[PRAAx] nonzero Q ⋏ shortProductBound q r v e Q := by
  intro Q
  let w := clearingPair q r v e (a.det q) y
  have hb := (short_column_rate q w hN guard he hv).andE₁.andE₂
  have hf := (auxiliary_sample_ratio (Γ := Γ) q).andE₁.andE₂
  have hden : Γ ⊢[PRAAx] le one (frameDen q r v e) :=
    Common.one_le_mul _ _ (pw_one_le hb _) (pw_one_le hf _)
  have gram := w.bounded_of_columns q weights L Y p he hv hr hb hf frame.andE₂.andE₂
  exact .andI (nonzero_multiply gram.andE₁ frame.andE₁)
    (normalized_product_bound hden gram.andE₂ frame.andE₂.andE₁)

def framedProductInputs (u : PTm 1) : Prop :=
  let s := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (t : D.V), Generated D t → dominates D t →
    ∃ (b : MarkedTest) (r v e M y : PTm 1) (weights : PTm 2) (L Y p : PTm 1),
      comparisonRanks s r v e M (theory D t) ∧
      b.realFrame s r v e y weights L Y p ∈ theory D t ∧
      (nonzero (multiply (b.det s) y) ∈ theory D t → b.localTests s r v e M y (theory D t))

theorem projected_of_framed (u : PTm 1) (h : framedProductInputs u) : projectedProductInputs u := by
  intro D t gen dom
  let s := (ordinary u).actual cutoff u
  obtain ⟨b,r,v,e,m,z,weights,L,Y,p,ranks,frame,tests⟩ := h D t gen dom
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) s.N := le_add_left _ _
  have guard : s.supplyGuard s.tailOrder ∈ theory D t := dom.ordinary_supply u
  refine ⟨b,r,v,e,m,z,ranks,?_⟩
  obtain ⟨hr,rv,_,he,_⟩ := ranks
  have hprod : (nonzero (multiply (b.det s) z) ⋏
      shortProductBound s r v e (multiply (b.det s) z)) ∈ theory D t := by
    ipra_derive [guard,he,hr,rv,frame]
    exact b.product_of_frame s r v e z weights L Y p hN guard he (le_trans hr rv) rv frame
  obtain ⟨nz,cap⟩ := mem_and_iff.mp hprod
  exact ⟨nz,cap,tests nz⟩

theorem rh_of_framed_products_at_cutoff (h : framedProductInputs cutoff) : RHDerivable :=
  rh_of_projected_products_at_cutoff (projected_of_framed cutoff h)

#print axioms NormPair.bounded_of_columns
#print axioms MarkedTest.product_of_frame
#print axioms projected_of_framed
#print axioms rh_of_framed_products_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
