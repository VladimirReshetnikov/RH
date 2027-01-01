import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryPivots

/-! # Real class sums and agreement on auxiliary pivots

The masked coefficient sum is an embedded rational for any class
label, including labels outside the range of the lift. Auxiliary pivots
use the same label and zero translation on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 75000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (tailResidues_agree tailResidues_pad)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianScalarColumnSelection (cell_congr)
open OrdinaryInvolutionQueryRule (Request)
open PrincipalSlots (groupSize groupRow liftBody markedWeight markedParameter)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (embed_congr)
open RationalProjectedEnergy.Regular (coefficientMask_sum)

theorem classSum_real {Γ : List (Fm PTm 1)} (u : ColumnChoices) (b k h j : PTm 1) :
    Γ ⊢[PRAAx] point (u.classSum b k h j) ≐ u.classSum b k h j := by
  let x : PTm 1 := var 0
  let F := liftBody b x h b (groupRow x (entry (u.translations k) j))
  have e := coefficientMask_sum (Γ := Γ) markedWeight F (groupSize x)
    (inst1 markedParameter x) (entry u.classes j) (var 0 : PTm 1)
  simp only [inst1_var] at e
  exact (point_congr e).eqTrans ((point_embed _).eqTrans e.eqSymm)

theorem pivot_sum_eq {M : PRAModel} {z : M.V} (u v : ColumnChoices) (q : Request)
    (b A B k m r K h j : PTm 1) (hx : dominatesAt M z (var 0))
    (hh : lt h (rowCount b (var 0)) ∈ theory M z) (hj : lt j k ∈ theory M z)
    (hK : lt j K ∈ theory M z) (ha : le r j ∈ theory M z) :
    ((u.pivots q b A B k m r).classSum b K h j ≐
      (v.pivots q b A B k m r).classSum b K h j) ∈ theory M z := by
  let y := fun t : ColumnChoices => t.pivots q b A B k m r
  let a := entry (y u).classes j
  have read (t : ColumnChoices) := classMask_projected_at ((y t).translations K) a hx hh
    ((y t).translation_lt hx hK)
  ipra_derive [e := read u,f := read v,hj,hK,ha]
  have pad (t : ColumnChoices) :=
    (tailResidues_agree (y t).shifts zero (groupSize (var 0)) hj hK).eqTrans
      (tailResidues_pad t.shifts r k (groupSize (var 0)) j hj ha)
  refine e.eqTrans (Prf.eqTrans ?_ f.eqSymm)
  exact embed_congr (multiply_congr (.eqRefl _)
    (cell_congr (.eqRefl _) ((pad u).eqTrans (pad v).eqSymm) (.eqRefl _)))

#print axioms classSum_real
#print axioms pivot_sum_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
