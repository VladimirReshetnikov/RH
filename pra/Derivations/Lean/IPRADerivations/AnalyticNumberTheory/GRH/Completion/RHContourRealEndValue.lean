import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelCentre

/-! At the left endpoint the path is separated from one again.
Use the root sums themselves to bound the continued model. This
bound is independent of the lengths of the two Taylor root lists. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealEndValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalLowerBounds (inverse_bound lower)
open GaussianRationalMetric (bounded qnegative qsub)
open GaussianRationalReciprocal (bound_congr qone reciprocal)
open GaussianRationalRootLogDerivative (rootSum)
open ModelGermPole (reciprocal_congr)
open PoleSumChart (polarApart)
open ReferenceModelAlgebra (continued logMean referenceValue)
open RHContourRealModelReference (anchor continuedModel)
open TubeMarksNodes (factorsApart)
open WeightedContourNode (chartModel)
open WeightedContourTables (chartOne chartPoint chartPole)
open ZeroFreeModelAlgebra (zero_free_eq_reference)
open ZeroFreeModelChart (zeroFreeBounds)
open ZeroFreeModelWeights (reducedList reduced_list_from)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (F M U V : PTm n) := M*F + ((V+U+one)*F+M)*F

private theorem quotient (K b κ f u v z F M U V : PTm n)
    (hK : Γ ⊢[PRAAx] bounded K M one) (hκ : Γ ⊢[PRAAx] bounded κ M one)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (hu : Γ ⊢[PRAAx] bounded u U one) (hv : Γ ⊢[PRAAx] bounded v V one)
    (hb : Γ ⊢[PRAAx] bounded (reciprocal (qsub z b)) F one)
    (hz : Γ ⊢[PRAAx] bounded (reciprocal z) F one)
    (h1 : Γ ⊢[PRAAx] bounded (reciprocal (qsub z qone)) F one) :
    Γ ⊢[PRAAx] bounded (referenceValue K b κ f u v z) (cost F M U V) one := by
  ipra_bound_arith with [hK,hκ,hf,hu,hv,hb,hz,h1] using [referenceValue,continued,logMean,cost]

theorem model (K rb f r R S z F M U V : PTm n)
    (hF : Γ ⊢[PRAAx] le one F)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (far : Γ ⊢[PRAAx] polarApart rb r R S z one F)
    (h1 : Γ ⊢[PRAAx] lower (qsub z (chartOne r)) one F)
    (hR : Γ ⊢[PRAAx] factorsApart R (chartOne r) one F)
    (hS : Γ ⊢[PRAAx] factorsApart S (chartOne r) one F)
    (fixed : Γ ⊢[PRAAx] zeroFreeBounds K (anchor f r R S)
      R (reducedList (qnegative (reciprocal f)) r R) S (reducedList (reciprocal f) r S) M)
    (hu : Γ ⊢[PRAAx] bounded (rootSum R (length R) z) U one)
    (hv : Γ ⊢[PRAAx] bounded (rootSum S (length S) z) V one) :
    Γ ⊢[PRAAx] bounded (continuedModel K rb f r R S z) (cost F M U V) one := by
  unfold polarApart at far
  ipra_rcases far as ⟨hs,hr,hb,hz⟩
  have eq : Γ ⊢[PRAAx] chartModel K rb (anchor f r R S) f r R S z ≐
      continuedModel K rb f r R S z :=
    zero_free_eq_reference _ _ _ _ _ _ _ _ _ _ one F one F (le_refl _) hF (le_refl _) hF
      (.eqRefl _) (reduced_list_from _ _ _) (reduced_list_from _ _ _) hr hR hs hS hz h1
  have inv (a b : PTm n) (h : Γ ⊢[PRAAx] lower a one F) (e : Γ ⊢[PRAAx] a ≐ b) :
      Γ ⊢[PRAAx] bounded (reciprocal b) F one :=
    bound_congr (reciprocal_congr e) (.eqRefl _) (.eqRefl _) (inverse_bound _ _ _ (le_refl _) hF h)
  unfold zeroFreeBounds at fixed
  ipra_rcases fixed as ⟨_,_,hK,hκ⟩
  refine bound_congr eq (.eqRefl _) (.eqRefl _) (quotient K (chartPole r rb) _ _ _ _
    (chartPoint r z) _ _ _ _ hK hκ hf hu hv (inv _ _ hb ?_) (inv _ _ hz (.eqRefl _)) (inv _ _ h1 ?_))
  · ipra_gauss_eq using [chartPoint,chartPole]
  · ipra_gauss_eq using [chartPoint,chartOne]

#print axioms model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealEndValue
