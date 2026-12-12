import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelWeights
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Transfer the sampled constant in the initial window to the exact
root-sum value at one. The continued model uses the exact constant. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelReference

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (inverse_bound lower)
open GaussianRationalReciprocal (qone)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalReciprocal (bound_congr bounded_product reciprocal)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticDivision (qmul_congr)
open ModelGermPole (reciprocal_congr)
open ReferenceModelAlgebra (continued logMean referenceValue)
open TubeMarksNodes (factorsApart)
open WeightedContourNode (chartModel)
open WeightedContourTables (chartOne chartPoint)
open ZeroFreeModelAlgebra (zeroFreeModel zero_free_eq_reference)
open ZeroFreeModelWeights (reducedList reduced_list_from)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def anchor (f r0 Ru Rt : PTm n) : PTm n :=
  logMean f (rootSum Ru (length Ru) (chartOne r0)) (rootSum Rt (length Rt) (chartOne r0))

def continuedModel (K rb f r0 Ru Rt z : PTm n) : PTm n :=
  zeroFreeModel K rb (anchor f r0 Ru Rt) r0 Ru (reducedList (qnegative (reciprocal f)) r0 Ru)
    Rt (reducedList (reciprocal f) r0 Rt) z

ipra_subst anchor [LeanProofs.IPRA.Foundations.SequenceComposition.subst_length]
ipra_subst continuedModel

private theorem difference (P G a b v : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub P (qmul (qsub G a) v)) (qsub P (qmul (qsub G b) v)) ≐
      qmul (qsub a b) v := by
  ipra_gauss_eq

theorem anchor_difference (K rb κ κ₀ f r0 Ru Rt z : PTm n) :
    Γ ⊢[PRAAx] qsub (chartModel K rb κ f r0 Ru Rt z) (chartModel K rb κ₀ f r0 Ru Rt z) ≐
      qmul (qsub κ κ₀) (reciprocal (qsub z (chartOne r0))) := by
  have gap : Γ ⊢[PRAAx] qsub (chartPoint r0 z) qone ≐ qsub z (chartOne r0) := by
    ipra_gauss_eq using [chartPoint,chartOne]
  exact (difference _ _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (reciprocal_congr gap))

/-- On the initial right disk, the cost of replacing the sampled constant
by the exact anchor is its error times the reciprocal distance to one. -/
theorem distance_to_continued (K rb κ f r0 Ru Rt z e F e₀ F₀ A B : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hB : Γ ⊢[PRAAx] le one B)
    (sample : Γ ⊢[PRAAx] distanceBounded κ (anchor f r0 Ru Rt) A B)
    (farU : Γ ⊢[PRAAx] factorsApart Ru z e F)
    (farU₁ : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT : Γ ⊢[PRAAx] factorsApart Rt z e F)
    (farT₁ : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub z r0) e₀ F₀)
    (far1 : Γ ⊢[PRAAx] lower (qsub z (chartOne r0)) e F) :
    Γ ⊢[PRAAx] distanceBounded (chartModel K rb κ f r0 Ru Rt z)
      (continuedModel K rb f r0 Ru Rt z) (A*F) (B*e) := by
  have exactAnchor : Γ ⊢[PRAAx] chartModel K rb (anchor f r0 Ru Rt) f r0 Ru Rt z ≐
      continuedModel K rb f r0 Ru Rt z :=
    zero_free_eq_reference K rb (anchor f r0 Ru Rt) f r0
      Ru (reducedList (qnegative (reciprocal f)) r0 Ru) Rt (reducedList (reciprocal f) r0 Rt)
      z e F e₀ F₀ he hF he₀ hF₀ (.eqRefl _)
      (reduced_list_from _ _ _) (reduced_list_from _ _ _)
      farU farU₁ farT farT₁ far0 far1
  have delta : Γ ⊢[PRAAx] qsub (chartModel K rb κ f r0 Ru Rt z) (continuedModel K rb f r0 Ru Rt z) ≐
      qmul (qsub κ (anchor f r0 Ru Rt)) (reciprocal (qsub z (chartOne r0))) :=
    (GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _) exactAnchor.eqSymm).eqTrans
    (anchor_difference K rb κ (anchor f r0 Ru Rt) f r0 Ru Rt z)
  have inverse := inverse_bound _ e F he hF far1
  unfold distanceBounded at sample ⊢
  exact bound_congr delta.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ A B F e hB he sample inverse)

#print axioms distance_to_continued

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelReference
