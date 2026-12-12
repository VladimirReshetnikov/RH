import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealPrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelWeights

/-! Pay the corrected real model using static scalar bounds and a fixed
clearance at one. The cap on the complete pole sums may grow with the
initial precision. The bound on the reduced weights does not. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Data

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightLinks (natural_reciprocal_bound)
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit bounded_radius_mono_same)
open GaussianRationalMetric (bounded qnegative)
open GaussianRationalReciprocal (reciprocal bounded_negative)
open GeneratedExponentTables (count)
open KappaLinkBound (kappaCap)
open OrdinaryInvolutionLogEulerRows (modulus)
open PoleSumChart (polarCap)
open PrimeRemainderCenterName (source)
open RHContourAnchorClearance (separation at_one)
open RHContourAnchorPayment (padding)
open RHContourMellinModel (normalizer)
open RHContourRealCap (size modelClock initialClock)
open RHContourRealCentre (direction direction_bound)
open RHContourRealModelReference (anchor)
open RHContourRealPath (scale scale_positive)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)
open ZeroFreeModelChart (zeroFreeBounds)
open ZeroFreeModelWeights (reducedList reduced_list_from reduced_weights_bounded)

variable {Γ : List (Fm PTm 1)}

private theorem weights (q d J k F K U M : PTm 1)
    (hK : Γ ⊢[PRAAx] bounded K U one)
    (src : Γ ⊢[PRAAx] source q d)
    (late : Γ ⊢[PRAAx] le (padding q d J) k)
    (hF : Γ ⊢[PRAAx] le one F)
    (hu : Γ ⊢[PRAAx] le (one+U+kappaCap q d J+F) M) :
    let r := chartOrigin J
    let f := normalizer q
    let g := reciprocal f
    let R := RHContourMellinModel.regular q J k (unit k)
    let S := twistedRoots q d J k
    (Γ ⊢[PRAAx] factorsApart R (chartOne r) one F) →
    (Γ ⊢[PRAAx] factorsApart S (chartOne r) one F) →
    (Γ ⊢[PRAAx] zeroFreeBounds K (anchor f r R S)
      R (reducedList (qnegative g) r R) S (reducedList g r S) M) := by
  intro r f g R S hR hS
  have hg : Γ ⊢[PRAAx] bounded g one one := natural_reciprocal_bound (count q)
  have hm : Γ ⊢[PRAAx] le (one*F) (M*one) := by ipra_le! with [hu]
  have bound := RHContourRealAnchor.bound q d J k src (by ipra_le! with [late] using [padding])
  exact .andI (reduced_weights_bounded _ S g r _ _ _ _ _ (le_refl _) hF (le_refl _)
    (reduced_list_from _ _ _) hg hS hm)
    (.andI (reduced_weights_bounded _ R (qnegative g) r _ _ _ _ _ (le_refl _) hF (le_refl _)
      (reduced_list_from _ _ _) (bounded_negative _ _ _ (le_refl _) hg) hR hm)
      (.andI (bounded_radius_mono_same (le_refl _) (by ipra_le! with [hu]) hK)
        (bounded_radius_mono_same (le_refl _) (by ipra_le! with [hu]) bound)))

variable (a : Data)

def modelWeight (F : PTm 1) := one+a.U+kappaCap modulus a.base.d a.base.w.J+F

theorem guards (W D t F A L₀ κ : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) a.N) (hU : Γ ⊢[PRAAx] bounded a.K a.U one)
    (hw : Γ ⊢[PRAAx] le one W) (hd : Γ ⊢[PRAAx] le one D)
    (ht : Γ ⊢[PRAAx] le (padding modulus a.base.d a.base.w.J) t)
    (hf : Γ ⊢[PRAAx] le (separation modulus a.base.d a.base.w.J) F)
    (wide : Γ ⊢[PRAAx] le (one*num 128*(two*F)) (scale W a.base.w.E D)) :
    let M := a.modelWeight F
    let c := a.cap W D t F M A L₀
    let B := a.modelBound W D t F M A L₀
    let P₀ := a.reserve W D t F M A L₀
    let r := a.request W D c t F P₀ κ
    let P := a.level W D c t F P₀
    let m := r.precision W D c P F a.U a.V one
    let p := r.initialDigits W D c P
    let r₀ := chartOrigin r.w.J
    let R := r.realRegular t m
    let S := r.realTwisted t m
    Γ ⊢[PRAAx] le L₀ P ⋏ le (RHContourCorrectionProgram.floor A) P ⋏
      le (initialClock R S F M B) p ⋏
      factorsApart R (chartOne r₀) one F ⋏ factorsApart S (chartOne r₀) one F ⋏
      RHContourCorrectionModel.guards a.K (normalizer modulus) r₀ R S
        (direction W r.w.E D) F M (scale W r.w.E D) (num 3*F) (polarCap R S F M) B P := by
  intro M c B P₀ r P m p r₀ R S
  have hF : Γ ⊢[PRAAx] le one F := le_trans
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))) hf
  have hM : Γ ⊢[PRAAx] le one M :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  ipra_rcases a.prices W D t F M A L₀ κ hN hF hM as ⟨extra,fee,cap,paid,early⟩
  obtain ⟨j,_,E,d⟩ := a.base.sameFrame r rfl rfl
  have hu : Γ ⊢[PRAAx] le (one+a.U+kappaCap modulus r.d r.w.J+F) M := by
    rw [d,j]
    exact le_refl _
  rw [← d,← j] at ht hf
  rw [← E] at wide
  have hE : Γ ⊢[PRAAx] le one r.w.E := (r.rule.geometry r.N r.y hN).andE₁
  have late : Γ ⊢[PRAAx] le (padding modulus r.d r.w.J) (r.realStage t m) :=
    le_trans ht (le_add_right _ _)
  have src := r.selected hN
  have far := at_one modulus r.d r.w.J (r.realStage t m) F src late hf
  have bounds := weights modulus r.d r.w.J (r.realStage t m) F a.K a.U M hU src late hF hu far.andE₁ far.andE₂
  exact .andI extra (.andI fee (.andI early (.andI far.andE₁ (.andI far.andE₂
    (.andI hF (.andI (scale_positive _ _ _ hw hE hd) (.andI hM (.andI bounds
      (.andI (direction_bound _ _ _ hw hE hd) (.andI wide (.andI (le_refl _)
        (.andI (le_refl _) (.andI cap paid)))))))))))))

#print axioms guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Data
