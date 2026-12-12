import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionBoundedCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourUpperAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTailAgreement

/-! Fix the barrier coefficient at four and fill in the centre
by moving the projected finite Taylor anchor up half a precision
unit. The shift leaves room for the one-sided centre comparison on
the tail, even when the real window exceeds the anchor accuracy. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianRationalMetric (bounded distanceBounded)
open KappaLinkBound (kappaCap)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryChoice (frame)
open OrdinaryInvolutionQueryRule (Request)
open RHContourAnchorPayment (padding)
open RHContourTailMargin (tailCoefficient)
open RHContourUpperAnchor (upper)
open RationalGaussianEmbedding (axis)

variable {Γ : List (Fm PTm 1)} (N y A : PTm 1)

def basis : Data :=
  let a := frame N y tailCoefficient zero
  ⟨N,y,tailCoefficient,num 4,kappaCap modulus a.d a.w.J+one,A⟩

theorem barrier :
    Γ ⊢[PRAAx] axis (tailCoefficient : PTm 1) ⋏ bounded tailCoefficient (num 4) one :=
  .andI (actual_positive_fraction _ _ (le_refl _)).andE₁ (radius_bounded _ _ (le_refl _))

namespace Data

variable (a : Data) (W D c t F P₀ : PTm 1)

def centre :=
  let P := a.level W D c t F P₀
  upper (a.base.initialAnchor W D c P t F a.U a.V one) (a.base.precision W D c P F a.U a.V one)

def actual := a.request W D c t F P₀ (a.centre W D c t F P₀)

theorem certificate (hN : Γ ⊢[PRAAx] le (num 100) a.N)
    (ht : Γ ⊢[PRAAx] le (padding modulus a.base.d a.base.w.J) t) :
    let r := a.actual W D c t F P₀
    let P := a.level W D c t F P₀
    let m := r.precision W D c P F a.U a.V one
    Γ ⊢[PRAAx] axis r.κ ⋏ bounded r.κ (kappaCap modulus a.base.d a.base.w.J+one) one ⋏
      distanceBounded r.κ (r.initialAnchor W D c P t F a.U a.V one) one (unit m) := by
  intro r P m
  have eq := a.base.sameAnchor W D c P t F a.U a.V one r rfl rfl
  have digits : m = a.base.precision W D c P F a.U a.V one :=
    (a.base.sameSchedule W D c P t F a.U a.V one r rfl rfl).2.2
  rw [eq,digits]
  exact RHContourUpperAnchor.paid modulus a.base.d a.base.w.J t _ (a.base.selected hN) ht

end Data

variable (W D c t F P₀ : PTm 1)

theorem real_centre (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let a := basis N y A
    let u := padding modulus a.base.d a.base.w.J + t
    let r := a.actual W D c u F P₀
    let P := a.level W D c u F P₀
    let m := r.precision W D c P F a.U a.V one
    Γ ⊢[PRAAx] axis r.κ ⋏ bounded r.κ a.V one ⋏
      distanceBounded r.κ (r.initialAnchor W D c P u F a.U a.V one) one (unit m) := by
  intro a u r P m
  have eq := (frame N y tailCoefficient zero).sameFrame a.base rfl rfl
  have cap : kappaCap modulus a.base.d a.base.w.J+one = a.V := by
    rw [eq.2.2.2,eq.1]
    rfl
  have cert := a.certificate W D c u F P₀ hN (le_add_right _ _)
  rw [cap] at cert
  exact cert

#print axioms barrier
#print axioms Data.certificate
#print axioms real_centre

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
