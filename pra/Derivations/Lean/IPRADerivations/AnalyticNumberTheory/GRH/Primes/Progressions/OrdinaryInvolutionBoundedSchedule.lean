import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionBounded
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialAnchor

/-! Choose the real precision and the two query clocks in order.
The extra precision P₀ is available for the finite prefix. Neither
the level nor this allowance needs the eventual anchor value. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Data

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (bounded)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule (Request)

variable {Γ : List (Fm PTm 1)} (a : Data) (W D c t F P₀ : PTm 1)

def level :=
  a.base.l + a.base.finalFloor W D c + a.base.precisionFloor t F a.U a.V one + P₀

variable (κ : PTm 1)

def start :=
  let P := a.level W D c t F P₀
  a.query κ a.extra (a.clock + a.base.kernelFloor W D c P)

def request :=
  (a.start W D c t F P₀ κ).withInitial W D c (a.level W D c t F P₀) t F a.U a.V one

theorem floors (e p : PTm 1) :
    let r := a.query κ e p
    let P := a.level W D c t F P₀
    Γ ⊢[PRAAx] le r.l P ⋏ le (r.finalFloor W D c) P ⋏
      le (r.precisionFloor t F a.U a.V one) P ⋏ le P₀ P := by
  intro r P
  have frame := a.base.sameFrame r rfl rfl
  have sched := a.base.sameSchedule W D c P t F a.U a.V one r rfl rfl
  have len : r.l = a.base.l := a.base.retime_length κ e p
  rw [len,sched.2.1,Request.finalFloor,frame.2.2.1]
  unfold P level
  ipra_split!
  · exact le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  · exact le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  · exact le_trans (le_add_left _ _) (le_add_right _ _)
  · exact le_add_left _ _

theorem funds :
    let r := a.request W D c t F P₀ κ
    let P := a.level W D c t F P₀
    Γ ⊢[PRAAx] le a.extra r.extra ⋏ le a.clock r.p ⋏
      le (r.kernelFloor W D c P) r.p ⋏
      le (RHContourTailParameters.precision (r.initialLength W D c P)) r.p := by
  intro r P
  let s := a.start W D c t F P₀ κ
  ipra_rcases s.funded (Γ := Γ) W D c P t F a.U a.V one as ⟨he,hp,_,_,ht⟩
  obtain ⟨_,hC,hE,_⟩ := a.base.sameFrame r rfl rfl
  have same : r.kernelFloor W D c P = a.base.kernelFloor W D c P := by
    unfold Request.kernelFloor Request.duration
    rw [hC,hE]
  rw [same]
  exact .andI he (.andI (le_trans (le_add_right _ _) hp) (.andI (le_trans (le_add_left _ _) hp) ht))

theorem opening (hU : Γ ⊢[PRAAx] bounded a.K a.U one) (hV : Γ ⊢[PRAAx] bounded κ a.V one)
    (hN : Γ ⊢[PRAAx] le (num 100) a.N)
    (hw : Γ ⊢[PRAAx] le two W) (hd : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (num 128) (a.base.w.E*D)) :
    let r := a.request W D c t F P₀ κ
    let P := a.level W D c t F P₀
    let p := r.initialDigits W D c P
    let m := r.precision W D c P F a.U a.V one
    let B := RHContourInitialBudget.cost modulus r.d r.w.J a.U a.V one F
    Γ ⊢[PRAAx] r.initialTests W D c P t F m a.U a.V ⋏ le (B*unit (p+two)) (unit m) ⋏
      le (RHContourTailParameters.precision (r.initialLength W D c P)) r.p := by
  intro r P p m B
  let s := a.start W D c t F P₀ κ
  ipra_rcases a.floors (Γ := Γ) W D c t F P₀ κ s.extra s.p as ⟨hl,_,hf,_⟩
  have hE := (a.base.sameFrame s rfl rfl).2.2.1
  rw [← hE] at room
  exact s.choose W D c P t F a.U a.V one hU hV hN hw hd room hl hf

#print axioms floors
#print axioms funds
#print axioms opening

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Data
