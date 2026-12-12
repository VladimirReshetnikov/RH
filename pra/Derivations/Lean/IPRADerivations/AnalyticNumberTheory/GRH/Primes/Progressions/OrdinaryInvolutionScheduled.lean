import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTraverse

/-! Price the terminal observation on the original frame. Inserting
that allowance in the Taylor schedule preserves both the guards for
the real mesh and the two terminal caps. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 5400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Path

open_ipra
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule (Request)
open PoleSumChart (polarCap)
open RHContourAnchorClearance (separation)
open RHContourAnchorPayment (padding)
open RHContourCorrectionPrefix (cap)
open RHContourRealEndValue (allowance)
open RHContourRealPath (scale)

variable {Γ : List (Fm PTm 1)} (N y W h t F j L₀ D₀ Gn : PTm 1)

def scheduled :=
  let b := (basis N y zero).base
  prepared N y W (h*succ Gn) t F j L₀ (regularCap b D₀ Gn) b.frame.r.cap

private theorem changeStage (p b : Request) (t : PTm 1) (hN : p.N = b.N) (hy : p.y = b.y) :
    padding modulus p.d p.w.J+t = padding modulus b.d b.w.J+t := by
  have frame := b.sameFrame p hN hy
  rw [frame.1,frame.2.2.2]

private theorem stages (s : Parameters) :
    let b := (basis N y zero).base
    s.stage N y = padding modulus b.d b.w.J+s.t :=
  changeStage (basis N y s.A).base (basis N y zero).base s.t rfl rfl

private theorem costs (b r : Request) (C M : PTm 1) (hN : r.N = b.N) (hy : r.y = b.y) :
    Γ ⊢[PRAAx] le (allowance F M (regularCap r D₀ Gn) r.frame.r.cap C)
      (allowance F M (regularCap b D₀ Gn) b.frame.r.cap C) := by
  have frame : r.frame = b.frame := by unfold Request.frame; rw [hN,hy]
  unfold regularCap
  rw [frame,(b.sameFrame r hN hy).1]
  exact le_refl _

theorem test (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let a := basis N y zero
    let b := a.base
    let C := cap j a.U a.V
    let D := h*succ Gn
    let s := scheduled N y W h t F j L₀ D₀ Gn
    (Γ ⊢[PRAAx] guards b C W h (padding modulus b.d b.w.J+t) F D₀ Gn) →
    (Γ ⊢[PRAAx] le one D ⋏ le (num 128) (b.w.E*D) ⋏
      le (one*num 128*(two*F)) (scale W b.w.E D)) →
    (Γ ⊢[PRAAx] s.integers N y j) →
    (Γ ⊢[PRAAx] s.test N y (s.germ N y j)) := by
  intro a b C D s prior geometry bounds
  let U := regularCap b D₀ Gn
  let V := b.frame.r.cap
  let B := preparedBound N y W D t F j L₀ U V
  let r := s.actual N y
  let M := a.modelWeight F
  let u := s.stage N y
  let m := s.precision N y
  let P := s.level N y
  let I := s.boundary N y j
  let AR := polarCap (r.realRegular u m) (r.realTwisted u m) F M
  let rest := le j (r.initialLevel W D s.c P) ⋏ le L₀ P
  have actual : Γ ⊢[PRAAx] guards r C W h u F D₀ Gn := by
    rw [transport b C r rfl rfl,show u = _ from stages N y s]
    exact prior
  unfold guards at prior
  ipra_rcases prior as ⟨hw,_,_,_,_,_,_,_,_,_,_,hf,_⟩
  ipra_rcases geometry as ⟨hd,room,wide⟩
  have hκ := (real_centre N y s.A s.W s.D s.c s.t s.F s.P₀ hN).andE₁
  exact traverse r W h s.c P u m I C B F M (num 3*F) AR D₀ Gn s.A rest hN rfl
    (barrier (Γ := Γ)).andE₁ hκ actual (costs F D₀ Gn b r C M rfl rfl) (s.clocks N y)
    (prepared_opening N y W D t F j L₀ U V hN hw hd room hf wide bounds)

#print axioms test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Path
