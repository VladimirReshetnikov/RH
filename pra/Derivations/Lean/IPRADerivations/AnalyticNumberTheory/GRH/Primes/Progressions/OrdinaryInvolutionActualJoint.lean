import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionActualOpening
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTerminalValue

/-! Carry the actual opening to the terminal test by simultaneous
induction on the observation and determinant margin. The two root
sums are needed only after all margins have been established. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Parameters

open_ipra
open LeanProofs.IPRA.Analysis
open MarginStepInduction (marginAt allBelow)
open OrdinaryInvolutionQueryRule (Request)
open RationalGaussianEmbedding (axis)
open OrdinaryInvolutionQueryRule.Request (finalValue)
open RHContourRealEndValue (allowance)
open RHContourRealJointStep (rules)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {Γ : List (Fm PTm 1)} (s : Parameters) (N y j : PTm 1)

private theorem enlarge (G : PTm 3) (T P u v : PTm 1)
    (hu : Γ ⊢[PRAAx] le u v) (data : Γ ⊢[PRAAx] finalValue G T P u) :
    Γ ⊢[PRAAx] finalValue G T P v := by
  unfold finalValue at data ⊢
  ipra_rcases data as ⟨len,can,cap⟩
  exact .andI len (.andI can (by ipra_radius_mono cap))

theorem runWithMargin (r : Request) (W D c P t m I A B F M A0 AR U V Z : PTm 1) (det a b : PTm 2)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hP : Γ ⊢[PRAAx] le (r.finalFloor W D c) P) (hk : Γ ⊢[PRAAx] le (r.kernelFloor W D c P) r.p)
    (hw : Γ ⊢[PRAAx] le one W) (hd : Γ ⊢[PRAAx] le one D)
    (size : Γ ⊢[PRAAx] le (allowance F M U V A) Z)
    (margin : Γ ⊢[PRAAx] marginAt det a b zero (var 0)) :
    let G := r.correctedProgram W D c P t m I
    let T := r.duration W D
    let g := r.realGrid W D c P
    let h := r.longGrid (r.initialLength W D c P)
    (Γ ⊢[PRAAx] r.observed W D c P G zero (r.initialDigits W D c P)) →
    (Γ ⊢[PRAAx] r.correctedGuards W D c P t m I A B F M A0 AR) →
    (Γ ⊢[PRAAx] factorsApart (r.realRegular t m) (chartOne (chartOrigin r.w.J)) one F) →
    (Γ ⊢[PRAAx] factorsApart (r.realTwisted t m) (chartOne (chartOrigin r.w.J)) one F) →
    (Γ ⊢[PRAAx] rules g (r.majorant h) c G det a b T P (var 0)) →
    ((Γ ⊢[PRAAx] allBelow det a b T (var 0)) →
      (Γ ⊢[PRAAx] r.terminalData W D t m F U V)) →
    (Γ ⊢[PRAAx] r.terminalTest W D c P h G Z) := by
  intro G T g h base fixed hr hs step finish
  refine r.runAtCentre W D c P t m I Z det a b hN hK hκ hw hd hP hk base margin step ?_
  intro paid
  have last := r.terminal_value W D c P t m I A B F M A0 AR U V
    hN hw hd fixed hr hs (finish paid)
  exact enlarge G T P _ _ size last

theorem clocks :
    let r := s.actual N y
    let P := s.level N y
    Γ ⊢[PRAAx] le (r.finalFloor s.W s.D s.c) P ⋏ le (r.kernelFloor s.W s.D s.c P) r.p := by
  intro r P
  let d := basis N y s.A
  let t := s.stage N y
  let κ := d.centre s.W s.D s.c t s.F s.P₀
  have hE := (d.base.sameFrame r rfl rfl).2.2.1
  have same : r.finalFloor s.W s.D s.c = d.base.finalFloor s.W s.D s.c := by
    unfold Request.finalFloor
    rw [hE]
  rw [same]
  exact .andI (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
    (d.funds (Γ := Γ) s.W s.D s.c t s.F s.P₀ κ).andE₂.andE₂.andE₁

theorem joint (A B M A0 AR U V : PTm 1) (det a b : PTm 2)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hw : Γ ⊢[PRAAx] le one s.W) (hd : Γ ⊢[PRAAx] le one s.D)
    (size : Γ ⊢[PRAAx] le (allowance s.F M U V A) s.A)
    (margin : Γ ⊢[PRAAx] marginAt det a b zero (var 0)) :
    let r := s.actual N y
    let t := s.stage N y
    let P := s.level N y
    let m := s.precision N y
    let I := s.boundary N y j
    let G := s.germ N y j
    let T := r.duration s.W s.D
    let g := r.realGrid s.W s.D s.c P
    let h := r.longGrid (r.initialLength s.W s.D s.c P)
    (Γ ⊢[PRAAx] r.observed s.W s.D s.c P G zero (r.initialDigits s.W s.D s.c P)) →
    (Γ ⊢[PRAAx] r.correctedGuards s.W s.D s.c P t m I A B s.F M A0 AR) →
    (Γ ⊢[PRAAx] factorsApart (r.realRegular t m) (chartOne (chartOrigin r.w.J)) one s.F) →
    (Γ ⊢[PRAAx] factorsApart (r.realTwisted t m) (chartOne (chartOrigin r.w.J)) one s.F) →
    (Γ ⊢[PRAAx] rules g (r.majorant h) s.c G det a b T P (var 0)) →
    ((Γ ⊢[PRAAx] allBelow det a b T (var 0)) →
      (Γ ⊢[PRAAx] r.terminalData s.W s.D t m s.F U V)) →
    (Γ ⊢[PRAAx] s.test N y G) := by
  intro r t P m I G T g h base fixed hr hs step finish
  have hκ := (real_centre N y s.A s.W s.D s.c s.t s.F s.P₀ hN).andE₁
  have hK := (barrier (Γ := Γ)).andE₁
  have paid := s.clocks (Γ := Γ) N y
  exact runWithMargin r s.W s.D s.c P t m I A B s.F M A0 AR U V s.A det a b hN hK hκ
    paid.andE₁ paid.andE₂ hw hd size margin base fixed hr hs step finish

#print axioms clocks
#print axioms joint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Parameters
