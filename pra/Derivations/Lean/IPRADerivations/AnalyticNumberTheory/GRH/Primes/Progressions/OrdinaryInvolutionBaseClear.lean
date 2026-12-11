import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionFixedScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourBaseClear

/-! The actual prime selector and the right-strip estimates leave
a double margin at 2 for one step from the shifted seed disk. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBaseClear

open_ipra
open LeanProofs.IPRA.Analysis
open AgreementChainModel (centreApart)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open OrdinaryInvolutionClassReport (Report)
open OrdinaryInvolutionCompactEndpoint (total)
open OrdinaryInvolutionFixedScale (window)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionSelection (select guards)
open OrdinaryInvolutionTowerContour (Chart)
open PrimeRemainderCenterName (source)
open RHContourBaseClear (right_node pole_at_base at_base untwisted room)
open RHContourCompactCount (bound)
open RHContourThreeSides (base base_at)
open RHContourTubeMarks (S scale)
open TubeMarksNodes (factorsApart)
open TwistThetaFixedMargin (margin_positive)
open TwistThetaOrdinarySelectedRow (phaseClock)
open TwistThetaReportSeparation (at_node)
open VerticalSchemaLists (apart_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twisted (c : Chart n) (D : PTm n) (hT : Γ ⊢[PRAAx] le one c.T)
    (late : Γ ⊢[PRAAx] le c.r.split c.k)
    (cost : Γ ⊢[PRAAx] le (TwistThetaReportClearance.scale modulus c.d c.J c.r.C) D) :
    Γ ⊢[PRAAx] factorsApart c.Rt (base c.J) one D := by
  have ok := select c hT
  have src := (guards c hT).andE₁
  unfold Report.selected at ok
  ipra_rcases ok as ⟨inRange,_,passes⟩
  unfold source at src
  ipra_rcases src as ⟨hm,prime,odd,cop⟩
  have hd := mul_le_mul_left modulus inRange
  have hQ := le_trans (Common.one_le_mul _ _ hm (le_trans Common.one_le_two prime.andE₁)) hd
  have len : Γ ⊢[PRAAx] le one c.r.L :=
    Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ Common.one_le_two hT)
  have wide : Γ ⊢[PRAAx] le (c.J+num 5) (c.J+num 12) := by ipra_le!
  have phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock c.r.C)) (succ c.r.ks) :=
    le_trans (le_add_left _ _) (le_succ_self _)
  have hC := margin_positive (Γ := Γ) modulus c.r.U c.r.h
  have hD := le_trans (TwistThetaReportClearance.scale_positive _ _ _ _ hC) cost
  have left : Γ ⊢[PRAAx] le ((num 8*c.r.L+one)*D) ((num 16*c.r.L)*D) :=
    mul_le_mul_right D (by ipra_le! with [len])
  exact at_base (base_at c.J one D zero (le_refl _) hD)
    (at_node modulus c.d c.r.Q c.J c.r.L c.r.H c.r.C c.r.ks c.k D D zero one _ _
      prime odd hm cop hQ len hd hC wide late phase hD left (zero_le _) cost passes
      (le_refl _) (right_node D))

theorem clear (c : Chart n) (K κ Pw : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T) (hL : Γ ⊢[PRAAx] le (num 8) c.L)
    (late : Γ ⊢[PRAAx] le c.r.split c.k) :
    let w := window c K κ Pw
    Γ ⊢[PRAAx] centreApart w.rb c.Ru c.Rt (base c.J) two w.S := by
  intro w
  let M := total c (bound modulus c.J)
  have h32 := scale c.T M hT
  have hS := le_trans (Common.one_le_succ (num 31)) h32
  have big := room c.T M hT
  have hu : Γ ⊢[PRAAx] le (RHContourRightMargin.scale modulus c.J) M :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have ht : Γ ⊢[PRAAx] le (TwistThetaReportClearance.scale modulus c.d c.J c.r.C) (succ M) :=
    le_trans (le_add_left _ _) (le_succ_self _)
  have hk : Γ ⊢[PRAAx] le (num 550) c.k :=
    le_trans (le_trans (le_add_left _ c.r.ks) (le_add_right _ _)) late
  have hq := (guards c hT).andE₁.andE₁
  exact .andI (untwisted modulus c.J c.k c.L _ hq hk hL hS
    (le_trans (mul_le_mul_left two (le_trans hu (le_succ_self _))) big))
    (.andI (apart_mono _ _ _ _ _ _ (Common.one_le_succ M) hS
      (le_congr (.eqRefl _) (one_mul _).eqSymm big) (twisted c _ hT late ht))
      (pole_at_base c.J c.T _ hT (le_trans (by ipra_le!) h32)))

#print axioms twisted
#print axioms clear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBaseClear
