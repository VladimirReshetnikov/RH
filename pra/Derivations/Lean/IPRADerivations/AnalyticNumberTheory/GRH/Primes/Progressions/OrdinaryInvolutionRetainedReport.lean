import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedReportShell
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTowerContour

/-! Choose the prime used by the ordinary determinant from just the
interior estimates for the retained characters. The extra principal
ordinal and all columns to the right have already been paid. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionRetainedReport

open_ipra
open OrdinaryInvolutionFixedNet (choose_ordinary_fixed_net)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionTowerContour (Chart chart chart_length)
open RHContourTowerContext (context)
open TwistChoiceCount (width)
open TwistThetaEulerSchedule (shellCount)
open TwistThetaOrdinaryReportSchedule (startingWidth)
open TwistThetaRetainedReportShell (shells local_nets)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def estimates (c : Chart n) (s z : PTm n) : Fm PTm n :=
  let r := c.r
  shells modulus residue r.k r.W (shellCount r.Z) s (widthPrecision modulus r.k r.U)
    z r.H r.J r.ks r.Q r.L r.R

theorem select (c : Chart n) (s z : PTm n) (hT : Γ ⊢[PRAAx] le one c.T)
    (rows : Γ ⊢[PRAAx] estimates c s z) : Γ ⊢[PRAAx] c.r.selected := by
  let r := c.r
  have hm : Γ ⊢[PRAAx] le one (modulus : PTm n) := by ipra_le! using [modulus]
  have len : Γ ⊢[PRAAx] le one r.L :=
    Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ Common.one_le_two hT)
  have hk : Γ ⊢[PRAAx] le (num 16) r.k := by
    change Γ ⊢[PRAAx] le (num 16) (num 144*r.L)
    ipra_le! with [len]
  have widthPaid : Γ ⊢[PRAAx] le (width modulus r.k r.h) r.W := le_add_left _ _
  have ready : Γ ⊢[PRAAx] le (startingWidth modulus r.k r.H) r.W := le_add_right _ _
  have hW := le_trans (by ipra_pos using [width] : Γ ⊢[PRAAx] le one (width modulus r.k r.h)) widthPaid
  have height : Γ ⊢[PRAAx] le (c.J+num 5) (c.J+num 8) := by ipra_le!
  have nets := (local_nets modulus residue r.k r.W (shellCount r.Z) s z r.H r.J r.ks r.Q r.L r.R
    hm hk ready (le_refl _) (r.positive_cover widthPaid) len (Common.one_le_succ _) height)
    (le_trans (le_add_right _ _) (le_succ_self _)) rows
  exact choose_ordinary_fixed_net r.k r.W r.h r.J r.ks r.net s (widthPrecision modulus r.k r.U) z one
    hW (le_trans (by ipra_le!) hk) nets

theorem selected_at_high_stage (N y L : PTm n) (k s z : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (rows : context Γ N y L ⊢[PRAAx] estimates (chart N y L k) s z) :
    context Γ N y L ⊢[PRAAx] (chart N y L k).r.selected :=
  select (chart N y L k) s z (chart_length _ _ _ k hN) rows

#print axioms select
#print axioms selected_at_high_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionRetainedReport
