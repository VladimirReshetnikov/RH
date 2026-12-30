import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseWindow

/-! # Cubic width of the interval removed from the phase sum

Every integer lower bound j for the sampled base logarithm gives
a strip of relative width 27 j³ φ(q) / m at the upper end of the
prime range. The two special residues disappear on the entire range. -/

set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Signum (sg sg_zero)
open CenteredGeometricPrimeModelGuard (totient_positive)
open HarmonicLower (lower_mesh_floor)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open RationalLogarithmRate (lowerMeshDen_positive)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open SpreadSelectionCount (stepCount le_step_count)
open TerminalDeterminantProduct (cutoffColumn cutoffBit cutoffWeight special_lifts)
open TerminalGainCofinalSource (geometry)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column)
open TerminalOriginalPrimeExponent.SourceData (subst_liftMultiplier)
open TerminalOriginalPrimeLoss (liftMultiplier)
open private boost from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSupport

variable {Γ : List (Fm PTm 1)} (q : Request) (r v M B L p : PTm 1)

theorem phase_window_cut (j : PTm 1) (rv : Γ ⊢[PRAAx] le r v)
    (logs : let z := sampleSource q M
            Γ ⊢[PRAAx] le (j*z.baseLogDen) z.baseLogNum)
    (cut : let z := sampleSource q M
           Γ ⊢[PRAAx] le (z.lifts*monus z.far p)
             (num 27*j*j*j*z.far*phi q.movingInputs.leftModulus*liftMultiplier z.lifts p)) :
    Γ ⊢[PRAAx] inst2 (phaseWindow q r v M B L) p (var 0) ≐ zero := by
  let z := sampleSource q M
  let t := stepCount v one z.baseLogNum z.baseLogDen
  let c := totalPlaceCount cutoffCoordinate
  let F := phi q.movingInputs.leftModulus
  let K := liftMultiplier z.lifts p
  let D := z.baseLogDen
  let H := z.baseLogNum
  have h : Γ ⊢[PRAAx] le (j*D) H := logs
  have steps : Γ ⊢[PRAAx] le (num 3*r*j) t :=
    le_step_count v one H D _ (le_refl _) (lowerMeshDen_positive _ _)
      (by ipra_le 𝔞 (num 3*r)*sl h + 𝔞 (num 3*H)*sl rv)
  have mask : Γ ⊢[PRAAx] le (two*(D*D)*r*z.lifts*monus z.far p*c)
      (num 18*t*z.far*(c*F)*(H*H)*K) := by
    ipra_le [K,F] 𝔞 (two*D*D*r*c)*sl cut + 𝔞 (num 18*z.far*c*F*H*H*K)*sl steps +
      𝔞 (num 18*num 3*r*j*z.far*c*F*K)*sl (Common.mul_le_mul h h)
  have off : Γ ⊢[PRAAx] sg (monus (two*(D*D)*r*z.lifts*monus z.far p*c)
      (num 18*t*z.far*(c*F)*(H*H)*K)) ≐ zero :=
    (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) mask)).eqTrans sg_zero
  unfold phaseWindow cutoffColumn
  rw [SumTactics.inst2_mul]
  apply mul_eq_zero_of_left
  simp only [cutoffBit,cutoffWeight,inst2,sg,PTm.subst_mul,PTm.subst_monus,
    PTm.subst_succ,PTm.subst_zero,subst_scalarAt,subst_liftMultiplier,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,at_variable]
  exact off

theorem phase_window_off
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hm : Γ ⊢[PRAAx] le one M)
    (rv : Γ ⊢[PRAAx] le r v)
    (away : let z := sampleSource q M
            Γ ⊢[PRAAx] ((rem (pred p) z.lifts ≐ zero) ⋎ (rem (succ p) z.lifts ≐ zero)) ⋎
              le (z.lifts*monus z.far p) (num 1728*z.far*phi q.movingInputs.leftModulus)) :
    Γ ⊢[PRAAx] inst2 (phaseWindow q r v M B L) p (var 0) ≐ zero := by
  let z := sampleSource q M
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let F := phi q.movingInputs.leftModulus
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have large := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have geo := geometry s cutoffCoordinate t one (fieldPrime s t) src.andE₁ src.andE₂ large (le_refl _)
  have wide : Γ ⊢[PRAAx] le (pw two (num 34)) z.base :=
    geo.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have pos : Γ ⊢[PRAAx] le one F := totient_positive _ src.andE₁.andE₁
  have mpos : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have mult := boost z.lifts p mpos
  apply phase_window_cut q r v M B L p (num 4) rv (lower_mesh_floor z.base M hm wide)
  ipra_cases away as [special,cut] with [pos,mult]
  · ipra_rw [special_lifts _ _ special]
    ipra_le 𝔞 z.lifts*sl (Common.monus_le_self z.far p) +
      𝔞 (z.lifts*z.far)*sl pos + 1727*𝔞 (z.lifts*z.far*F)
  ipra_le sl cut + 𝔞 (num 1728*z.far*F)*sl mult

#print axioms phase_window_cut
#print axioms phase_window_off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
