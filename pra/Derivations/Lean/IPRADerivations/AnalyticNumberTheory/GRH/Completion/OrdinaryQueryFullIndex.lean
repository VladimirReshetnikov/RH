import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryJointTests

/-! # Spending the full index at width one

The permitted count at width d is rounded down to a multiple of d.
Width one attains the whole number of copies. Increasing the count
only decreases the joint charge, with the sign retained at each prime. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 31500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open SignedPrimeHeight (Scale total)
open SpreadSelectionCount (stepCount le_step_count step_count_le)
open TerminalDeterminantProduct (prime_majorant_iff weighted_column_le)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column)
open TerminalIndexCofinal (copiesAt)
open TerminalIndexNorm (jointCharge joint_charge_at)
open TerminalIndexTable (row)
open TerminalJoinNearBound (baseLogNum baseLogDen)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (scale)

variable {Γ : List (Fm PTm 1)} {M : PRAModel} {x : M.V}

theorem width_one_maximum (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t B k d : PTm 1) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (copiesAt s t B k d) (copiesAt s t B k one) := by
  let a := baseLogNum s cutoffCoordinate t B
  let b := baseLogDen s cutoffCoordinate t B
  have hb : Γ ⊢[PRAAx] le one b := factorial_positive _
  have cap := step_count_le k d a b hd hb
  have count := le_step_count k one a b (stepCount k d a b*d) (le_refl _) hb
    (by ipra_le sl cap)
  change Γ ⊢[PRAAx] le (stepCount k d a b*d) (stepCount k one a b*one)
  ipra_le sl count

theorem reduce_joint_charge (z : SourceData) (P τ d τ' d' r e Q p : PTm 1)
    (hz : Γ ⊢[PRAAx] le one z.baseLogDen) (more : Γ ⊢[PRAAx] le (τ*d) (τ'*d')) :
    Γ ⊢[PRAAx] zle ((jointCharge z P τ' d' r e Q).val p (var 0))
      ((jointCharge z P τ d r e Q).val p (var 0)) := by
  have pos : Γ ⊢[PRAAx] le one (scale z) :=
    Common.one_le_mul _ _ (Common.one_le_two_mul _ (factorial_positive z.far))
      (Common.one_le_mul _ _ hz hz)
  have inc : Γ ⊢[PRAAx] le (row z P (τ*d) p (var 0)) (row z P (τ'*d') p (var 0)) := by
    simp only [row,at_variable]
    apply Division.quo_mono (Common.pos_of_one_le pos)
    ipra_le 𝔞 (num 9*P*inst2 z.signed.neg p (var 0))*sl more
  rw [joint_charge_at,joint_charge_at]
  ipra_zle 𝔞 (two*e)*sl inc

theorem reduce_joint_total {S : Scale} {j l : PTm 1} (gen : Generated M x) (hw : S.w = column j l)
    (z : SourceData) (P τ d τ' d' r e Q : PTm 1)
    (hz : le one z.baseLogDen ∈ theory M x) (more : le (τ*d) (τ'*d') ∈ theory M x) :
    zle (total S (jointCharge z P τ' d' r e Q))
      (total S (jointCharge z P τ d r e Q)) ∈ theory M x := by
  have h := (prime_majorant_iff gen (jointCharge z P τ' d' r e Q)
    (jointCharge z P τ d r e Q) S.N).mpr (by
      intro p _ _
      ipra_derive [hz,more]
      exact reduce_joint_charge z P τ d τ' d' r e Q p hz more)
  unfold total
  rw [hw]
  ipra_derive [h]
  exact weighted_column_le _ _ _ _ _ h

#print axioms width_one_maximum
#print axioms reduce_joint_charge
#print axioms reduce_joint_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
