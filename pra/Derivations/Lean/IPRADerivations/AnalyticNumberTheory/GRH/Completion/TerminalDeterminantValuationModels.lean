import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantLocalFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonPrefix

/-! At each prime a different stack may certify the same coded upper row.
Only this upper row and the valuation row must be summed in the model. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalNewtonPrefix (subst_zle subst_val)
open Primes (prime)
open Fermat (subst_prime)
open Products (fact)
open RationalPrimeValuation (value)
open RationalSupMetric (denominatorOf)
open PolynomialBisection (zle_trans)
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalSourceCredit (count)

variable {M : PRAModel} {x : M.V}

theorem prime_majorant_iff (gen : Generated M x) (R U : ZB) (N : PTm 1) :
    primeMajorant R U N ∈ theory M x ↔
      ∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
        zle (R.val p (var 0)) (U.val p (var 0)) ∈ theory M x := by
  rw [primeMajorant,all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_prime,subst_zle,subst_val,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  rfl

/-- Separate witnesses for the gain, carry, auxiliary cost and metric at each prime. -/
def localStacks (z : SourceData) (Q h r N : PTm 1) (U : ZB) (Ω : Set (Fm PTm 1)) :=
  ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
    ∃ k e t g : ZT 1,
      zle (g + ZT.ofNat two*(ZT.ofNat (h*r)*k-e-t)) (value p Q) ∈ Ω ∧
      zle (stackFee (z.baseLogDen*z.baseLogDen) (fact z.far) h r z.lifts
        (inst2 (principal z) p (var 0)) (inst2 z.signed.neg p (var 0)) k e t g)
        (U.val p (var 0)) ∈ Ω

theorem majorant_of_stacks (gen : Generated M x) (z : SourceData) (Q h r N : PTm 1)
    (U : ZB) (rows : localStacks z Q h r N U (theory M x)) :
    primeMajorant (valuationRow z Q h r) U N ∈ theory M x := by
  apply (prime_majorant_iff gen _ _ _).mpr
  intro p hi hp
  obtain ⟨k,e,t,g,hv,fee⟩ := rows p hi hp
  have use := prepend hp (prepend hv (prepend fee (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) use
    (zle_trans (valuation_row_le_stack z Q h r p k e t g Prf.hyp0 Prf.hyp1) Prf.hyp2)

/-- Use the same denominator extension and price schedule as the ordinary query. -/
theorem valuation_residual_le (gen : Generated M x) (s : Inputs) (t B I Q h r : PTm 1) (U : ZB)
    (rows : let z := data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)
      localStacks z Q h r (count z+succ (denominatorOf Q)) U (theory M x)) :
    let z := data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)
    let A := valuationClearing z h
    let R := valuationRow z Q h r
    let extra := succ (denominatorOf Q)
    let fee := principalPrice s t B I A h r R extra
    zle (principalResidual s t B I A h r R extra)
      ((weighted U (column fee.mesh fee.horizon)).sum (count z+extra) (var 0)) ∈ theory M x := by
  intro z A R extra fee
  have upper := majorant_of_stacks gen z Q h r (count z+extra) U rows
  have use := prepend upper (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) use (principal_residual_le s t B I A h r R U extra Prf.hyp0)

#print axioms prime_majorant_iff
#print axioms majorant_of_stacks
#print axioms valuation_residual_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
