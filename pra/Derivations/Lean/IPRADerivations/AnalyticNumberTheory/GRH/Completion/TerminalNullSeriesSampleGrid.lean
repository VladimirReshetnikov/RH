import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleValue

/-! Read the per-slot prime factor directly from the existing mixed
one-direction test on the selected pair of network directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open TerminalJetExponential (coefficients)
open TerminalFillingKronecker (labelRange)
open GaussianRationalFubini (column_entry)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem grid_charge (P D I F T m N b z : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (hb : lt b m ∈ theory M x) (hz : lt z (succ N) ∈ theory M x)
    (h : a.oneDirection P D I F b (tableItem T b z) ∈ theory M x) :
    let V := pw a.p a.J
    let G := a.gradeGrid D I F T m N
    let Z := a.pairingGrid P F T m N
    let C := residualGrid a.p Z N m
    chargedSlot a.p V D I (tableItem G b z) (tableItem Z b z) (tableItem C b z) ∈ theory M x := by
  intro V G Z C
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hb (prepend hz (prepend h (prepend hp nil)))
  apply close (maximal M x) ctx
  unfold C
  ipra_rw [residual_grid_at a.p Z N m b z (item ctx 0) (item ctx 1)] using [subst_chargedSlot]
  unfold G Z
  ipra_rw [a.grade_grid_at D I F T m N b z (item ctx 0) (item ctx 1),
    a.pairing_grid_at P F T m N b z (item ctx 0) (item ctx 1)] using [subst_chargedSlot,subst_residualCharge]
  have budget := item ctx 2
  refine .andI (residual_grade _ _ _ _ _ _ budget) (.andI ?_
    (residual_value _ _ (item ctx 3) budget.andE₁ budget.andE₂.andE₁))
  exact Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two (item ctx 3).andE₁) _) budget.andE₁

#print axioms grid_charge

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
