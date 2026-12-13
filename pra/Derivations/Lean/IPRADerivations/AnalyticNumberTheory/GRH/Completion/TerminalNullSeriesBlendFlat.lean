import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendRows

/-! Closure under a finite rational linear combination with
prime-integral multipliers. All sample records and lengths are coded
uniformly, and the common width H is merely an upper bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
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

theorem flat_powered (g : Generated M x) (D I P : PTm 1) (W Y V T : PTm 2) (r H : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      le (inst2 T i (var 0)) H ∈ theory M x ∧
      (inst2 Y i (var 0) ≐ powerSum a.p (pw a.p a.J) D (inst2 V i (var 0)) (inst2 T i (var 0))) ∈ theory M x ∧
      a.powerRows D I (theory M x) P (inst2 V i (var 0)) (inst2 T i (var 0)) ∧
      integral a.p (inst2 W i (var 0)) ∈ theory M x) :
    a.poweredCoefficient D I (theory M x) P (RationalFiniteSum.sum (blendBody W Y) r (var 0)) := by
  refine ⟨flatRecords W V T r H (var 0),r*H,a.flat_rows D I P W V T r H (var 0) hp ?_ ?_,
    flat_sum g W Y V T _ _ _ r H (var 0) ?_⟩
  · intro i j hi hj
    exact ((data i hi).2.2.1 j hj).2
  · intro i j hi hj
    obtain ⟨_,_,rows,w⟩ := data i hi
    have use := prepend hp (prepend w (prepend (rows j hj).1 (by simp [Uses] : Uses (theory M x) [])))
    exact close (maximal M x) use (integral_multiply _ _ _ (item use 0) (item use 1) (item use 2))
  · intro i hi
    exact ⟨(data i hi).1,(data i hi).2.1⟩

#print axioms flat_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
