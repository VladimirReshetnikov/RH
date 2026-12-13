import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendFlat

/-! Uniformly coded witnesses suffice. The sum of the sample lengths
bounds every sample, including when the index set is empty. -/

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

def blendWidth (T : PTm 2) (r : PTm 1) := ap2 (sumF T) r (var 0)

theorem width_bound (T : PTm 2) (r i : PTm 1) (hi : lt i r ∈ theory M x) :
    le (inst2 T i (var 0)) (blendWidth T r) ∈ theory M x := by
  have ctx := prepend hi (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (sum_term_le T (x := var 0) (item ctx 0))

theorem blend_powered (g : Generated M x) (D I P : PTm 1) (W Y V T : PTm 2) (r : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      (inst2 Y i (var 0) ≐ powerSum a.p (pw a.p a.J) D (inst2 V i (var 0)) (inst2 T i (var 0))) ∈ theory M x ∧
      a.powerRows D I (theory M x) P (inst2 V i (var 0)) (inst2 T i (var 0)) ∧
      integral a.p (inst2 W i (var 0)) ∈ theory M x) :
    a.poweredCoefficient D I (theory M x) P (RationalFiniteSum.sum (blendBody W Y) r (var 0)) := by
  exact a.flat_powered g D I P W Y V T r (blendWidth T r) hp fun i hi =>
    ⟨width_bound T r i hi,data i hi⟩

#print axioms width_bound
#print axioms blend_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
