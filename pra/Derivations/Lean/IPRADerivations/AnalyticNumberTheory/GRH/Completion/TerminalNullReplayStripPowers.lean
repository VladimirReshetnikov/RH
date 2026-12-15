import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripSum
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.PowerSumModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionModel

/-! Apply the graded exponential argument when each selected block factor is a sum of actual transposed couplings modulo the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingKronecker (totalDegree)
open TerminalJetExponential (scales)
open RationalDeterminantPrimeIntegral (integral subst_integral)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def edgePowers (Ω : Set (Fm PTm 1)) (H b I V T : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i T ∈ Ω →
    let v := entry V i
    integral a.p (powerScalar v) ∈ Ω ∧
    ∀ j : PTm 1, lt j (powerLength v) ∈ Ω →
      fromSum a Ω H b I
        (picked a.p (powerIndices v) (powerGrades v) j)
        (picked a.p (powerIndices v) (powerValues v) j)

theorem edge_powers_integral (gen : Generated M x) (H b D I C V T : PTm 1)
    (hp : prime a.p ∈ theory M x) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (hb : le b a.N ∈ theory M x) (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (h : edgePowers a (theory M x) H b I V T) :
    integral a.p (powerSum a.p (pw a.p a.J) D V T) ∈ theory M x := by
  have u := prepend hp (by simp [Uses] : Uses (theory M x) [])
  have pos := close (maximal M x) u (pw_one_le (le_trans Common.one_le_two (item u 0).andE₁) a.J)
  refine GradedExponential.power_sum_integral gen a.p (pw a.p a.J) D I C V T hp pos hI hs ?_
  intro i hi
  obtain ⟨ht,factors⟩ := h i hi
  exact ⟨ht,fun j hj => factor_grade a gen H b D I _ _ hp hI hb perm lim (factors j hj)⟩

#print axioms edge_powers_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
