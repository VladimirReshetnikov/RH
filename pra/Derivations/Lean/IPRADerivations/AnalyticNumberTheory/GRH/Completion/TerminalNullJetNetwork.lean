import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftNetwork

/-! A single residue comparison implies the cleared rational jet bound. The direction determinant and its cost come from the same frames. The degree of the residue algebra is independent of the order of the uniformizer. -/

set_option autoImplicit false
set_option maxHeartbeats 1930000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetResidueProducts (zeroCoordinates)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

def scaledTarget (p J D I d w t q : PTm 1) :=
  pw p (shiftPrice p J D I d w t)*zabs (numeratorOf q)

theorem network_estimate (g : Generated M x) (p J D I C d w q F S m U M₀ K A B E N r Q Y i : PTm 1)
    (hp : prime p ∈ theory M x) (hs : scales p D I C ∈ theory M x)
    (hq : nonzero q ∈ theory M x) (hF : le one F ∈ theory M x)
    (perm : routes A B Q r ∈ theory M x) (limited : boundedEdges E J r ∈ theory M x)
    (hi : lt i F ∈ theory M x) :
    let t := networkCosts p F S m J U M₀ K A B E N r Q
    let X := scaledTarget p J D I d w t q
    let H := val p X
    let Z := networkProduct p F S H m J U M₀ K A B E N r Q
    let V := liftMul p F S H Z Y
    (rem (entry Y i) (pw p (succ H)) ≐ rem X (pw p (succ H))) ∈ theory M x →
    ∃ l : PTm 1, lt l (width (liftPacket p F S H)) ∈ theory M x ∧
      (entry V l ≐ zero) ∉ theory M x ∧
      (∀ cost : PTm 1, jetExpansion (theory M x) p H d cost (denominatorOf q) (entry V l) →
        clearedEstimate p J D I C d cost w (directedFees p J M₀ K A B E N r Q) q ∈ theory M x) := by
  intro t X H Z V target
  obtain ⟨l,hl,nz,bound⟩ := one_coordinate_bound g p (zabs (numeratorOf q))
    (shiftPrice p J D I d w t) F S m J U M₀ K A B E N r Q Y i hp hq hF hi target
  refine ⟨l,hl,nz,?_⟩
  intro cost jet
  have order := bound d cost (denominatorOf q) jet
  have data := prepend perm (prepend limited (prepend order (by simp [Uses] : Uses (theory M x) [])))
  have use := prepend hp (prepend hs (prepend hF data))
  apply close (maximal M x) use
  have fees := network_bound p F S m J U M₀ K A B E N r Q
    (item use 0) (item use 2) (item use 3) (item use 4)
  exact recover_price p J D I C d cost w t _ q (item use 0) (item use 1) fees (item use 5)

#print axioms network_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
