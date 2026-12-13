import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleDetection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayEstimate

/-! It suffices to compare one residue of the full weighted product sum with admissible jets, at the precision set by the chosen coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2410000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open HeckeColengthMonicResidueRepack (packResidueVector)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x)
variable (g : Generated M x) (D I C d w : PTm 1)
    (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
include g hs perm lim
include hp

theorem of_live_jet (q cost z : PTm 1) (hq : nonzero q ∈ theory M x)
    (live : (rem z (pw a.p (succ (val a.p (scaledTarget a.p a.J D I d w a.cost q)))) ≐ zero) ∉ theory M x)
    (jets : JetCombination (theory M x) a.p (val a.p (scaledTarget a.p a.J D I d w a.cost q))
      d cost (denominatorOf q) z) :
    clearedEstimate a.p a.J D I C d cost w a.fees q ∈ theory M x := by
  obtain ⟨t,jet,nz⟩ := jets.live_jet g hp live
  have order := order_of_expansion a.p (zabs (numeratorOf q)) (a.shift D I d w) d cost _ t hp hq nz jet
  have nil : Uses (theory M x) [] := by simp [Uses]
  have data := prepend hp (prepend hs (prepend perm (prepend lim (prepend order nil))))
  exact close (maximal M x) data (recover_price a.p a.J D I C d cost w a.cost a.fees q
    (item data 0) (item data 1) (a.price (item data 0) (item data 2) (item data 3)) (item data 4))

variable (ok : a.valid (theory M x)) (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
include ok hi fits hq

theorem estimate (cost : PTm 1)
    (jets :
      let u := a.shift D I d w
      let H := rowOrder a.p u R i
      let W := a.weights H u R
      JetCombination (theory M x) a.p H d cost (denominatorOf (entry R i))
        (entry (a.total H W) (a.address H W))) :
    clearedEstimate a.p a.J D I C d cost w a.fees (entry R i) ∈ theory M x := by
  have live := (a.detect hp ok R i hi fits hq g (a.shift D I d w)).2
  exact a.of_live_jet hp g D I C d w hs perm lim _ cost _ hq live jets

theorem twisted_estimate (X : PTm 1)
    (nz : (packResidueVector a.p a.degree X ≐ zero) ∉ theory M x) :
    let u := a.shift D I d w
    let H := rowOrder a.p u R i
    let W := a.weights H u R
    let Y := liftMul a.p a.degree a.S H X (a.total H W)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧ (rem (entry Y l) (pw a.p (succ H)) ≐ zero) ∉ theory M x ∧
      (∀ cost : PTm 1, JetCombination (theory M x) a.p H d cost (denominatorOf (entry R i)) (entry Y l) →
        clearedEstimate a.p a.J D I C d cost w a.fees (entry R i) ∈ theory M x) := by
  intro u H W Y
  obtain ⟨l,hl,live⟩ := a.detect_twisted hp ok R i hi fits hq g u X nz
  exact ⟨l,hl,live,fun cost => a.of_live_jet hp g D I C d w hs perm lim _ cost _ hq live⟩

#print axioms of_live_jet
#print axioms estimate
#print axioms twisted_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
