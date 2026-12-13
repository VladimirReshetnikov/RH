import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleRealization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistModel

/-! At the order of any chosen nonzero coefficient, the full sum survives modulo one additional power of p. The detecting pivot may belong to a different tuple. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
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
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)

include hp ok hi fits hq

theorem detect (g : Generated M x) (u : PTm 1) :
    let H := rowOrder a.p u R i
    let W := a.weights H u R
    let l := a.address H W
    lt l a.degree ∈ theory M x ∧
      (rem (entry (a.total H W) l) (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
  intro H W l
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hp (prepend hi (prepend fits (prepend hq nil)))
  have live := close (maximal M x) use (tuple_weights_live a.p u a.Q a.base a.records R i
    (item use 0) (item use 1) (item use 2) (item use 3))
  have room := close (maximal M x) nil (le_refl a.degree)
  have base := close (maximal M x) nil (tuple_base_pos a.records a.Q)
  obtain ⟨hl,eq,nz⟩ := supported_read a.p a.degree a.S H a.m a.J a.spacing a.directions
    a.marks a.counts a.forward a.inverse a.edges a.N a.r a.Q hp room
    (a.pivots H W) (a.factors H) a.base W base (a.supported hp ok H u R) g i hi live
  refine ⟨hl,?_⟩
  intro bad
  have ctx := prepend hp (prepend eq (prepend bad nil))
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two (item ctx 0).andE₁) (succ H))
  exact nz (close (maximal M x) ctx ((rem_rem' _ pos).eqSymm.eqTrans
    ((congrAp2 remF (item ctx 1).eqSymm (.eqRefl _)).eqTrans (item ctx 2))))

theorem detect_twisted (g : Generated M x) (u X : PTm 1)
    (nz : (packResidueVector a.p a.degree X ≐ zero) ∉ theory M x) :
    let H := rowOrder a.p u R i
    let Y := a.total H (a.weights H u R)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      (rem (entry (liftMul a.p a.degree a.S H X Y) l) (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
  obtain ⟨hl,live⟩ := a.detect hp ok R i hi fits hq g u
  have use := prepend hp (by simp [Uses] : Uses (theory M x) [])
  have pos := close (maximal M x) use (a.positive (item use 0))
  exact twist_witness_mod g a.p a.degree a.S _ X _ _ hp pos nz hl live

#print axioms detect
#print axioms detect_twisted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
