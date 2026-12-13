import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullExtraDigit

/-! Detect with shift u+1 and rewrite the order before doing any
arithmetic on the resulting coordinate. Both rows use the same prime
power packet and hence exactly the same replay. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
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

variable {Γ : List (Fm PTm 1)}

theorem schur_precision_eq (a : FamilyNetwork 1) (K L b u R : PTm 1) (e : Γ ⊢[PRAAx] K ≐ L) :
    Γ ⊢[PRAAx] a.schurSum K b (a.weights K u R) ≐ a.schurSum L b (a.weights L u R) := by
  unfold schurSum commonFactor squares total factors weights
  ipra_rw [e] using [subst_liftMul,subst_twistProduct,subst_leadingSquares,subst_tupleSum,
    subst_tupleWeights,subst_tupleRows]

theorem schur_vanish_eq (a : FamilyNetwork 1) (K L b u R l : PTm 1) (e : Γ ⊢[PRAAx] K ≐ L)
    (hz : Γ ⊢[PRAAx] rem (entry (a.schurSum L b (a.weights L u R)) l) (pw a.p (succ L)) ≐ zero) :
    Γ ⊢[PRAAx] rem (entry (a.schurSum K b (a.weights K u R)) l) (pw a.p (succ K)) ≐ zero :=
  (congrAp2 remF (entry_congr (a.schur_precision_eq K L b u R e) (.eqRefl _))
    (congrAp2 powF (congrSucc e) (.eqRefl _))).eqTrans hz

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
variable (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
include hb ok hi fits hq
include g hp

theorem shifted_detect (u : PTm 1) :
    let H := rowOrder a.p u R i
    let Z := a.schurSum (succ H) b (a.weights (succ H) (succ u) R)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      (rem (entry Z l) (pw a.p (succ (succ H))) ≐ zero) ∉ theory M x := by
  intro H Z
  obtain ⟨l,hl,live⟩ := a.schur_detect g hp ok b hb R i hi fits hq (succ u)
  refine ⟨l,hl,?_⟩
  intro vanish
  have use := prepend hp (prepend hq (prepend vanish (by simp [Uses] : Uses (theory M x) [])))
  exact live (close (maximal M x) use (a.schur_vanish_eq _ (succ H) b (succ u) R l
    (row_order_succ a.p u R i (item use 0) (item use 1)) (item use 2)))

#print axioms schur_precision_eq
#print axioms schur_vanish_eq
#print axioms shifted_detect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
