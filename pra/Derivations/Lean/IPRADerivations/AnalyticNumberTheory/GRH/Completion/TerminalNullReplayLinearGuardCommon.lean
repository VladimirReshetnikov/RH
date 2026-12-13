import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardOrder

/-! One precision suffices for the scaled matrix rows and stays within the adaptive lift. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Valuation (val)
open TerminalJetDivisibility (coefficient)
open VectorJet (rowVector factors fixedRow)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector)
open Products (fact)
open TerminalJetDivisibility (factorial_terms_at exponents_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonRows (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b S V r : PTm 1)
    (T : PTm 2) (B : PTm 3) (J : PTm 1) : Prop :=
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  let K := commonOrder a.p d J T
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ GaussianRationalHorner.qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i N) N ≐ d) ∈ Ω →
    (scalarVector (pw a.p K) a.degree (multiplicity d N i) (rowVector a.p K a.degree T B J i) ≐
      sequence zero a.degree zero) ∈ Ω

theorem rows_of_common {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (b S V r : PTm 1) (T : PTm 2) (B : PTm 3) (J : PTm 1)
    (hp : prime a.p ∈ theory M x) (h : commonRows a (theory M x) b S V r T B J) :
    VectorJet.rows a (theory M x) b S V r T B J := by
  intro i hi live degree
  have ctx := prepend hp (prepend degree (prepend (h i hi live degree)
    (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx (cancel_multiplicity a.p a.degree a.Q b V r i J T B
    (item ctx 0) (item ctx 1) (item ctx 2))

theorem common_order_room {Δ : List (Fm PTm 1)} (p d U N i J H P : PTm 1)
    (T : PTm 2)
    (degree : Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (wide : Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J)
    (enough : Δ ⊢[PRAAx] le (H + VectorGrid.depth (succ H + guardDigits p T J) J zero) P) :
    Δ ⊢[PRAAx] le (commonOrder p d J T) (succ P) :=
  le_trans (LiftSubst.factorial_room p d _ H J (LiftSubst.degree_le_width d N U i J degree wide))
    (Order.succ_le_succ enough)

#print axioms rows_of_common
#print axioms common_order_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
