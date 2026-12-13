import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetCancel

/-! One zero vector at the exact row precision gives every projected factorial bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalIntegerNormalization (normalize integerCode)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJetDivisibility (coefficient subst_coefficient)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at weightedCoordinate weightedVector
  weighted_vector_at subst_weightedCoordinate subst_weightedVector)
open GaussianRationalFubini (columnBody column_entry rowBody row_entry)
open RationalFiniteFubini (column row)
open TerminalJetChain (first first_at second second_at)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalPrimeValuation (nonzero)
open Valuation (val)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
local notation "ν" => RationalPrimeValuation.value

variable {Γ : List (Fm PTm 1)}

theorem row_price (p k F : PTm 1) (A : PTm 2) (B : PTm 3) (J i l : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (z : Γ ⊢[PRAAx] entry (rowVector p (guardDigits p A J + k) F A B J i) l ≐ zero) :
    let t := RationalFiniteFubini.row (second A (project B l)) i J (var 0)
    Γ ⊢[PRAAx] nonzero t ⟶ zle (ZT.ofNat k) (ν p t) := by
  intro t
  refine cancel_common p k (common A J (var 0)) t _ hp (common_positive _ _ _) ?_ z
  ipra_rw [guard_order p A J hp] using [subst_agreesAt]
  exact row_agrees _ _ _ _ _ _ _ _ hp hl

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def rows (Ω : Set (Fm PTm 1)) (b S V r : PTm 1) (F : PTm 2) (B : PTm 3) (J : PTm 1) : Prop :=
  let d := traceHeightSum V r r
  let U := slotCount a.Q b
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ GaussianRationalHorner.qzero) ∉ Ω →
    (TerminalFillingKronecker.totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ Ω →
    let c := inst2 (slotFactor a.Q b V r) i (var 0)
    let k := guardDigits a.p F J + val a.p c
    (rowVector a.p k a.degree F B J i ≐ sequence zero a.degree zero) ∈ Ω

theorem row_prices (b l S V r : PTm 1) (F : PTm 2) (B : PTm 3) (J : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (data : rows a (theory M x) b S V r F B J) :
    a.rowPrices (theory M x) b S V r F (project B l) J := by
  intro i hi live degree
  have ctx := prepend hp (prepend hl (prepend (data i hi live degree)
    (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) ctx
  refine row_price _ _ _ _ _ _ _ _ (item ctx 0) (item ctx 1) ?_
  refine (entry_congr (item ctx 2) (.eqRefl _)).eqTrans ((sequence_decode zero (item ctx 1)).eqTrans ?_)
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

#print axioms row_price
#print axioms row_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
