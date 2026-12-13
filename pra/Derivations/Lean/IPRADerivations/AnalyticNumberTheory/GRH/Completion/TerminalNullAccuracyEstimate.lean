import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyModel

/-! The changed derivative estimate only needs weighted errors at the original precision. The projection and power replay use the increased precision. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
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
open Primes (prime)
open Fermat (subst_prime)
open Valuation (pw_pos')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open RationalSupMetric (denominatorOf numeratorOf)
open RationalArithmetic (add negative multiply represents subst_add subst_negative subst_multiply)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalAlgebra (add_congr negative_congr multiply_congr add_shuffle negative_add multiply_add
  multiply_negative multiply_associative multiply_commutative)
open RationalNormalForm (denominator_positive absolute_scale_right)
open SpreadCodedPAdicIntegrality (sDivisible subst_sDivisible sDivisible_add sDivisible_congr
  sDivisible_of_represents sDivisible_normalize sDivisible_multiply sDivisible_zero_exp
  sDivisible_congr_exp)
open private dvd_pw_cancel_of_not_dvd from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality
open RationalIntegerNormalization (normalize)
open RationalSupMetric (rowDenominator)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits

theorem weighted_derivative_estimate (v S V r w : PTm 1) (A : PTm 2) (s U : PTm 1) (G : PTm 2)
    (hq : nonzero (entry (a.changedRow A s (traceHeightSum V r r) U G) i) ∈ theory M x)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let R := a.changedRow A s d U G
      let K := fillingMatrix A s d
      let F := jetFunctional d U G
      let J := commonWidth A s d a.fullWords
      let u := a.shift D I d w
      let H := rowOrder a.p u (clearRow R a.words) i
      let P := H + v
      ∀ l : PTm 1, lt l a.degree ∈ theory M x →
        let t := a.liftedSchur R (a.projectedLift P b l) (var 0)
        dvd (pw a.p (succ H)) (pw a.p u * zabs t) ∉ theory M x →
          ∃ Z : PTm 3, a.weightedAccuracy (theory M x) H P b l S V r K Z F J (pw a.p u) ∧
            a.poweredAction D I (theory M x) b S V r P F Z J) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees
      (entry (a.changedRow A s d U G) i) ∈ theory M x := by
  let d := traceHeightSum V r r
  let R := a.changedRow A s d U G
  refine a.projected_precision_estimate g hp D I C hI hs perm lim b hb ok R i hi fits hq
    v S V r w layout ?_
  intro d' u H P l hl t survives
  obtain ⟨Z,cols,terms⟩ := cmp l hl survives
  let F := jetFunctional d U G
  let K := fillingMatrix A s d
  let J := commonWidth A s d a.fullWords
  refine ⟨applyRows F Z J,?_,?_⟩
  · intro j hj live degree
    rw [apply_rows_at,slot_inst]
    exact a.powered_replay D I P _ hp hs.1 (terms j hj live degree)
  · have ctx := prepend hp (prepend (a.weight_errors g H P b l S V r K Z F J (pw a.p u) cols)
      (by simp [Uses] : Uses (theory M x) []))
    exact close (maximal M x) ctx (a.approximate_jet_match b S V r K Z J H (pw a.p u)
      (a.projectedLift P b l) (var 0) F (item ctx 0) (item ctx 1))

#print axioms weighted_derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
