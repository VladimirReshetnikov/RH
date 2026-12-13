import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyAdjoint

/-! Transfer the weighted coefficient error to the signed comparison of the substituted Gaussian jet. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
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

variable (a : FamilyNetwork 1)

theorem approximate_jet_match (N S V r : PTm 1) (K Z : PTm 3) (J H c : PTm 1)
    (f : ZB) (y : PTm 1) (F : PTm 2) (hp : Γ ⊢[PRAAx] prime a.p)
    (h : Γ ⊢[PRAAx] closeColumns (slotPolynomial a.Q N S V r) F Z
      (changeWeights a a.pivotMatrix K a.fullWords f y) (slotTerms N S V r) J
        (var 0) (normalize (ZT.ofNat c) one) a.p (succ H)) :
    let R := changeJets a.pivotMatrix K F a.words a.fullWords J
    Γ ⊢[PRAAx] matchesSignedJet a.p H c (rowDenominator R a.words)
      (fstT (gaussianSlotJet a.Q N S V r (applyRows F Z J))) (a.liftedSchur R f y) := by
  intro R
  have pull := apply_rows_pulls (Γ := Γ) F Z J (slotTerms N S V r) (var 0 : PTm 1)
  rw [slot_inst] at pull
  have cmp := compare_adjoint _ _ _ _ _ _ _ _ _ _ _ hp pull h
  have tr := transpose_twice (Γ := Γ) a F a.pivotMatrix K a.fullWords J f y
  have pair := gaussian_slot_pair (Δ := Γ) a.Q N S V r (applyRows F Z J)
  refine signed_match_of_agreement _ _ _ _ _ _ _ hp ?_ (agree_congr
    (multiply_congr (.eqRefl _) tr.eqSymm)
    ((congrFst pair).eqTrans (fst_pair _ _)).eqSymm cmp)
  exact scaled_represents _ _ _ _ _ (a.rational_schur_represents R f y) (TerminalJetChain.value_eq (.eqRefl _))

#print axioms approximate_jet_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
