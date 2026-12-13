import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeEstimate

/-! Move the source factorial from a real integer coefficient to
the series. Work with the coefficient code itself throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (normalize)
open RationalFiniteFubini (subst_row subst_column)
open TerminalJetChain (column_pair pairing pushes pullback_at adjoint_scale covariant)
open TerminalJetChain (pulls value_eq)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalJetDivisibility (coordinates factorialTerms coefficient)
open TerminalFillingKronecker (totalDegree)
open GaussianRationalHorner (qzero)
open RationalSupMetric (rowDenominator)
open TerminalJetDivisibility (coordinates_at subst_coefficient)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalSignedCommonDenominator (represented_normalize)
open TerminalJetExponential (rationalJet rational_body_at)
open RationalArithmetic (multiply_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_factorial (F r d j c : PTm n) :
    let q := coefficient F r d j
    Γ ⊢[PRAAx] multiply (normalize (ZT.ofNat c) one) (fstT q) ≐
      normalize (ZT.ofNat c * TerminalJetDivisibility.coordinate false q) one := by
  intro q
  have h : Γ ⊢[PRAAx] fstT q ≐ normalize (RationalSupMetric.numeratorOf (fstT q)) one :=
    (congrFst (filling_coefficient_code F (succ d) r j)).eqTrans (fst_pair _ _)
  refine (multiply_congr (.eqRefl _) h).eqTrans ?_
  exact represented_normalize _ _ _ (le_refl _) (multiply_guard _ _)
    (scaled_represents _ _ _ _ _ (normalize_preserves_value _ _ (le_refl _)) (value_eq (.eqRefl _)))

theorem coefficient_action (F r d j c t : PTm n) :
    let q := coefficient F r d j
    Γ ⊢[PRAAx] multiply (fstT q) (multiply (normalize (ZT.ofNat c) one) t) ≐
      multiply (normalize (ZT.ofNat c * TerminalJetDivisibility.coordinate false q) one) t :=
  (multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr
    ((multiply_commutative _ _).eqTrans (coefficient_factorial _ _ _ _ _)) (.eqRefl _))

#print axioms coefficient_factorial
#print axioms coefficient_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
