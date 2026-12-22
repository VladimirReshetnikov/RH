import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeSummand
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonzeroSummand

/-! # A nonzero coefficient behind a changed jet

Select a word in the unpadded family and then a coefficient of its
filling polynomial. Both selections are bounded searches on rational
sums. The bound for the second search is the horizon of that word. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qzero)
open GaussianRationalFubini (rowBody)
open RationalPrimeValuation (nonzero nonzero_congr nonzero_left nonzero_right)
open RationalFiniteSum (witness witness_of_nonzero)
open TerminalJetExponential (rationalBody rationalJet rational_body_at)
open TerminalJetDivisibility (coordinates coordinates_at coefficient factorialTerms)
open TerminalFillingPolynomialProduct (fillingHorizon)

variable {Γ : List (Fm PTm 1)}

def jetIndex (F r d : PTm 1) (c G : PTm 2) :=
  witness (rationalBody c G (coordinates false F r d))
    (succ (fillingHorizon F (succ d) r)) (var 0 : PTm 1)

theorem jet_coefficient_nonzero {F r d : PTm 1} {c G : PTm 2}
    (live : Γ ⊢[PRAAx] nonzero (rationalJet c G (coordinates false F r d)
      (succ (fillingHorizon F (succ d) r)) (var 0 : PTm 1))) :
    let j := jetIndex F r d c G
    Γ ⊢[PRAAx] lt j (succ (fillingHorizon F (succ d) r)) ⋏ neg (coefficient F r d j ≐ qzero) := by
  intro j
  have term := witness_of_nonzero live
  refine .andI term.andE₁ ?_
  have val : Γ ⊢[PRAAx] nonzero (inst2 (rationalBody c G (coordinates false F r d)) j (var 0)) := term.andE₂
  simp only [rational_body_at,coordinates_at,slot_inst] at val
  have nz := nonzero_right (nonzero_congr (coefficient_factorial F r d j _).eqSymm (nonzero_left val))
  ipra_enter [hz] with [nz]
  have real := (congrFst hz).eqTrans RationalGaussianRealPart.real_zero
  exact RationalNonzero.not_nonzero_scalarZero (nonzero_congr real nz)

namespace FamilyNetwork

variable (a : FamilyNetwork 1) (A : PTm 2) (s d U : PTm 1) (G : PTm 2)

def liveWord (i : PTm 1) :=
  witness (rowBody (TerminalJetChain.second (a.rawJets A s d U G) a.pivotMatrix))
    a.fullWords (pairT i (var 0))

theorem live_word_coefficient (i : PTm 1)
    (hi : Γ ⊢[PRAAx] lt i a.words) (nz : Γ ⊢[PRAAx] nonzero (entry (a.changedRow A s d U G) i)) :
    let v := a.liveWord A s d U G i
    let F := inst2 A v (var 0 : PTm 1)
    let j := jetIndex F s d (factorialTerms (TerminalJetDivisibility.exponents d U) U) G
    Γ ⊢[PRAAx] lt v a.fullWords ⋏ lt j (succ (fillingHorizon F (succ d) s)) ⋏
      neg (coefficient F s d j ≐ qzero) := by
  intro v F j
  have word := witness_of_nonzero (nonzero_congr (a.changed_at A s d U G i hi) nz)
  have jet := nonzero_right (nonzero_congr (a.changed_summand A s d U G i v word.andE₁) word.andE₂)
  exact .andI word.andE₁ (jet_coefficient_nonzero jet)

#print axioms live_word_coefficient

end FamilyNetwork

#print axioms jet_coefficient_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
