import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalClassPaths
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftObservationTests

/-! # Test a translate at its actual response matrix

The filling calculation at t uses only the t-th response. Keep the
whole packet available in the input of the jet program and of the
branching map, which may depend on more than that response. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalCoefficientColumn (packets packet_path filledResponse)
open TerminalLiftKernel.Program (subst_test)

variable {M : PRAModel} {z : M.V} {h j u k : PTm 1}

def responseTest (s : Family)
    (F U R m i j h b N X y v d W J D I H P Q t a : PTm 1) :=
  let V := filledResponse (matrix F b N) R m i b N X
  (s.program.withRates rates).test I H (observationInput t a W J D y i j h U v) d
    (read s.projection i j h U v) b P Q (read s.radius i j h U v)
    (read s.precision i j h U v) V a

theorem packet_tests (s : Family) (c : PTm 2) (F R S m i b N G X w r y v d W J D I H P Q : PTm 1)
    (hh : lt h u ∈ theory M z) (hj : lt j k ∈ theory M z) :
    let U := cell (packets c R S m G w u k r) h j
    (∀ t, lt t G ∈ theory M z → ∀ a, lt a X ∈ theory M z →
      s.responseTest F U (Foundations.MasterCertificate.entry (cell R h j) t) m i j h b N X y v d W J D I H P Q t a ∈ theory M z) →
    s.testsAt M z F U m i j h b N G X y v d W J D I H P Q := by
  intro U checks t ht a ha
  ipra_derive [hh,hj,test := checks t ht a ha]
  dsimp only [U]
  ipra_rw [packet_path c (matrix F b N) R S m i b N G X w r t hh hj] using [subst_test]
  exact test

#print axioms packet_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
