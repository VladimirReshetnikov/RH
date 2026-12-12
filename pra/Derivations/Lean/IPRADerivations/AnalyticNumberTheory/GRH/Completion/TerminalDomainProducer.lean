import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEulerConstant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRankProducer

/-! Both global ranks follow from the same integral-domain property
for the modulus, its nonzero constant coefficient, and nonvanishing
of the corrected element. Only the local basis ranks remain in
the prime tests. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open GaussianRationalHorner (qzero)
open RationalGaussianEmbedding (embed)
open TerminalCrossScalar (shaped)
open TerminalGramProducer (Rates)
open TerminalLocalHeight (Budget)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalQuotientKernel (zeroAt)
open TerminalQuotientDomain (domain)

namespace TerminalCorrectedGram.Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

def fieldTest := domain a.F a.degree
def constantTest := neg (embed (entry a.modulus (pred a.degree)) ≐ qzero)
def live (r : PTm n) := neg (zeroAt (a.H r) a.degree)

theorem euler_of_domain (hm : Γ ⊢[PRAAx] le one a.degree)
    (field : Γ ⊢[PRAAx] a.fieldTest) (c : Γ ⊢[PRAAx] a.constantTest) :
    Γ ⊢[PRAAx] a.eulerRank :=
  TerminalQuotientDomain.full a.F (TerminalEulerRows.element a.modulus a.degree) a.degree hm
    (sequence_length _ _ _) (shaped _ _) (TerminalEulerRows.shape _ _) field
    (TerminalEulerConstant.nonzero _ _ hm c)

theorem full_of_domain (r : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (field : Γ ⊢[PRAAx] a.fieldTest) (h : Γ ⊢[PRAAx] a.live r) :
    Γ ⊢[PRAAx] a.full r :=
  TerminalQuotientDomain.full a.F (a.H r) a.degree hm (sequence_length _ _ _) (shaped _ _)
    (a.input_at r hm).andE₂.andE₂ field h

end TerminalCorrectedGram.Data

namespace TerminalCorrectedProducer.Input

variable {Γ : List (Fm PTm 1)} (a : Input) (r : PTm 1) (s : SourceData) (b : Budget) (D : PTm 1)

theorem of_domain (z : Rates) (K J : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.field.degree) (hh : Γ ⊢[PRAAx] le one a.field.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.field.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (field : Γ ⊢[PRAAx] a.field.fieldTest) (c : Γ ⊢[PRAAx] a.field.constantTest)
    (live : Γ ⊢[PRAAx] a.field.live r)
    (pos : Γ ⊢[PRAAx] z.positive) (pay : Γ ⊢[PRAAx] a.affordable r b D z)
    (bounds : Γ ⊢[PRAAx] a.rankSamples r z K J) (places : Γ ⊢[PRAAx] a.localTests r s) :
    Γ ⊢[PRAAx] (a.data r s b D).sizes r :=
  a.of_ranks r s b D z K J hm hh hr hD (a.field.full_of_domain r hm field live)
    (a.field.euler_of_domain hm field c) pos pay bounds places

#print axioms of_domain

end TerminalCorrectedProducer.Input
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
