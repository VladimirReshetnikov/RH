import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleEntry

/-! Express the combined scalar directly through the weighted
original cells. The column on the right contains no direction data,
charged quotients or masked records. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalArithmetic (multiply)
open TerminalJetExponential (coefficients)
open TerminalFillingKronecker (labelRange)
open GaussianRationalFubini (column_entry)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def networkCellColumn (D I L : PTm 1) (weights W : PTm 2) (N : PTm 1) (X : PTm 2)
    (c F J : PTm 1) (B : PTm 2) (m k r H s : PTm 1) :=
  let A := a.sampleGammas N X c F m
  let K := linearSamples a.p D I W N A J B m (succ (H*N+k)) k r H
  RationalFiniteFubini.column (TerminalJetChain.first weights K) s L (var 0)

def networkCellInverse (D I P N F J m k H T C s : PTm 1) :=
  columnInverse a.p (pw a.p a.J) D I N J m (succ (H*N+k)) k H
    (a.gradeGrid D I F T m N) (a.pairingGrid P F T m N) C s

theorem network_sample_column (g : Generated M x) (D I P L : PTm 1) (weights W : PTm 2)
    (N : PTm 1) (X : PTm 2) (c F J : PTm 1) (B : PTm 2) (m k r H T C : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (data : ∀ i : PTm 1, lt i L ∈ theory M x →
      a.networkSampleData (theory M x) D I P (inst2 W i (var 0)) N (inst2 X i (var 0))
        c F J (inst2 B i (var 0)) m k T C)
    (s : PTm 1) (hs : lt s (seriesCount a.p N J m (succ (H*N+k)) H) ∈ theory M x) :
    let V := a.networkSampleProgram D I P W N X c F J B m k r H T C
    let S := seriesCount a.p N J m (succ (H*N+k)) H
    (columnScalar (sampleMatrix weights V (Syn.shift S)) L (var 0) s ≐
      multiply (a.networkCellColumn D I L weights W N X c F J B m k r H s)
        (a.networkCellInverse D I P N F J m k H T C s)) ∈ theory M x := by
  intro V S
  let K := linearSamples a.p D I W N (a.sampleGammas N X c F m) J B m (succ (H*N+k)) k r H
  refine column_ratio g weights V (Syn.shift S) K L (var 0) s _ ?_
  intro i hi
  exact a.network_slot_scalar g D I P L W N X c F J B m k r H T C hp hD perm hf data i s hi hs

#print axioms network_sample_column

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
