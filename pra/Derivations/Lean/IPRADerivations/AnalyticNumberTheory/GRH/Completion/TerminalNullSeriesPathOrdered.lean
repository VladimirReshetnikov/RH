import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleOrdered

/-! Reduce the network polynomial requirement to the raw input matrix.
The polynomial obligation only concerns columns of the original tables,
including a possible repetition of the same source column. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_multiply subst_value)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (scalar)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
local notation "ν" => RationalPrimeValuation.value
open TerminalModelNumerals (Generated)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.ConciseIPRA
namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem ordered_of_atoms (g : Generated M x) (Y u D I : PTm 1) (W : PTm 2)
    (N : PTm 1) (X : PTm 2) (c F J : PTm 1) (B : PTm 2) (m k r H : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (poly :
      let R := succ (H*N+k)
      let A := a.sampleGammas N X c F m
      let K := linearSamples a.p D I W N A J B m R k r H
      ∀ s : PTm 1, lt s (seriesCount a.p N J m R H) ∈ theory M x →
        a.supportedCell (theory M x) K s →
        let i := cellOrder a.p N J m R H s
        let t := rem s (seriesStride a.p N J m R H)
        let f := atomRows (atomInputs a.p W N A J B m R k i t)
        (∀ q, lt q (atomCount a.p J m i) ∈ theory M x → atomSource (theory M x) W N A B m f q) →
        a.atomPolynomial (theory M x) Y u i f (atomCount a.p J m i)) :
    a.orderedCells (theory M x) Y u D I W N X c F J B m k r H := by
  intro s hs live
  let R := succ (H*N+k)
  let A := a.sampleGammas N X c F m
  refine a.atom_polynomial g Y u D I _ _ s _ _ hp
    (a.supported_product a.p D I W N A J B m R k r H s live) (poly s hs live ?_)
  exact a.supported_atom_source a.p D I W N A J B m R k r H s live

#print axioms ordered_of_atoms

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
