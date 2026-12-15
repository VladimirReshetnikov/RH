import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernelScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleLive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentIntegral
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.InverseValuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentShared

/-! Transport a polynomial for the original cells to the sampled
record scalars. The coefficient prices include the valuation of the
shared fraction before division. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalKernel (sample_scaled_at sample_scaled_row)
open RationalPrimeDivisibility (cellPrice cell_price_covers)
open RationalPrimeValuation (nonzero)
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
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def supportedCell (Ω : Set (Fm PTm 1)) (K : PTm 3) (s : PTm 1) : Prop :=
  ∃ i : PTm 1, lt i (Blend.size a) ∈ Ω ∧ neg (inst3 K i s (var 0) ≐ scalarZero) ∈ Ω

def cellPolynomial (Ω : Set (Fm PTm 1)) (T u : PTm 1) (K : PTm 3) (s f : PTm 1) : Prop :=
  ∃ (R L : PTm 1) (B E : PTm 2),
    (∀ i : PTm 1, lt i (Blend.size a) ∈ Ω →
      (inst3 K i s (var 0) ≐ RationalFiniteFubini.row
        (TerminalJetChain.second B (Blend.powers a.Q (Blend.side a) R E)) i L (var 0)) ∈ Ω) ∧
    (∀ j : PTm 1, lt j L ∈ Ω →
      cellPrice a.p u (inst2 B j (var 0)) (Blend.mass a T) f ∈ Ω)

theorem live_polynomial (T u : PTm 1) (K : PTm 3) (s c f : PTm 1) (V : PTm 2)
    (hp : prime a.p ∈ theory M x)
    (inv : (multiply c f ≐ RationalGaussianEmbedding.scalarOne) ∈ theory M x)
    (read : ∀ i : PTm 1, lt i (Blend.size a) ∈ theory M x →
      (powerScalar (entry (inst2 V i (var 0)) s) ≐ multiply (inst3 K i s (var 0)) c) ∈ theory M x)
    (raw : a.cellPolynomial (theory M x) T u K s f) :
    Blend.polynomialColumn a T u V s (theory M x) := by
  obtain ⟨R,L,B,E,eval,paid⟩ := raw
  have nil : Uses (theory M x) [] := by simp [Uses]
  refine ⟨R,L,multiply (Syn.shift c) B,E,?_,?_⟩
  · intro i hi
    have ctx := prepend (read i hi) (prepend (eval i hi) nil)
    exact close (maximal M x) ctx ((item ctx 0).eqTrans
      ((multiply_congr (item ctx 1) (.eqRefl _)).eqTrans (sample_scaled_row c B _ _ _)))
  intro j hj
  rw [sample_scaled_at]
  have ctx := prepend hp (prepend inv (prepend (paid j hj) nil))
  exact close (maximal M x) ctx (cell_price_covers _ _ _ _ _ _ (item ctx 0) (item ctx 1) (item ctx 2))

#print axioms live_polynomial

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
