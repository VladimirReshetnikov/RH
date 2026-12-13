import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleColumns

/-! The coefficient price for an order-i cell consists of its
exponential valuation and one factor of the prime per slot. It is
independent of the selected pairing and charge tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
local notation "ν" => RationalPrimeValuation.value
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
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def orderPolynomial (Ω : Set (Fm PTm 1)) (T u D I i : PTm 1) (K : PTm 3) (s : PTm 1) : Prop :=
  ∃ (R L : PTm 1) (B E : PTm 2),
    (∀ d : PTm 1, lt d (Blend.size a) ∈ Ω →
      (inst3 K d s (var 0) ≐ RationalFiniteFubini.row
        (TerminalJetChain.second B (Blend.powers a.Q (Blend.side a) R E)) d L (var 0)) ∈ Ω) ∧
    (∀ j : PTm 1, lt j L ∈ Ω →
      let y := inst2 B j (var 0)
      (nonzero y ⟶ zle (ν a.p (Blend.mass a T) + orderCost a.p D I i)
        (ZT.ofNat u + ν a.p y)) ∈ Ω)

theorem order_polynomial (T u D I i : PTm 1) (K : PTm 3) (s f : PTm 1)
    (e : ZT.eq (ν a.p f) (orderCost a.p D I i) ∈ theory M x)
    (raw : a.orderPolynomial (theory M x) T u D I i K s) :
    a.cellPolynomial (theory M x) T u K s f := by
  obtain ⟨R,L,B,E,eval,paid⟩ := raw
  refine ⟨R,L,B,E,eval,?_⟩
  intro j hj
  have use := prepend e (prepend (paid j hj) (by simp [Uses] : Uses (theory M x) []))
  apply close (maximal M x) use
  refine .impI (PolynomialBisection.zle_congr ?_ rfl ((item use 1).wk.impE Prf.hyp0))
  rw [ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq (item use 0).wk]

#print axioms order_polynomial

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
