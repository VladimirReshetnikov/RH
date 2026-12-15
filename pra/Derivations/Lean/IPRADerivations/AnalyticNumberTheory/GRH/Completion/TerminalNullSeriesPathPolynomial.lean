import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernelScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathPrice

/-! It suffices to expand the raw product of fixed input columns.
Scale its coefficients by the exponential scalar only after summing
the matrix row. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalKernel (sample_scaled_at sample_scaled_row)
open RationalPrimeValuation (nonzero subst_nonzero value_multiply subst_value)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (scalar)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
local notation "ν" => RationalPrimeValuation.value
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.ConciseIPRA
namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def atomPolynomial (Ω : Set (Fm PTm 1)) (T u i : PTm 1) (f : PTm 3) (h : PTm 1) : Prop :=
  ∃ (R L : PTm 1) (B E : PTm 2),
    (∀ d : PTm 1, lt d (Blend.size a) ∈ Ω →
      (pathBlock f (var 0) d h ≐ RationalFiniteFubini.row
        (TerminalJetChain.second B (Blend.powers a.Q (Blend.side a) R E)) d L (var 0)) ∈ Ω) ∧
    (∀ j : PTm 1, lt j L ∈ Ω →
      atomPrice a.p u i (Blend.mass a T) (inst2 B j (var 0)) ∈ Ω)

theorem atom_polynomial (T u D I i : PTm 1) (K : PTm 3) (s : PTm 1)
    (f : PTm 3) (h : PTm 1) (hp : prime a.p ∈ theory M x)
    (eq : ∀ d, (inst3 K d s (var 0) ≐ multiply (scalar a.p D I i)
      (pathBlock f (var 0) d h)) ∈ theory M x)
    (poly : a.atomPolynomial (theory M x) T u i f h) :
    a.orderPolynomial (theory M x) T u D I i K s := by
  obtain ⟨R,L,B,E,eval,paid⟩ := poly
  have nil : Uses (theory M x) [] := by simp [Uses]
  let c := scalar a.p D I i
  refine ⟨R,L,multiply (Syn.shift c) B,E,?_,?_⟩
  · intro d hd
    have ctx := prepend (eq d) (prepend (eval d hd) nil)
    exact close (maximal M x) ctx ((item ctx 0).eqTrans ((multiply_commutative _ _).eqTrans
      ((multiply_congr (item ctx 1) (.eqRefl _)).eqTrans (sample_scaled_row c B _ _ _))))
  intro j hj
  dsimp only
  rw [sample_scaled_at]
  have ctx := prepend hp (prepend (paid j hj) nil)
  exact close (maximal M x) ctx (atom_price_scaled a.p u D I i _ _ (item ctx 0) (item ctx 1))

#print axioms atom_polynomial

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
