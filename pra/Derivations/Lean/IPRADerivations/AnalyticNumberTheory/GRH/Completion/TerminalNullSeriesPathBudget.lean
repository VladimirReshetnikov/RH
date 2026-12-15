import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathWord

/-! Cost checking for the full coefficient expansion only requires
checking the original row coefficients and the sum of their bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (totalDegree)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)
open TerminalModelInstances (all_iff)
open GaussianRationalFubini (row_entry)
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

theorem atom_price_from_rows (g : Generated M x) (T u i : PTm 1) (C : PTm 3) (S L h : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (rows : ∀ q, lt q h ∈ theory M x → ∀ j, lt j L ∈ theory M x →
      atomCost a.p (inst3 C q j (var 0)) (entry S q) ∈ theory M x)
    (budget : zle (ν a.p (Blend.mass a T) + ZT.ofNat i)
      (ZT.ofNat u + ZT.ofNat (totalDegree S h)) ∈ theory M x)
    (w : PTm 1) (hw : lt w (pw L h) ∈ theory M x) :
    RationalPrimeDivisibility.valuationBound a.p u i (Blend.mass a T) (pickProduct C L h w (var 0)) ∈ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have terms : atomCosts a.p C S L h w (var 0) ∈ theory M x := by
    unfold atomCosts
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_atomCost,subst_inst3,subst_digit,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    intro q hq
    change lt q h ∈ theory M x at hq
    have ctx := prepend hw (prepend hq nil)
    exact rows q hq _ (close (maximal M x) ctx (pick_digit_bound L h w q (item ctx 0) (item ctx 1)))
  have ctx := prepend hp (prepend terms (prepend budget nil))
  apply close (maximal M x) ctx
  have bound := atom_cost_word _ _ _ _ _ _ _ (item ctx 0) (item ctx 1)
  exact .impI (PolynomialBisection.zle_trans (item ctx 2).wk
    (zle_add (zle_refl _) (bound.wk.impE Prf.hyp0)))

#print axioms atom_price_from_rows

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
