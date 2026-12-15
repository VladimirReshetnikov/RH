import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathCoefficients

/-! A common expansion for each input column yields an expansion for
the full product. The remaining checks are the exponent code for one
choice word and its coefficient cost. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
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

theorem atom_sum_row (g : Generated M x) (C P V : PTm 3) (L h d : PTm 1)
    (mono : ∀ w, lt w (pw L h) ∈ theory M x →
      (pickProduct P L h w (pairT d (var 0)) ≐ inst3 V d w (var 0)) ∈ theory M x) :
    (pickSum (atomTerms C P) L h (pairT d (var 0)) ≐
      RationalFiniteFubini.row (TerminalJetChain.second (atomCoefficients C L h) V) d (pw L h) (var 0))
        ∈ theory M x := by
  refine sample_sum_eq g _ _ _ _ _ ?_
  intro w hw
  have ctx := prepend (mono w hw) (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  refine (pick_body_at _ _ _ _ _).eqTrans
    ((atom_terms_product _ _ _ _ _ d (var 0)).eqTrans (Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm))
  rw [TerminalJetChain.second_at,atom_coefficients_at]
  exact (multiply_congr (.eqRefl _) (item ctx 0)).eqTrans (multiply_commutative _ _)

theorem atom_polynomial_of_rows (g : Generated M x) (T u i : PTm 1) (f : PTm 3) (h : PTm 1)
    (C P : PTm 3) (L R : PTm 1) (E : PTm 2)
    (eval : ∀ d, lt d (Blend.size a) ∈ theory M x →
      ∀ q, lt q h ∈ theory M x → (inst3 f d q (var 0) ≐
        RationalFiniteFubini.row (atomTerms C P) q L (pairT d (var 0))) ∈ theory M x)
    (mono : ∀ d, lt d (Blend.size a) ∈ theory M x →
      ∀ w, lt w (pw L h) ∈ theory M x →
        (pickProduct P L h w (pairT d (var 0)) ≐
          inst3 (Blend.powers a.Q (Blend.side a) R E) d w (var 0)) ∈ theory M x)
    (paid : ∀ w, lt w (pw L h) ∈ theory M x →
      RationalPrimeDivisibility.valuationBound a.p u i (Blend.mass a T) (pickProduct C L h w (var 0)) ∈ theory M x) :
    a.atomPolynomial (theory M x) T u i f h := by
  refine ⟨R,pw L h,atomCoefficients C L h,E,?_,?_⟩
  · intro d hd
    have e := atom_sums_at g f (atomTerms C P) d h L (eval d hd)
    have r := atom_sum_row g C P (Blend.powers a.Q (Blend.side a) R E) L h d (mono d hd)
    have ctx := prepend e (prepend r (by simp [Uses] : Uses (theory M x) []))
    exact close (maximal M x) ctx ((item ctx 0).eqTrans (item ctx 1))
  intro w hw
  rw [atom_coefficients_at]
  exact paid w hw

#print axioms atom_sum_row
#print axioms atom_polynomial_of_rows

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
