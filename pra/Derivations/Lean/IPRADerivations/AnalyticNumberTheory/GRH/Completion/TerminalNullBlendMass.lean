import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendRecords

/-! It suffices to check the original local determinants and selected label weights, independent of the interpolation grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_of_representation value_multiply)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalFiniteProduct (product_canonical qprod subst_qprod product_zero product_succ)
open RationalGaussianEmbedding (axis subst_axis axis_congr axis_multiply canonical_axis_roundtrip)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open TerminalInverseRank (prime_two)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianScalarDeterminant (scalarDet)
open GaussianPolynomialDeterminantTerms (cell)
open MinorSource (repeatSite records record_at)
open MinorSite (count)
open MinorSubst (factorAt subst_factorAt factorProduct subst_factorProduct)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def blocks (V G C : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ s : PTm 1, lt s a.Q ∈ Ω → ∀ j : PTm 1, lt j (count a.records s) ∈ Ω →
    block G C s (entry (entry V s) j) Ω

theorem mass_nonzero (g : Generated M x) (E V G C m b : PTm 1)
    (h : blocks a V G C (theory M x)) :
    nonzero (mass a (records a.records E V G C m a.Q b)) ∈ theory M x := by
  let T := records a.records E V G C m a.Q b
  have all : realNonzero (MinorAxis.factors T a.records a.Q) ∈ theory M x := by
    refine product_in_model g _ _ _ ?_
    intro s hs
    let r := count a.records s
    have localFactor : realNonzero (factorProduct G C (repeatSite s r) (entry V s) r) ∈ theory M x := by
      refine product_in_model g _ _ _ ?_
      intro j hj
      have ctx := prepend hj (prepend (block_product g _ _ _ _ (h s hs j hj))
        (by simp [Uses] : Uses (theory M x) []))
      exact close (maximal M x) ctx (realNonzero_congr
        (repeated_factor G C s (entry V s) r j (item ctx 0)) (item ctx 1))
    have ctx := prepend hs (prepend localFactor (by simp [Uses] : Uses (theory M x) []))
    exact close (maximal M x) ctx (realNonzero_congr ((MinorAxis.factor_at T a.records zero s).eqTrans
      (record_factor a.records E V G C m a.Q b s (item ctx 0))) (item ctx 1))
  have ctx := prepend all (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (item ctx 0).andE₂

#print axioms mass_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
