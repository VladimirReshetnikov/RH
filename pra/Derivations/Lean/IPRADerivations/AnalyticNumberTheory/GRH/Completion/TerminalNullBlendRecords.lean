import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendBlocks

/-! Decode the common factor of each stored site and its repeated site address. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem record_factor (D E V G C m Q N s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] MinorAxis.factor (entry (records D E V G C m Q N) s) (count D s) ≐
      factorProduct G C (repeatSite s (count D s)) (entry V s) (count D s) := by
  have a := (MinorAxis.fields_at (Γ := Γ) zero (entry E s) G C m Q N (repeatSite s (count D s))
    (entry V s)).andE₂.andE₂
  have v := a.andE₂.andE₂.andE₂.andE₂.andE₂
  ipra_rw [record_at D E V G C m Q N s hs] using [MinorAxis.subst_factor]
  unfold MinorAxis.factor MinorSource.record
  ipra_rw [a.andE₁,a.andE₂.andE₁,v.andE₁,v.andE₂] using [subst_factorProduct]

theorem repeated_factor (G C s V r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] inst2 MinorSubst.factorBody j
      (MinorSubst.actionData zero zero G C zero (repeatSite s r) V) ≐ factorAt G C s (entry V j) := by
  have e : Γ ⊢[PRAAx] entry (repeatSite s r) j ≐ s := by
    refine (sequence_decode (var 1) hj).eqTrans ?_
    ipra_eval []
  refine (MinorSubst.factor_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [e] using [subst_factorAt]

#print axioms record_factor
#print axioms repeated_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
