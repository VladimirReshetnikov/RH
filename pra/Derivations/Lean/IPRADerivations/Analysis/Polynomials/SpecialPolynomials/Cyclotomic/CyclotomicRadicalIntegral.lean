import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerStructureTable
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalOutput
import IPRADerivations.Foundations.SequenceDefaults

/-! # Integral structure constants of the two power tables -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion
  (integerRows subst_integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr entry_zero)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect)
open RationalStructureTable (integerColumns table_integer)
open RationalSupMetric (subst_denominatorOf)
open private body body_at from
  IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalMultiplication

variable {n : ℕ} {Γ : List (Fm PTm n)} {N P A d : PTm n}

theorem integer_multiplication (hP : Γ ⊢[PRAAx] le one P)
    (a : Γ ⊢[PRAAx] integerRows A (phi P) zero) (dim : Γ ⊢[PRAAx] d ≐ N * phi P) :
    Γ ⊢[PRAAx] integerBasis (multiplication N P A d) d := by
  apply table_integer
  unfold integerColumns
  ipra_enter [hi,hk] with [hP,a,dim] using
    [subst_integerRows,subst_integerRect,subst_inst3,subst_pairT,phi]
  ipra_scope [i,k] sh _
  ipra_rw [body_at (sh N) (sh P) (sh A) (sh d) i k] using [subst_integerRect]
  exact integer_output hP a dim hi hk

/-- An empty coefficient list supplies a valid unused radicand in degree one. -/
theorem integer_empty (h : PTm n) : Γ ⊢[PRAAx] integerRows zero h zero := by
  rw [RationalPowerColumn.integerRows_eq]
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_denominatorOf,subst_cell]
  ipra_scope [i,j] _ Δ
  have z := (entry_congr (entry_zero (Γ := Δ) i) (.eqRefl j)).eqTrans (entry_zero j)
  exact congrSucc ((congrSnd z).eqTrans (by
    have e : Δ ⊢[PRAAx] zero ≐ pairT zero zero := by unfold pairT; ipra_ring
    exact e.sndE))

theorem integer_cyclotomic (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] integerBasis (multiplication one P zero (phi P)) (phi P) :=
  integer_multiplication hP (integer_empty _) (one_mul _).eqSymm

#print axioms integer_multiplication
#print axioms integer_empty
#print axioms integer_cyclotomic

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
