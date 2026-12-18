import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPowerAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedMultiplicationMatrix
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RatioPowers

/-! # A signed prime multiplier for powers in a monic quotient

A local multiplier clearing the coefficients of U also clears the
multiplication matrix. Raise both to the required power and recover
the new coefficients from the column corresponding to one. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedChange

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (product_denominator_positive)
open RationalGaussianEmbedding (embed_equal embed_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalWeightedLocal (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transfer (p c X Y : PTm n) (e : Γ ⊢[PRAAx] rationalEq X Y)
    (h : Γ ⊢[PRAAx] weighted p c Y) : Γ ⊢[PRAAx] weighted p c X := by
  refine RationalIntegralBuffers.transfer _ ?_ h
  exact canonical_equal_of_embedding _ _ (normalize_well_formed _ _ (product_denominator_positive _ _))
    (normalize_well_formed _ _ (product_denominator_positive _ _)) ((embed_multiply _ _).eqTrans
      ((qmul_congr (.eqRefl _) (embed_equal _ _ e)).eqTrans (embed_multiply _ _).eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedChange

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open Primes (prime)
open RationalGaussianEmbedding (embed_eq_iff scalarOne)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalMonicAction (action subst_action)
open RationalSquareComposition (same lift subst_same subst_lift)
open RationalMonicIteration (iterate)
open RationalWeightedCompanion (rows subst_rows)
open TerminalWeightedScalar (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem digits {p c F U A m : PTm n}
    (e : Γ ⊢[PRAAx] same (action F U m) (lift A m) m)
    (int : Γ ⊢[PRAAx] matrix p c A m) :
    Γ ⊢[PRAAx] rows p c U m := by
  unfold rows
  ipra_enter [hi] with [e,int] using [subst_same,subst_action,subst_lift,subst_matrix]
  ipra_scope i sh Δ shifting [F,U,A,m]
  have h := slot_range m' i hi
  have hm := le_trans (Common.one_le_succ i) hi
  have t := (RationalMonicReadback.first_cell F' U' m' i hi).eqSymm.eqTrans
    ((RationalSquareComposition.get e h hm).eqTrans (matrix_lookup A' m' m' _ _ h hm))
  exact TerminalWeightedChange.transfer _ _ _ _ ((embed_eq_iff _ _).iffMp t)
    (TerminalWeightedScalar.get _ _ _ _ _ _ int h hm)

theorem weighted_iteration (p F U m a b j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hu : Γ ⊢[PRAAx] rowShape U m zero)
    (f : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m)
    (h : Γ ⊢[PRAAx] rows p (ratio p a b) U m) :
    Γ ⊢[PRAAx] rows p (ratio p (j*a) (j*b)) (iterate F U m scalarOne j) m := by
  have step := TerminalWeightedStandard.matrix _ _ _ _ _ hp hm hf hu f h
  have paid := TerminalWeightedPower.powered p _ _ m j hp step
  have e := TerminalLatticeAction.powered F U m j hm len hf hu
  unfold TerminalLatticeAction.law RationalMonicAction.power at e
  have d := digits e paid
  ipra_rw [RationalRatioPowers.raise_ratio p a b j hp] at d using [subst_rows]
  exact d

#print axioms digits
#print axioms weighted_iteration

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

namespace LeanProofs.IPRA.Analysis.RationalWeightedIteration

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedChange (transfer)
export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit (digits weighted_iteration)

end LeanProofs.IPRA.Analysis.RationalWeightedIteration
