import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedConvolution

/-! A rational sum cannot hide one term whose valuation is strictly
smaller than all the others. First isolate that term after scaling. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalArithmetic (add negative multiply_guard)
open RationalAlgebra (add_commutative)
open RationalGaussianEmbedding (embed embed_add embed_negative embed_multiply)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalFiniteSum (sum subst_sum sum_succ sum_well_formed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open TerminalWeightedLocal (weighted subst_weighted)

def exceptAt (a : PTm 2) (p c j N x : PTm n) := Fm.all
  (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
    weighted (Syn.shift p) (Syn.shift c) (inst2 a (var 0) (Syn.shift x)))

ipra_subst exceptAt [subst_weighted,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem remove (p c x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] weighted p c (add x y)) (hx : Γ ⊢[PRAAx] weighted p c x) :
    Γ ⊢[PRAAx] weighted p c y := by
  refine TerminalLocalCoefficient.transfer _ ?_ (TerminalWeightedLocal.sum _ _ _ _ hp h
    (TerminalWeightedLocal.negate _ _ _ hp hx))
  refine canonical_equal_of_embedding _ _ (multiply_guard _ _) (multiply_guard _ _)
    ((embed_multiply _ _).eqTrans (Prf.eqTrans (qmul_congr (.eqRefl _) ?_) (embed_multiply _ _).eqSymm))
  refine Prf.eqTrans ?_ ((qadd_congr (embed_add _ _).eqSymm (embed_negative _).eqSymm).eqTrans
    (embed_add _ _).eqSymm)
  ipra_gauss_eq

private theorem initial (a : PTm 2) (p c j N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le j N)
    (h : Γ ⊢[PRAAx] exceptAt a p c j N x) :
    Γ ⊢[PRAAx] weighted p c (sum a j x) := by
  apply TerminalWeightedConvolution.fold _ _ _ _ _ hp
  unfold TerminalWeightedConvolution.terms
  ipra_enter [hi] with [hj,h] using [subst_exceptAt,subst_weighted,subst_inst2]
  ipra_specialize h at (var 0) as ok using [exceptAt,subst_weighted,subst_inst2]
  exact (ok.impE (le_trans hi hj)).impE (Common.ne_of_lt hi)

theorem isolate (a : PTm 2) (p c j N x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] exceptAt a p c j N x) :
    Γ ⊢[PRAAx] lt j N ⟶ weighted p c (sum a N x) ⟶ weighted p c (inst2 a j x) := by
  ipra_induct_upto N (by exact ⟨le_QF _ _,⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩⟩)
    using [subst_weighted,subst_sum,subst_inst2]
  · ipra_enter [bad]
    exact lt_zero_absurd _ bad
  · ipra_step [ih,hi] with [hp,h] using
      [subst_weighted,subst_sum,subst_inst2,Fermat.subst_prime,subst_exceptAt]
    ipra_enter [hj,hs] with [hp,h,hi,ih]
    ipra_rw [RationalFiniteSum.sum_succ] at hs
    ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hj)) as [ltj,eqj] with [hp,h,hi,ih,hs]
    · ipra_specialize h at (var 0) as hw with [hi,Prf.impI ((Common.ne_of_lt ltj).wk.impE Prf.hyp0.eqSymm)]
        using [exceptAt,subst_weighted,subst_inst2]
      ipra_rw [add_commutative] at hs
      exact (ih.impE ltj).impE (remove _ _ _ _ hp hs hw)
    · ipra_rw [eqj] at h
      ipra_rw [eqj]
      exact remove _ _ _ _ hp hs (initial _ _ _ _ _ _ hp (le_of_lt hi) h)

#print axioms isolate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
