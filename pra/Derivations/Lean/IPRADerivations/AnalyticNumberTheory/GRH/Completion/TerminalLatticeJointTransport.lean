import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointTrace

/-! Change both operators by the same basis before reading a mixed
trace. A pair of commuting monic actions therefore gives local
integrality for the whole table. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedPAdicIntegrality (qIntegral qDivisibleTerms qDivisible_sum subst_qDivisible matIntegral_matId)
open SpreadMatrixTrace (tr diagonal diagonal_at trace_eq cyclic)
open SpreadCodedMatrixAlgebra (same_refl rightMap_canonical rightMap_id_left)
open TerminalLatticePolynomial (power subst_power power_zero power_succ inversePair mapped compose
  change_power recover)
open TerminalLatticeBlocks (inverse intertwine conjugate_integral common common_basis satisfiesMonic)
open TerminalLatticeSpan (commutes)
open TerminalIndexedMatrix (lift)
open RationalRowSpanGaussianEmbedding (matrix_shape)
open GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unchanged (C B A W U V r s i j : PTm n)
    (e : Γ ⊢[PRAAx] inversePair C B r s)
    (a : Γ ⊢[PRAAx] mapped C A U r s) (w : Γ ⊢[PRAAx] mapped C W V r s) :
    Γ ⊢[PRAAx] mixed U V r i j ≐ mixed A W s i j := by
  have k : Γ ⊢[PRAAx] mapped C (word A W s i j) (word U V r i j) r s :=
    compose (same_refl _ _ _) (change_power _ _ _ _ _ i a) (change_power _ _ _ _ _ j w)
  have h := recover e k (rightMap_canonical _ _ _ _ _)
  refine (trace_eq h).eqSymm.eqTrans ((cyclic _ _ _ _).eqTrans ?_)
  exact trace_eq (chain (flip (assoc _ _ _ _ _ _ _))
    (chain (post _ _ e.andE₂) (rightMap_id_left _ _ _ (rightMap_canonical _ _ _ _ _))))

theorem on_lattice (p A W B s i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] common p A W B s) :
    Γ ⊢[PRAAx] qIntegral p (mixed (lift A s) (lift W s) s i j) := by
  unfold common at h
  ipra_rcases h as ⟨b,a,w⟩
  have sh := matrix_shape (Γ := Γ) B s s
  have d := scalar_det_nonzero_of_rank _ _ sh (TerminalLocalMinor.rank _ _ _ hp b)
  have e := inverse _ _ sh d
  refine qDivisible_congr _ _ (unchanged _ _ _ _ _ _ _ _ i j e
    (intertwine _ _ _ _ _ e) (intertwine _ _ _ _ _ e)) ?_
  exact integral_mixed _ _ _ _ _ _ hp (conjugate_integral _ _ _ _ hp sh d a)
    (conjugate_integral _ _ _ _ hp sh d w)

theorem of_monic (p A W s i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (k : Γ ⊢[PRAAx] commutes W (lift A s) s)
    (a : Γ ⊢[PRAAx] satisfiesMonic p A s) (w : Γ ⊢[PRAAx] satisfiesMonic p W s) :
    Γ ⊢[PRAAx] qIntegral p (mixed (lift A s) (lift W s) s i j) :=
  on_lattice _ _ _ _ _ _ _ hp (common_basis _ _ _ _ hp k a w)

#print axioms unchanged
#print axioms on_lattice
#print axioms of_monic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
