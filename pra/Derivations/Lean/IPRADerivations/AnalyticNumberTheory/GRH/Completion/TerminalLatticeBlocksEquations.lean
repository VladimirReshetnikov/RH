import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksCentral

/-! Convert monic relations on the two rational operators directly
to the basis input of the determinant argument. Neither a local
coordinate change nor a commutator is supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra (same_refl matScale_congr)
open TerminalLatticePolynomial (central value value_central compose change_power scale_central mapped
  adjusted factors)
open TerminalIndexedMatrix (lift)
open TerminalIndexSplit (dilate)
open TerminalLatticeKrylov (lifted_dilation)
open TerminalLatticeSpan (commutes)
open TerminalLatticeSpan (double)
open RationalRowSpanGaussianEmbedding (matrix_shape)
open GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stable_same {p B A Y s : PTm n} (e : Γ ⊢[PRAAx] same A Y s s)
    (h : Γ ⊢[PRAAx] stable p B Y s) : Γ ⊢[PRAAx] stable p B A s := by
  ipra_obtain w := h with [e] using [subst_same,subst_stable]
  exact preserve w.andE₁ (chain (post _ _ e) w.andE₂)

theorem monic_basis (p c A W D G V s m u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (z : Γ ⊢[PRAAx] same (factors (lift A s) D G V s m u) (lift W s) s s)
    (a : Γ ⊢[PRAAx] satisfiesMonic p A s)
    (y : Γ ⊢[PRAAx] satisfiesMonic p (dilate c W s) s) :
    Γ ⊢[PRAAx] basis p c D G V m u (lift A s) s := by
  let B := double p A (dilate c W s) s
  have h := common_basis _ _ _ _ hp (commutation c _ _ _ _ _ _ _ _ z) a y
  unfold common at h
  ipra_rcases h as ⟨e,g,v⟩
  refine of_lattice _ _ _ _ _ _ _ _ _ hp hs ?_
  exact choose_lattice _ _ _ _ _ _ _ _ _ (lift B s) (matrix_shape _ _ _)
    (scalar_det_nonzero_of_rank _ _ (matrix_shape _ _ _) (TerminalLocalMinor.rank _ _ _ hp e))
    g (stable_same (scaled_model c _ _ _ _ _ _ _ _ z) v)

#print axioms stable_same
#print axioms monic_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
