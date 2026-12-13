import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksExtension

/-! The second action commutes with the generator because it
is a scalar multiple of a product of polynomials in that generator.
This also applies after replacing it by a rational representative. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjusted_central (c A D G V s m u : PTm n) :
    Γ ⊢[PRAAx] central A (adjusted c A D G V s m u) s := by
  have h (H : PTm n) : Γ ⊢[PRAAx] mapped A (value A H s m) (value A H s m) s s :=
    value_central _ _ _ _
  have t := compose (same_refl _ _ _) (h D) (change_power _ _ _ _ _ u (h G))
  exact scale_central _ (compose (same_refl _ _ _) t (h V))

theorem scaled_model (c A W D G V s m u : PTm n)
    (z : Γ ⊢[PRAAx] same (factors (lift A s) D G V s m u) (lift W s) s s) :
    Γ ⊢[PRAAx] same (adjusted c (lift A s) D G V s m u) (lift (dilate c W s) s) s s :=
  chain (matScale_congr (.eqRefl _) z) (flip (lifted_dilation _ _ _))

theorem commutation (c A W D G V s m u : PTm n)
    (z : Γ ⊢[PRAAx] same (factors (lift A s) D G V s m u) (lift W s) s s) :
    Γ ⊢[PRAAx] commutes (dilate c W s) (lift A s) s := by
  have e := scaled_model c _ _ _ _ _ _ _ _ z
  exact chain (pre _ _ (flip e))
    (chain (adjusted_central _ _ _ _ _ _ _ _) (post _ _ e))

#print axioms adjusted_central
#print axioms scaled_model
#print axioms commutation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
