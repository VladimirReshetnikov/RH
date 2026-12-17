import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedFirstMoment
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGreedyClearing

/-! # Testing a cyclic pool on a spanning family

A rectangular family of input columns of full row rank preserves the span.
Its rational right inverse is needed only for the span argument. Support is
preserved by any family, and a locally integral family preserves the local
clearing budget independently of its width. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalFullRankSolver

theorem factor_through_rows {X A W C m s k r : PTm n}
    (span : Γ ⊢[PRAAx] fullColumns (transpose W s k) k s)
    (factor : Γ ⊢[PRAAx] matEq (matMul X C m s r) A m r) :
    Γ ⊢[PRAAx] matEq (matMul (matMul X W m s k)
      (matMul (rightInverse W s k) C k s r) m k r) A m r := by
  let R := rightInverse W s k
  have back := matEq_trans (matEq_symm (matMul_assoc W R C s k s r))
    (matEq_trans (matMul_congr_left C s s r (right_inverse W s k span)) (matMul_id_left C s r))
  exact matEq_trans (matMul_assoc X W _ m s k r) (matEq_trans (matMul_congr_right X m s r back) factor)

end RationalFullRankSolver

namespace RationalCyclicAction

open RationalLocalInversion (scalarMat scaleMat)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalFullRankSolver (fullColumns rightInverse factor_through_rows)

theorem spanning_factor (P : PTm n) {H T A Z W ρ m s k i f : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T s f)
    (per : Γ ⊢[PRAAx] periodic T s i f)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat ρ Z m s) A m s)
    (span : Γ ⊢[PRAAx] fullColumns (transpose W s k) k s) :
    let Y := matMul (candidates P Z T m s f) W m s k
    let C := matMul (rightInverse W s k) (comparisonSection H T (scalarMat ρ s) s s i f) k s s
    Γ ⊢[PRAAx] matEq (matMul Y C m k s)
      (matMul P (matMul A (sourceProjection H T s f) m s s) m m s) m s :=
  factor_through_rows span (comparison_span P hs hp hi e per (scaled_columns T f eq))

#print axioms spanning_factor

end RationalCyclicAction

namespace RationalIndependentColumns

theorem inside_right_mul (W k : PTm n) {U : PTm 2} {P X N m s y : PTm n}
    (sub : Γ ⊢[PRAAx] inside U P X N m s y) :
    Γ ⊢[PRAAx] inside U P (matMul X W m s k) N m k y := by
  unfold inside
  ipra_enter [hg] with [sub] using [subst_inside,subst_matEq,subst_matMul,subst_inst2]
  ipra_scope g sh Δ shifting [P,X,W,m,s,k,y]
  have ea := matMul_assoc (Γ := Δ) (inst2 U g y') X' W' m' m' s' k'
  exact matEq_trans (matMul_congr_right P' m' m' k' (matEq_symm ea))
    (matEq_trans (fixes_right_mul W' k' (inside_at sub hg)) ea)

#print axioms inside_right_mul

end RationalIndependentColumns

namespace RationalLocalClearing

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalGreedySubspaceSelection (greedy199Param subst_greedy199Param translateBlockBody
  inst2_translateBlockBody)

theorem localBudget_right_mul {U : PTm 2} {p R G X W L N m s k y β : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (int : Γ ⊢[PRAAx] integralRect p W s k)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m s
      (greedy199Param G zero X m s y) β) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m k
      (greedy199Param G zero (matMul X W m s k) m k y) β := by
  unfold localBudget
  ipra_enter [hg] with [hp,int,cost] using [subst_prime,subst_integralRect,subst_localBudget,
    subst_clearCost,subst_matMul,subst_greedy199Param,subst_inst2]
  ipra_scope g sh Δ shifting [p,R,G,X,W,L,m,s,k,y]
  have h := local_at cost hg
  ipra_rw [inst2_translateBlockBody] at h using [subst_clearCost,subst_matMul]
  ipra_rw [inst2_translateBlockBody] using [subst_clearCost,subst_matMul]
  let V := inst2 U g y'
  have eq := matEq_trans (matMul_assoc (Γ := Δ) R' (matMul V X' m' m' s') W' L' m' s' k')
    (matMul_congr_right R' L' m' k' (matMul_assoc V X' W' m' m' s' k'))
  refine le_trans ?_ h
  exact le_congr (clearCost_congr_matEq p' _ _ L' k' hp eq) (.eqRefl _)
    (cost_integral_right p' _ W' L' s' k' hp int)

#print axioms localBudget_right_mul

end RationalLocalClearing

end LeanProofs.IPRA.Analysis
