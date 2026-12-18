import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanCharacters
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Projected moments of one commuting test per regular span

The two operators need only commute with their own group actions.
Compare their projected powers at the origins through a common
cutoff. This does not require a multiplication table for the tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalCyclicAction (commute_power power subst_power sameProjectedTraces subst_projectedTrace)
open RationalMatrixAlgebra (matMul matEq_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem preserves_power {U : PTm 2} {A N m y : PTm n} (j : PTm n)
    (h : Γ ⊢[PRAAx] preserves U A N m y) :
    Γ ⊢[PRAAx] preserves U (power A m j) N m y := by
  unfold preserves
  ipra_enter [hg] with [h] using [subst_preserves,subst_power]
  exact matEq_symm (commute_power _ (matEq_symm (preserves_at h hg)))

namespace Regular.Span

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (subst_args subst_total)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (selectedRank subst_reader)
open RationalMatrixAlgebra (subst_identityMat)
open RationalOrthogonalBasis (subst_absorbBasis subst_absorbRank)

variable (a b : Span n) {U V P Q k : PTm n}

def powerOrigins (U P j : PTm n) :=
  a.originTrace (matMul (power U a.target j) P a.target a.target a.target)

def matchingPowers (U P V Q k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ rationalEq
    (a.shifted.powerOrigins (Syn.shift U) (Syn.shift P) (succ (var 0)))
    (b.shifted.powerOrigins (Syn.shift V) (Syn.shift Q) (succ (var 0))))

theorem projected_of_origins
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (hq' : Γ ⊢[PRAAx] le two b.q) (hp' : Γ ⊢[PRAAx] le two b.p)
    (size : Γ ⊢[PRAAx] a.N ≐ b.N)
    (op : Γ ⊢[PRAAx] preserves actions U a.N a.target a.actionCode)
    (proj : Γ ⊢[PRAAx] preserves actions P a.N a.target a.actionCode)
    (op' : Γ ⊢[PRAAx] preserves actions V b.N b.target b.actionCode)
    (proj' : Γ ⊢[PRAAx] preserves actions Q b.N b.target b.actionCode)
    (same : Γ ⊢[PRAAx] a.matchingPowers b U P V Q k) :
    Γ ⊢[PRAAx] sameProjectedTraces U P a.target V Q b.target k := by
  unfold sameProjectedTraces
  unfold matchingPowers at same
  ipra_enter [hi] with [hq,hp,hq',hp',size,op,proj,op',proj'] using [actionCode,
    columnActionCode,reader,basis,target,table,rows,cols,N,args,selectedRank,
    subst_absorbBasis,subst_absorbRank,subst_identityMat,subst_kernel,subst_reader,subst_total,
    subst_args,subst_data,RationalInvariantSubspace.subst_data,subst_preserves,subst_rationalEq,
    subst_projectedTrace]
  exact rationalEq_of_eq (a.shifted.equal_projected b.shifted hq hp hq' hp' size
    (preserves_power (succ (var 0)) op) proj (preserves_power (succ (var 0)) op') proj'
    (same.allOpen.wk.impE hi))

open GaussianRationalSyntheticBounds (subst_natCode)
open RationalArgmin (rationalEq_congr)
open RationalCyclicAction (equal_dimensions restricted subst_restricted determinant_of_projected_traces)
open RationalDivision (multiply_rationalEq_congr)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

theorem determinant_of_origins {J L T r J' L' T' s : PTm n}
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (hq' : Γ ⊢[PRAAx] le two b.q) (hp' : Γ ⊢[PRAAx] le two b.p)
    (size : Γ ⊢[PRAAx] a.N ≐ b.N)
    (op : Γ ⊢[PRAAx] preserves actions U a.N a.target a.actionCode)
    (proj : Γ ⊢[PRAAx] preserves actions P a.N a.target a.actionCode)
    (op' : Γ ⊢[PRAAx] preserves actions V b.N b.target b.actionCode)
    (proj' : Γ ⊢[PRAAx] preserves actions Q b.N b.target b.actionCode)
    (left : Γ ⊢[PRAAx] restricted U P J L T a.target r)
    (right : Γ ⊢[PRAAx] restricted V Q J' L' T' b.target s)
    (constant : Γ ⊢[PRAAx] rationalEq (a.originTrace P) (b.originTrace Q))
    (same : Γ ⊢[PRAAx] a.matchingPowers b U P V Q r) :
    Γ ⊢[PRAAx] r ≐ s ⋏ rationalEq (determinant T r) (determinant T' s) := by
  have dim := equal_dimensions left right (rationalEq_of_eq
    ((a.trace_formula hq hp proj).eqTrans (Prf.eqTrans
      (multiply_rationalEq_congr constant (rationalEq_of_eq (by ipra_rw [size] using [subst_natCode])))
      (b.trace_formula hq' hp' proj').eqSymm)))
  refine .andI dim ?_
  ipra_rw [dim.eqSymm] at right using [subst_restricted]
  ipra_rw [dim.eqSymm] using [subst_rationalEq,subst_determinant]
  exact determinant_of_projected_traces left right
    (a.projected_of_origins b hq hp hq' hp' size op proj op' proj' same)

#print axioms determinant_of_origins
#print axioms preserves_power
#print axioms projected_of_origins

end Regular.Span

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
