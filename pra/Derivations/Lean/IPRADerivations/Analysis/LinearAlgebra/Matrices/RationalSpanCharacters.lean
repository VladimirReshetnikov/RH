import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanOperators
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCharacters

/-! # Comparing projected characters on two regular spans

Compress the tests from relative-position kernels, and compare their
projected traces at the identity in each copy. The pairs of spans,
test kernels and projection matrices are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (subst_args subst_total)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (selectedRank subst_reader)
open RationalMatrixAlgebra (matMul subst_matMul subst_identityMat)
open RationalMatrixAverages (characters)
open RationalMatrixTraceAndProjectors (subst_matTrace)
open RationalOrthogonalBasis (subst_absorbBasis subst_absorbRank)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a b : Span n)
  {H K : PTm 2} {M P Q x y : PTm n}

def shifted : Span (n+1) :=
  ⟨a.K, Syn.shift a.m, Syn.shift a.k, Syn.shift a.d, Syn.shift a.f,
    Syn.shift a.z, Syn.shift a.q, Syn.shift a.p⟩

def projectedOrigins (H : PTm 2) (P i x : PTm n) :=
  a.originTrace (matMul (inst2 (operators H) i (a.operatorCode x)) P a.target a.target a.target)

def matchingOrigins (H K : PTm 2) (M P Q x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ rationalEq
    (a.shifted.projectedOrigins H (Syn.shift P) (var 0) (Syn.shift x))
    (b.shifted.projectedOrigins K (Syn.shift Q) (var 0) (Syn.shift y)))

theorem characters_of_origins
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (hq' : Γ ⊢[PRAAx] le two b.q) (hp' : Γ ⊢[PRAAx] le two b.p)
    (size : Γ ⊢[PRAAx] a.N ≐ b.N)
    (proj : Γ ⊢[PRAAx] preserves actions P a.N a.target a.actionCode)
    (proj' : Γ ⊢[PRAAx] preserves actions Q b.N b.target b.actionCode)
    (same : Γ ⊢[PRAAx] a.matchingOrigins b H K M P Q x y) :
    Γ ⊢[PRAAx] characters (operators H) (operators K) M P Q a.target b.target
      (a.operatorCode x) (b.operatorCode y) := by
  unfold characters
  unfold matchingOrigins at same
  ipra_enter [hi] with [hq,hp,hq',hp',size,proj,proj'] using [operatorCode,actionCode,columnActionCode,reader,basis,target,table,rows,cols,
    N,args,selectedRank,subst_absorbBasis,subst_absorbRank,subst_identityMat,subst_kernel,
    subst_reader,subst_total,subst_args,subst_data,RationalInvariantSubspace.subst_data,
    subst_preserves,subst_matMul,subst_matTrace,subst_rationalEq,subst_inst2]
  exact rationalEq_of_eq (a.shifted.equal_projected b.shifted hq hp hq' hp' size
    (a.shifted.operator_preserves H (var 0) (Syn.shift x) hq hp) proj
    (b.shifted.operator_preserves K (var 0) (Syn.shift y) hq' hp') proj' (same.allOpen.wk.impE hi))

#print axioms characters_of_origins

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span
