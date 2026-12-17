import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorPrime

/-! # Ramification tests on just the factor to be adjoined -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalBlockRank (regular_comm)
open RationalGaussianEmbedding (scalarOne)
open RationalLocalDefect (integralRect_subMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (stdCol inRegAlg)

namespace TraceOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : TraceOrder n} {p S T L d i j : PTm n}

def unitBound (A : TraceOrder n) (p : PTm n) :=
  bound p A.a A.dim one (ZT.ofNat zero)

theorem unit_standard (hp : Γ ⊢[PRAAx] prime p) (pos : Γ ⊢[PRAAx] le one A.dim)
    (unit : A.a = stdCol A.dim zero) : Γ ⊢[PRAAx] A.unitBound p := by
  unfold unitBound
  rw [unit]
  refine of_integral hp (integralRect_subMat _ _ _ _ _ _ _ _ ?_ ?_
    (integralRect_identityMat p A.dim hp))
  · ipra_le!
  · ipra_le! with [pos]

theorem unit_tensor (hp : Γ ⊢[PRAAx] prime p) (pos : Γ ⊢[PRAAx] le one (A.dim*B.dim))
    (a : Γ ⊢[PRAAx] A.unitBound p) (b : Γ ⊢[PRAAx] B.unitBound p) :
    Γ ⊢[PRAAx] (A.tensor B).unitBound p := by
  have val := tensor_zero_right hp a b
  ipra_rw [one_mul (one : PTm n)] at val using [subst_bound]
  exact of_equal hp (simple_vector _ _ pos) val

def ramifiedFactor (A : TraceOrder n) (p S T L d i j : PTm n) :=
  let h := A.dim
  inRegAlg A.E A.a h S ⋏ inRegAlg A.E A.a h T ⋏ primeMultiple p S T h ⋏
  nilpotentAt p T h d ⋏ integralRect p S h h ⋏ lt i h ⋏ lt j h ⋏
  rationalEq (cell S i j) scalarOne ⋏ integralRect p L one h ⋏
  bound p (matSub S (matMul S (matMul A.a L h one h) h h h) h h) h h (ZT.ofNat one)

theorem residues_of_factor (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] A.valid) (b : Γ ⊢[PRAAx] B.valid)
    (unit : A.a = stdCol A.dim zero) (ub : Γ ⊢[PRAAx] B.unitBound p)
    (red : Γ ⊢[PRAAx] reducedAt p B.E B.dim) (fac : Γ ⊢[PRAAx] A.ramifiedFactor p S T L d i j) :
    Γ ⊢[PRAAx] A.residues B p := by
  unfold ramifiedFactor at fac
  ipra_rcases fac as ⟨rs,rt,st,nil,is,hi,hj,oneCell,il,low⟩
  have pos := Common.one_le_mul A.dim B.dim a.andE₁ b.andE₁
  have s := a.andE₂.andE₁.andE₁
  have t := b.andE₂.andE₁.andE₁
  have ts : Γ ⊢[PRAAx] primeMultiple p T S A.dim := matEq_trans (regular_comm s rt rs) st
  have u := unit_tensor hp pos (unit_standard hp a.andE₁ unit) ub
  have all := allApprox_of_projection hp s t pos a.andE₂.andE₂.andE₁ b.andE₂.andE₂.andE₁ rs il u low
  apply residues_of_ramified (S := S) (T := leftTensor T A.dim B.dim) (d := d) (i := i) (j := j)
    a.andE₁ unit
  unfold ramified
  exact .andI hp (.andI pos (.andI s (.andI t (.andI (left_regular s t pos rt)
    (.andI (leftTensor_prime _ st) (.andI (leftTensor_prime _ ts)
      (.andI (leftTensor_nilpotent _ hp nil) (.andI is (.andI hi (.andI hj
        (.andI oneCell (.andI red all))))))))))))

#print axioms unit_standard
#print axioms unit_tensor
#print axioms residues_of_factor

end TraceOrder

end LeanProofs.IPRA.Analysis.RationalMetricGraph
