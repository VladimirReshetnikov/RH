import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalIdempotent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorRadical
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalApproximation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNilpotentResidue

/-! # Testing a radical ideal by reduction to the smaller tensor factor -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalBlockRank (regular_comm)
open RationalKroneckerProduct (integralRect_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg
  inRegAlg_mul inRegAlg_sub blockMetric subst_blockMetric regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S T E F a b h k d i j P y : PTm n}

def approximation (p S F P h k y : PTm n) :=
  integralRect p (regRep F k y) k k ⋏
  bound p (matMul (leftTensor S h k)
    (matSub P (blockMetric (regRep F k y) h k) (h*k) (h*k)) (h*k) (h*k) (h*k))
    (h*k) (h*k) (ZT.ofNat one)

ipra_subst approximation [subst_integralRect,subst_regRep,subst_bound,subst_matMul,
  subst_leftTensor,subst_matSub,subst_blockMetric]

def hasApprox (p S F P h k : PTm n) :=
  Fm.ex (approximation (Syn.shift p) (Syn.shift S) (Syn.shift F) (Syn.shift P)
    (Syn.shift h) (Syn.shift k) (var 0))

ipra_subst hasApprox [subst_approximation,RationalMatrixAlgebra.subst_up_shift]

/-- Modulo the generator, every integral element comes from the right factor. -/
def allApprox (p S E F a b h k : PTm n) :=
  let m := Syn.shift (h*k)
  Fm.all (inRegAlg (Syn.shift (tensorBasis E F h k)) (Syn.shift (simpleTensor a b h k)) m (var 0) ⟶
    bound (Syn.shift p) (var 0) m m (ZT.ofNat zero) ⟶
    hasApprox (Syn.shift p) (Syn.shift S) (Syn.shift F) (var 0) (Syn.shift h) (Syn.shift k))

ipra_subst allApprox [subst_inRegAlg,subst_tensorBasis,subst_simpleTensor,subst_bound,
  subst_hasApprox,RationalMatrixAlgebra.subst_up_shift]

theorem approx_at (all : Γ ⊢[PRAAx] allApprox p S E F a b h k)
    (reg : Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) P)
    (val : Γ ⊢[PRAAx] bound p P (h*k) (h*k) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] hasApprox p S F P h k := by
  ipra_elim all at P with [reg,val] using [allApprox,subst_inRegAlg,subst_tensorBasis,
    subst_simpleTensor,subst_bound,subst_hasApprox]

/-- T is the generator in the product and S acts on the first factor. -/
def ramified (p S T E F a b h k d i j : PTm n) :=
  prime p ⋏ le one (h*k) ⋏ isCommRatAlg E a h ⋏ isCommRatAlg F b k ⋏
  inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) T ⋏
  primeMultiple p (leftTensor S h k) T (h*k) ⋏ primeMultiple p T (leftTensor S h k) (h*k) ⋏
  nilpotentAt p T (h*k) d ⋏ integralRect p S h h ⋏ lt i h ⋏ lt j h ⋏
  rationalEq (cell S i j) scalarOne ⋏ reducedAt p F k ⋏ allApprox p S E F a b h k

ipra_subst ramified [subst_prime,subst_isCommRatAlg,subst_inRegAlg,subst_tensorBasis,
  subst_simpleTensor,subst_primeMultiple,subst_leftTensor,subst_nilpotentAt,subst_integralRect,
  subst_rationalEq,subst_cell,subst_scalarOne,subst_reducedAt,subst_allApprox]

theorem multiple_approx (args : Γ ⊢[PRAAx] ramified p S T E F a b h k d i j)
    (reg : Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) P)
    (u : Γ ⊢[PRAAx] integralRect p (matMul T P (h*k) (h*k) (h*k)) (h*k) (h*k)) :
    Γ ⊢[PRAAx] hasApprox p S F (matMul T P (h*k) (h*k) (h*k)) h k := by
  unfold ramified at args
  ipra_rcases args as ⟨hp,pos,s,t,rt,_,_,_,_,_,_,_,_,all⟩
  exact approx_at all (inRegAlg_mul (tensor_commutative s t pos).andE₁ rt reg) (of_integral hp u)

theorem tensor_radical (args : Γ ⊢[PRAAx] ramified p S T E F a b h k d i j) :
    Γ ⊢[PRAAx] radicalAt p (tensorBasis E F h k) (simpleTensor a b h k) T (h*k) := by
  unfold radicalAt
  ipra_enter [reg,u,v] with [args] using [subst_ramified,subst_inRegAlg,subst_tensorBasis,
    subst_simpleTensor,subst_integralRect,subst_matMul,subst_bound]
  have ex := multiple_approx args reg u
  unfold hasApprox at ex
  ipra_rcases ex as ⟨near⟩ with [args,reg,u,v] using [subst_ramified,subst_inRegAlg,
    subst_tensorBasis,subst_simpleTensor,subst_integralRect,subst_matMul,subst_bound,
    subst_approximation,ZT.subst_ofNat]
  unfold ramified at args
  ipra_rcases args as ⟨hp,pos,s,t,rt,st,_,_,is,hi,hj,unit,red,_⟩
  have alg := tensor_commutative s t pos
  have f := inRegAlg_mul alg.andE₁ rt reg
  have br := right_regular (var 0) s t pos
  refine radical_approximation hp st u v (regular_comm alg rt reg) ?_ (regular_comm alg f br)
    near.andE₂ (tensor_square_test hp red is hi hj unit near.andE₁)
  exact integralRect_matKron _ _ _ _ _ _ _ hp (integralRect_identityMat _ _ hp) near.andE₁

#print axioms tensor_radical

end LeanProofs.IPRA.Analysis.RationalMetricGraph
