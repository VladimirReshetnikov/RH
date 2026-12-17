import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdempotentCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorBlock
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorIdempotent

/-! # Descend idempotents through a congruence on one tensor factor -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalBlockRank (regular_comm)
open RationalImageProjector (connected trivialIdempotent subst_trivialIdempotent)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation (bound subst_bound commute_of_congruence)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg
  blockMetric subst_blockMetric regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E F a b L P h k y : PTm n}

def blockResidue (p F P h k y : PTm n) :=
  bound p (matSub P (blockMetric (regRep F k y) h k) (h*k) (h*k)) (h*k) (h*k) (ZT.ofNat one)

ipra_subst blockResidue [subst_bound,subst_matSub,subst_blockMetric,subst_regRep]

def hasResidue (p F P h k : PTm n) :=
  Fm.ex (blockResidue (Syn.shift p) (Syn.shift F) (Syn.shift P) (Syn.shift h) (Syn.shift k) (var 0))

ipra_subst hasResidue [subst_blockResidue,RationalMatrixAlgebra.subst_up_shift]

def allResidues (p E F a b h k : PTm n) :=
  let T := tensorBasis E F h k
  let u := simpleTensor a b h k
  Fm.all (inRegAlg (Syn.shift T) (Syn.shift u) (Syn.shift (h*k)) (var 0) ⟶
    idempotent (var 0) (Syn.shift (h*k)) ⟶
    hasResidue (Syn.shift p) (Syn.shift F) (var 0) (Syn.shift h) (Syn.shift k))

ipra_subst allResidues [subst_tensorBasis,subst_simpleTensor,subst_inRegAlg,subst_idempotent,
  subst_hasResidue,RationalMatrixAlgebra.subst_up_shift]

theorem descend (hp : Γ ⊢[PRAAx] prime p) (pos : Γ ⊢[PRAAx] le one (h*k))
    (s : Γ ⊢[PRAAx] isCommRatAlg E a h) (f : Γ ⊢[PRAAx] isRatField F b k)
    (inv : Γ ⊢[PRAAx] matEq (matMul L a one h one) (identityMat one) one one)
    (reg : Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) P)
    (e : Γ ⊢[PRAAx] idempotent P (h*k)) (near : Γ ⊢[PRAAx] blockResidue p F P h k y) :
    Γ ⊢[PRAAx] trivialIdempotent P (h*k) := by
  have ap := regular_comm (tensor_commutative s f.andE₁ pos) (right_regular y s f.andE₁ pos) reg
  have comm := commute_of_congruence hp near e ap
    (block_commutes (regRep F k y) (matMul a L h one h) h k)
  exact trivial_block f e (restrict_block s pos inv reg comm)

theorem residue_at (all : Γ ⊢[PRAAx] allResidues p E F a b h k)
    (reg : Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) P)
    (e : Γ ⊢[PRAAx] idempotent P (h*k)) :
    Γ ⊢[PRAAx] hasResidue p F P h k := by
  ipra_elim all at P with [reg,e] using [allResidues,subst_inRegAlg,subst_idempotent,
    subst_tensorBasis,subst_simpleTensor,subst_hasResidue]

theorem connected_tensor (hp : Γ ⊢[PRAAx] prime p) (pos : Γ ⊢[PRAAx] le one (h*k))
    (s : Γ ⊢[PRAAx] isCommRatAlg E a h) (f : Γ ⊢[PRAAx] isRatField F b k)
    (inv : Γ ⊢[PRAAx] matEq (matMul L a one h one) (identityMat one) one one)
    (all : Γ ⊢[PRAAx] allResidues p E F a b h k) :
    Γ ⊢[PRAAx] connected (tensorBasis E F h k) (simpleTensor a b h k) (h*k) := by
  unfold connected
  ipra_enter [reg,e] with [hp,pos,s,f,inv,all] using [subst_prime,subst_isCommRatAlg,subst_isRatField,
    subst_matEq,subst_matMul,subst_identityMat,subst_inRegAlg,subst_tensorBasis,subst_simpleTensor,
    subst_idempotent,subst_trivialIdempotent,subst_allResidues]
  have ex := residue_at all reg e
  unfold hasResidue at ex
  ipra_rcases ex as ⟨near⟩ with [hp,pos,s,f,inv,reg,e] using [subst_prime,subst_isCommRatAlg,
    subst_isRatField,subst_matEq,subst_matMul,subst_identityMat,subst_inRegAlg,subst_tensorBasis,
    subst_simpleTensor,subst_idempotent,subst_trivialIdempotent,subst_blockResidue]
  exact descend hp pos s f inv reg e near

#print axioms descend
#print axioms connected_tensor

end LeanProofs.IPRA.Analysis.RationalMetricGraph
