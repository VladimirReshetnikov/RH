import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorApproximation

/-! # Residues of regular idempotents at a ramified tensor step -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open RationalBlockRank (regular_comm)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg inRegAlg_sub stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S T E F a b h k d i j P L : PTm n}

theorem idempotent_approximation (args : Γ ⊢[PRAAx] ramified p S T E F a b h k d i j)
    (reg : Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) P)
    (idem : Γ ⊢[PRAAx] idempotent P (h*k)) :
    Γ ⊢[PRAAx] hasApprox p S F P h k := by
  have rad := tensor_radical args
  unfold ramified at args
  ipra_rcases args as ⟨hp,pos,s,t,rt,_,_,nil,_,_,_,_,_,all⟩
  exact approx_at all reg (idempotent_bound hp (tensor_commutative s t pos) rad rt nil reg idem)

/-- The same approximation first descends through the denominators of P,
then gives a nilpotent difference from a repeated block. -/
theorem allResidues_of_ramified (args : Γ ⊢[PRAAx] ramified p S T E F a b h k d i j)
    (inv : Γ ⊢[PRAAx] matEq (matMul L a one h one) (identityMat one) one one) :
    Γ ⊢[PRAAx] allResidues p E F a b h k := by
  unfold allResidues
  ipra_enter [reg,idem] with [args,inv] using [subst_ramified,subst_matEq,subst_matMul,
    subst_identityMat,subst_inRegAlg,subst_tensorBasis,subst_simpleTensor,subst_idempotent,
    subst_hasResidue]
  have ex := idempotent_approximation args reg idem
  unfold hasApprox at ex
  ipra_rcases ex as ⟨near⟩ with [args,inv,reg,idem] using [subst_ramified,subst_matEq,subst_matMul,
    subst_identityMat,subst_inRegAlg,subst_tensorBasis,subst_simpleTensor,subst_idempotent,
    subst_hasResidue,subst_approximation]
  unfold ramified at args
  ipra_rcases args as ⟨hp,pos,s,t,rt,st,ts,nil,_,_,_,_,_,_⟩
  have comm := regular_comm (tensor_commutative s t pos) rt
    (inRegAlg_sub reg (right_regular (var 0) s t pos))
  exact residue_of_nilpotent hp pos s t inv reg idem (nilpotent_of_multiple hp st ts nil comm
    (RationalBlockTriangular.wellFormedRect_matAdd _ _ _ _) near.andE₂)

theorem TraceOrder.residues_of_ramified {A B : TraceOrder n} (pos : Γ ⊢[PRAAx] le one A.dim)
    (unit : A.a = stdCol A.dim zero)
    (args : Γ ⊢[PRAAx] ramified p S T A.E B.E A.a B.a A.dim B.dim d i j) :
    Γ ⊢[PRAAx] A.residues B p := by
  have inv := first_retraction pos
  rw [← unit] at inv
  exact allResidues_of_ramified args inv

#print axioms idempotent_approximation
#print axioms allResidues_of_ramified
#print axioms TraceOrder.residues_of_ramified

end LeanProofs.IPRA.Analysis.RationalMetricGraph
