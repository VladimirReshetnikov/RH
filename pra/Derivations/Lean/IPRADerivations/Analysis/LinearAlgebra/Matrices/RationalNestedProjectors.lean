import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorPower
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentLoss

/-! # Differences and tensor powers of nested idempotents

An idempotent A contains C if AC = CA = C. In this case A − C is an
idempotent of rank rank(A) − rank(C), even for nonsymmetric matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalIndependentColumns (idempotent subst_idempotent split_count)
open RationalIdempotentBasis (rank trace)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matMul_sub_right matSub_congr_matEq
  matSub_self matSub_zero_right matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C m : PTm n}

def nested (A C m : PTm n) :=
  idempotent A m ⋏ idempotent C m ⋏
    matEq (matMul A C m m m) C m m ⋏ matEq (matMul C A m m m) C m m

ipra_subst nested [subst_idempotent,subst_matEq,subst_matMul]

theorem nested_power (f : PTm n) (h : Γ ⊢[PRAAx] nested A C m) :
    Γ ⊢[PRAAx] nested (power A m f) (power C m f) (pw m f) := by
  unfold nested at h
  ipra_rcases h as ⟨a,c,l,r⟩
  exact .andI (power_idempotent f a) (.andI (power_idempotent f c)
    (.andI (power_mul f l) (power_mul f r)))

theorem nested_sub (h : Γ ⊢[PRAAx] nested A C m) :
    Γ ⊢[PRAAx] nested A (matSub A C m m) m := by
  unfold nested at h
  ipra_rcases h as ⟨a,c,l,r⟩
  have ad := matEq_trans (matMul_sub_right A A C m m m) (matSub_congr_matEq a l)
  have da := matEq_trans (matMul_sub_left A C A m m m) (matSub_congr_matEq a r)
  have dc := matEq_trans (matMul_sub_left A C C m m m)
    (matEq_trans (matSub_congr_matEq l c) (matSub_self _ _ _))
  refine .andI a (.andI ?_ (.andI ad da))
  exact matEq_trans (matMul_sub_right _ A C m m m)
    (matEq_trans (matSub_congr_matEq da dc) (matSub_zero_right _ _ _))

theorem rank_split (h : Γ ⊢[PRAAx] nested A C m) :
    Γ ⊢[PRAAx] rank (matSub A C m m) m + rank C m ≐ rank A m := by
  have d := (nested_sub h).andE₂.andE₁
  unfold nested at h
  ipra_rcases h as ⟨a,c,l,_⟩
  have proj := matEq_trans (matMul_sub_right A (identityMat m) C m m m)
    (matSub_congr_matEq (matMul_id_right _ _ _) l)
  exact split_count A C m _ _ _ ((matTrace_congr_matEq proj).eqTrans (trace d))
    ((matTrace_congr_matEq l).eqTrans (trace c)) (trace a)

theorem rank_difference (h : Γ ⊢[PRAAx] nested A C m) :
    Γ ⊢[PRAAx] rank (matSub A C m m) m ≐ monus (rank A m) (rank C m) :=
  (Common.monus_of_eq ((rank_split h).eqSymm.eqTrans (add_comm _ _))).eqSymm

#print axioms nested_power
#print axioms nested_sub
#print axioms rank_difference

end LeanProofs.IPRA.Analysis.RationalTensorPower
