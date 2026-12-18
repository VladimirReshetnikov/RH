import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Extend a commuting operator by zero on a complementary summand

When B includes the summand and L is its retraction, B T L has the
same trace as T. A family preserving the splitting commutes with this
extension if its restrictions commute with T. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra
open RationalMatrixAlgebra
open RationalCyclicAction (commutes)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic)
open RationalProjectedEnergy (preserves preserves_at subst_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B L E T W r m N y : PTm n}

def extension (B L T m r : PTm n) := matMul (matMul B T m r r) L m r m
ipra_subst extension

theorem trace_extension (T : PTm n)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matTrace (extension B L T m r) m ≐ matTrace T r :=
  (matTrace_mul_cyclic _ _ _ _).eqTrans (matTrace_congr_matEq
    (matEq_trans (matEq_symm (matMul_assoc L B T r m r r))
      (matEq_trans (matMul_congr_left T r r r ret) (matMul_id_left T r r))))

theorem reader_intertwines
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r)
    (comm : Γ ⊢[PRAAx] commutes E W m) :
    Γ ⊢[PRAAx] matEq (matMul L W r m m) (matMul (restrict B L W m r) L r r m) r m := by
  have back := matEq_trans (matMul_congr_right L r m m (matEq_symm split))
    (matEq_trans (matEq_symm (matMul_assoc L B L r m r m))
      (matEq_trans (matMul_congr_left L r r m ret) (matMul_id_left L r m)))
  apply matEq_symm
  refine matEq_trans (matMul_assoc L _ L r m r m) ?_
  refine matEq_trans (matMul_congr_right L r m m (matEq_trans (matMul_assoc W B L m m r m)
    (matEq_trans (matMul_congr_right W m m m split) (matEq_symm comm)))) ?_
  exact matEq_trans (matEq_symm (matMul_assoc L E W r m m m)) (matMul_congr_left W r m m back)

theorem compose_intertwiners {U V C k : PTm n}
    (left : Γ ⊢[PRAAx] matEq (matMul B V m r r) (matMul U B m m r) m r)
    (right : Γ ⊢[PRAAx] matEq (matMul C W r k k) (matMul V C r r k) r k) :
    Γ ⊢[PRAAx] matEq (matMul (matMul B C m r k) W m k k)
      (matMul U (matMul B C m r k) m m k) m k := by
  refine matEq_trans (matMul_assoc B C W m r k k) ?_
  refine matEq_trans (matMul_congr_right B m r k right) ?_
  refine matEq_trans (matEq_symm (matMul_assoc B V C m r r k)) ?_
  exact matEq_trans (matMul_congr_left C m r k left) (matMul_assoc U B C m m r k)

theorem extension_commutes
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E B m m r) B m r)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r)
    (comm : Γ ⊢[PRAAx] commutes E W m)
    (test : Γ ⊢[PRAAx] commutes T (restrict B L W m r) r) :
    Γ ⊢[PRAAx] commutes (extension B L T m r) W m :=
  compose_intertwiners (compose_intertwiners (intertwine split fixed comm) test)
    (reader_intertwines split ret comm)

theorem preserves_extension {U : PTm 2}
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E B m m r) B m r)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r)
    (comm : Γ ⊢[PRAAx] preserves U E N m y)
    (test : Γ ⊢[PRAAx] preserves (action U) T N r (data B L m r y)) :
    Γ ⊢[PRAAx] preserves U (extension B L T m r) N m y := by
  unfold preserves
  ipra_enter [hg] with [split,fixed,ret,comm,test] using [subst_matEq,subst_matMul,subst_inst2,
    subst_extension,subst_data,subst_preserves,subst_identityMat]
  have c := preserves_at test hg
  ipra_rw [eval_action] at c using [subst_matEq,subst_matMul]
  exact extension_commutes split fixed ret (preserves_at comm hg) c

/-- Compression to the summand of a commuting operator. The operator
itself may mix the two summands. -/
theorem preserves_restriction {U : PTm 2}
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E B m m r) B m r)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r)
    (comm : Γ ⊢[PRAAx] preserves U E N m y)
    (test : Γ ⊢[PRAAx] preserves U T N m y) :
    Γ ⊢[PRAAx] preserves (action U) (restrict B L T m r) N r (data B L m r y) := by
  unfold preserves
  ipra_enter [hg] with [split,fixed,ret,comm,test] using [subst_matEq,subst_matMul,subst_inst2,
    subst_restrict,subst_data,subst_preserves,subst_identityMat]
  ipra_rw [eval_action] using [subst_matEq,subst_matMul]
  have c := preserves_at comm hg
  exact compose_intertwiners (reader_intertwines split ret c)
    (compose_intertwiners (preserves_at test hg) (intertwine split fixed c))

#print axioms preserves_restriction
#print axioms trace_extension
#print axioms reader_intertwines
#print axioms compose_intertwiners
#print axioms extension_commutes
#print axioms preserves_extension

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
