import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvesterCompression

/-! # Compressing multiplication operators

Suppose each basis multiplication B of the smaller algebra lifts
to a multiplication R of the larger algebra with PR = BP and
RJ = JB. Then PZJ commutes with B for every regular Z, so PZJ
is itself a multiplication operator. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockAlgebraDeterminant (inRegAlg_iff_comm_basis)
open RationalBlockRank (regular_comm)
open RationalMatrixAlgebra
open RationalRadicalConjugacy (compress subst_compress)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg isCommRatAlg subst_isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a F b P J h k i Z R B : PTm n}

def liftsAction (E a P J h k B R : PTm n) :=
  inRegAlg E a h R ⋏ matEq (matMul P R k h h) (matMul B P k k h) k h ⋏
    matEq (matMul R J h h k) (matMul J B h k k) h k

def hasActionLift (E a P J h k B : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.ex (liftsAction (s E) (s a) (s P) (s J) (s h) (s k) (s B) (var 0))

def liftsBasis (E a F P J h k : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.all (lt (var 0) (s k) ⟶ hasActionLift (s E) (s a) (s P) (s J) (s h) (s k)
    (entry (s F) (var 0)))

ipra_subst liftsAction [subst_inRegAlg,subst_matEq,subst_matMul]
ipra_subst hasActionLift [subst_liftsAction]
ipra_subst liftsBasis [subst_hasActionLift,subst_entry]

theorem hasActionLift_of_lift (r : Γ ⊢[PRAAx] liftsAction E a P J h k B R) :
    Γ ⊢[PRAAx] hasActionLift E a P J h k B := by
  unfold hasActionLift
  ipra_witness R using [subst_liftsAction]
  exact r

theorem liftsBasis_at (f : Γ ⊢[PRAAx] liftsBasis E a F P J h k) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] hasActionLift E a P J h k (entry F i) := by
  ipra_elim f at i with [hi] using [liftsBasis,subst_hasActionLift,subst_entry]

theorem compressed_commutes (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (rz : Γ ⊢[PRAAx] inRegAlg E a h Z) (f : Γ ⊢[PRAAx] hasActionLift E a P J h k B) :
    let W := compress P J Z h k k
    Γ ⊢[PRAAx] matEq (matMul W B k k k) (matMul B W k k k) k k := by
  dsimp only
  unfold hasActionLift liftsAction at f
  ipra_obtain ⟨r,pr,rj⟩ := f with [alg,rz] using [subst_inRegAlg,subst_isCommRatAlg,
    subst_matEq,subst_matMul,subst_compress]
  unfold compress
  ipra_mat_mul [matEq_symm rj,regular_comm alg rz r,pr]

theorem compressed_regular (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (small : Γ ⊢[PRAAx] isCommRatAlg F b k)
    (f : Γ ⊢[PRAAx] liftsBasis E a F P J h k) (rz : Γ ⊢[PRAAx] inRegAlg E a h Z) :
    Γ ⊢[PRAAx] inRegAlg F b k (compress P J Z h k k) := by
  apply (inRegAlg_iff_comm_basis _ _ _ _ small).iffMpr
  ipra_enter [hi] with [alg,f,rz] using [subst_isCommRatAlg,subst_liftsBasis,subst_inRegAlg,
    subst_matEq,subst_matMul,subst_compress,subst_entry]
  exact compressed_commutes alg rz (liftsBasis_at f hi)

#print axioms subst_liftsBasis
#print axioms liftsBasis_at
#print axioms compressed_regular

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
