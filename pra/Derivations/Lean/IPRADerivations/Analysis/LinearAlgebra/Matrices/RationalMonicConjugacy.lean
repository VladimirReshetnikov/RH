import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMonicTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRadicalConjugacy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingProjector

/-! # Conjugating a radical translate by a difference of projectors

Fix one monic polynomial on the whole orbit of the operator. Its
Fitting projector is natural for algebra-linear intertwiners. Applied
to P and I−P, this identifies the change of projector as a shear
conjugating K to the translated operator. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 21800

namespace LeanProofs.IPRA.Analysis.RationalBlockKrylov

open_ipra


open RationalBlockAlgebraDeterminant
open RationalBlockTriangular (matAdd)
open RationalCyclicAction (commutes)
open RationalIndependentColumns (idempotent complement complement_killed)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matEq_of_matSub_zero)
open RationalRadicalConjugacy
open RationalStableProjector (fitting subst_fitting fitting_idempotent fitting_block fitting_intertwine)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K L C Y m h d : PTm n}

def split (K C m h d : PTm n) := fitting (monic K C m h d) (m*h)
ipra_subst split [subst_fitting,subst_monic]

theorem split_idempotent (K C m h d : PTm n) :
    Γ ⊢[PRAAx] idempotent (split K C m h d) (m*h) :=
  fitting_idempotent _ _

theorem split_block (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h (split K C m h d) :=
  fitting_block alg (monic_block alg hc hk)

theorem split_intertwine (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Y)
    (e : Γ ⊢[PRAAx] matEq (matMul Y K (m*h) (m*h) (m*h))
      (matMul L Y (m*h) (m*h) (m*h)) (m*h) (m*h)) :
    Γ ⊢[PRAAx] matEq (matMul Y (split K C m h d) (m*h) (m*h) (m*h))
      (matMul (split L C m h d) Y (m*h) (m*h) (m*h)) (m*h) (m*h) :=
  fitting_intertwine (monic_intertwine alg hc hy e)

theorem split_commutes (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K) :
    Γ ⊢[PRAAx] commutes K (split K C m h d) (m*h) :=
  split_intertwine alg hc hk (matEq_refl _ _ _)

theorem split_conjugacy (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (hl : Γ ⊢[PRAAx] isBlockAlgMat E a m m h L)
    (maps : Γ ⊢[PRAAx] intertwiners K L (split K C m h d) (m*h)) :
    let b := m*h
    let P := split K C m h d
    let Z := matSub (split L C m h d) P b b
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h Z ⋏ inRadical P Z b ⋏
      matEq (matMul (matMul (complement Z b) K b b b) (shear Z b) b b b) L b b := by
  intro b P Z
  let Q := split L C m h d
  have hp := split_block alg hc hk
  have hb := isBlockAlgMat_sub (isBlockAlgMat_id E a m h alg.andE₁) hp
  have idem := split_idempotent K C m h d (Γ := Γ)
  have qp := matEq_trans (matEq_symm (split_intertwine alg hc hp (matEq_symm maps.andE₁))) idem
  have z := matEq_trans (split_intertwine alg hc hb maps.andE₂) (complement_killed idem)
  have pq := matEq_trans (matEq_symm (matEq_of_matSub_zero (matEq_trans
    (matEq_symm (matMul_sub_left (identityMat b) P Q b b b)) z))) (matMul_id_left Q b b)
  exact .andI (isBlockAlgMat_sub (split_block alg hc hl) hp)
    (conjugacy idem (split_commutes alg hc hk) (split_commutes alg hc hl) maps pq qp)

theorem radical_translate (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Y)
    (rad : Γ ⊢[PRAAx] inRadical (split K C m h d) Y (m*h)) :
    let b := m*h
    let P := split K C m h d
    let L := matMul K (shear Y b) b b b
    let Z := matSub (split L C m h d) P b b
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h Z ⋏ inRadical P Z b ⋏
      matEq (matMul (matMul (complement Z b) K b b b) (shear Z b) b b b) L b b :=
  split_conjugacy alg hc hk
    (isBlockAlgMat_matMul alg.andE₁ hk (isBlockAlgMat_add (isBlockAlgMat_id _ _ _ _ alg.andE₁) hy))
    (shear_intertwiners (split_commutes alg hc hk) rad)

#print axioms split_idempotent
#print axioms split_block
#print axioms split_intertwine
#print axioms split_commutes
#print axioms split_conjugacy
#print axioms radical_translate

end LeanProofs.IPRA.Analysis.RationalBlockKrylov
