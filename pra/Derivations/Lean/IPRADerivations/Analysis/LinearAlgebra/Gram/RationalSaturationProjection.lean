import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsotropicListIndex

/-! # Removing the saturated image of auxiliary columns

The auxiliary columns can be rational and dependent. The projection
is integral, kills every auxiliary column, and preserves every test
vanishing on them. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalIntegralProjection (rank sectionOf selected reader_left read)
open RationalKernelProduct (cancel_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matMul_sub_left matSub_self)
open private extend from IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameIndex

variable {n : ℕ} {Γ : List (Fm PTm n)} {P T A D b d m k : PTm n}

def projectAway (P T d m k : PTm n) :=
  removeColumns P (basis T d k) (reader T d k) d m (rank T d k)

theorem recover_basis (T d k : PTm n) :
    let r := rank T d k
    Γ ⊢[PRAAx] matEq (matMul (basis T d k) (matMul (reader T d k) T r d k) d r k) T d k := by
  have sel := selected (Γ := Γ) T d k
  have sat := RationalSaturation.saturated (reader_left sel (read T d k))
  exact extend sat.andE₂.andE₂.andE₂.andE₁ sel.andE₂.andE₂.andE₂

theorem kill_basis (kill : Γ ⊢[PRAAx] matEq (matMul D T b d k) (zeroMat b k) b k) :
    let r := rank T d k
    Γ ⊢[PRAAx] matEq (matMul D (basis T d k) b d r) (zeroMat b r) b r := by
  intro r
  have sat := RationalSaturation.saturated (reader_left (selected (Γ := Γ) T d k) (read T d k))
  ipra_rcases sat as ⟨_,_,_,back,nz⟩
  have killed := matEq_trans (matEq_symm (matMul_assoc D T (sectionOf T d k) b d k r))
    (matEq_trans (matMul_congr_left _ _ _ _ kill) (matMul_zero_left _ _ _ _))
  refine cancel_right nz (matEq_trans (matMul_assoc D _ _ b d r r) ?_)
  exact matEq_trans (matMul_congr_right D _ _ _ back)
    (matEq_trans killed (matEq_symm (matMul_zero_left _ _ _ _)))

theorem project_kernel (eq : Γ ⊢[PRAAx] matEq (matMul P A d m k) T d k) :
    Γ ⊢[PRAAx] matEq (matMul (projectAway P T d m k) A d m k) (zeroMat d k) d k := by
  let r := rank T d k
  let U := basis T d k
  let R := reader T d k
  have value := matEq_trans (matMul_assoc R P A r d m k) (matMul_congr_right R _ _ _ eq)
  have back := matEq_trans (matMul_assoc U _ A d r m k)
    (matEq_trans (matMul_congr_right U _ _ _ value) (recover_basis _ _ _))
  exact matEq_trans (matMul_sub_left _ _ _ d m k)
    (matEq_trans (matSub_congr_matEq eq back) (matSub_self _ d k))

#print axioms recover_basis
#print axioms kill_basis
#print axioms project_kernel

end LeanProofs.IPRA.Analysis.RationalFrameIndex
