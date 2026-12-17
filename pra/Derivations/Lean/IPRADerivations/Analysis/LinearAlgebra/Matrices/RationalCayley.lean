import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent

/-! # The Cayley transform of a difference of adjoints

For mutually adjoint M and N the matrices I + (M − N) and I + (N − M)
are adjoints and commute. Consequently they have the same Gram
matrix. A right inverse of the second gives an isometry, without
any positivity assumption on the form. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCayley

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matAdd_congr_matEq transpose_identityMat)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left
  matMul_sub_right metricGram transpose_matAdd transpose_matSub)
open RationalCyclicAction (commutes commute_add commute_id commute_difference flip)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq metricGram_id_basis)
open private matSub_anti from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent

variable {n : ℕ} {Γ : List (Fm PTm n)} {G M N C D R m : PTm n}

def adjoints (G M N m : PTm n) :=
  matEq (matMul (transpose M m m) G m m m) (matMul G N m m m) m m

def side (M N m : PTm n) := matAdd (identityMat m) (matSub M N m m) m m

theorem side_adjoint (f : Γ ⊢[PRAAx] adjoints G M N m)
    (g : Γ ⊢[PRAAx] adjoints G N M m) :
    Γ ⊢[PRAAx] adjoints G (side M N m) (side N M m) m := by
  have diff := matEq_trans (matMul_congr_left G m m m (transpose_matSub (Γ := Γ) M N m m))
    (matEq_trans (matMul_sub_left _ _ G m m m)
      (matEq_trans (matSub_congr_matEq f g) (matEq_symm (matMul_sub_right G N M m m m))))
  have unit := matEq_trans (matMul_congr_left G m m m (transpose_identityMat (Γ := Γ) m))
    (matEq_trans (matMul_id_left G m m) (matEq_symm (matMul_id_right G m m)))
  exact matEq_trans (matMul_congr_left G m m m (transpose_matAdd _ _ m m))
    (matEq_trans (matMul_add_left _ _ G m m m)
      (matEq_trans (matAdd_congr_matEq unit diff) (matEq_symm (matMul_add_right G _ _ m m m))))

theorem side_commute (M N m : PTm n) :
    Γ ⊢[PRAAx] commutes (side M N m) (side N M m) m := by
  let S := matSub M N m m
  let C := side M N m
  have same : Γ ⊢[PRAAx] commutes S S m := matEq_refl _ _ _
  have e := commute_difference (flip (commute_add (commute_id _ _) same))
  have rev := matAdd_congr_matEq (matEq_refl (Γ := Γ) (identityMat m) m m) (matSub_anti M N m m)
  exact matEq_trans (matMul_congr_right C m m m rev)
    (matEq_trans e (matMul_congr_left C m m m (matEq_symm rev)))

theorem equal_gram (f : Γ ⊢[PRAAx] adjoints G C D m)
    (g : Γ ⊢[PRAAx] adjoints G D C m)
    (e : Γ ⊢[PRAAx] commutes C D m) :
    Γ ⊢[PRAAx] matEq (metricGram G C m m) (metricGram G D m m) m m := by
  have L := matEq_trans (matMul_congr_left C m m m f) (matMul_assoc G D C m m m m)
  have H := matEq_trans (matMul_congr_left D m m m g) (matMul_assoc G C D m m m m)
  exact matEq_trans L (matEq_trans (matMul_congr_right G m m m (matEq_symm e)) (matEq_symm H))

theorem isometry (f : Γ ⊢[PRAAx] adjoints G M N m)
    (g : Γ ⊢[PRAAx] adjoints G N M m)
    (inv : Γ ⊢[PRAAx] matEq (matMul (side N M m) R m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (metricGram G (matMul (side M N m) R m m m) m m) G m m := by
  have gram := equal_gram (side_adjoint f g) (side_adjoint g f) (side_commute M N m)
  refine matEq_trans (metricGram_right_factor G _ R m m m) ?_
  refine matEq_trans (metricGram_congr_matEq gram (matEq_refl R m m)) ?_
  exact matEq_trans (matEq_symm (metricGram_right_factor G _ R m m m))
    (matEq_trans (metricGram_congr_matEq (matEq_refl G m m) inv) (metricGram_id_basis G m))

#print axioms side_adjoint
#print axioms side_commute
#print axioms equal_gram
#print axioms isometry

end LeanProofs.IPRA.Analysis.RationalCayley
