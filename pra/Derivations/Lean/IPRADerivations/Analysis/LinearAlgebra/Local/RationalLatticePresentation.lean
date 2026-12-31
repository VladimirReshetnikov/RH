import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSurjectiveSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic

/-! # One rational basis for prescribed local column lattices

A presentation P that generates a given lattice at p can be replaced by
a square basis computed solely from P. In particular, if a clears the
inverse of G locally and Y agrees with G/a modulo integral matrices, use
the columns of [aI | aY]. This needs no integrality assumption on G. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.RationalLatticePresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices (hcatMat subst_hcatMat vcatMat)
open RationalBlockTriangular (matMul_hcat_vcat matAdd_congr_matEq)
open RationalIntegralBlocks (subst_integerRect integral_of_integer)
open RationalIntegralProjection (projection sectionOf subst_sectionOf selected surjective)
open RationalLocalLattice (matMul_hcat_right)
open RationalLocalQuotient (quotient recover)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat subst_scalarMat scaleMat subst_scaleMat
  scaleMat_eq_mul_left scaleMat_eq_mul_right)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matSub_sub_cancel
  matAdd_sub_cancel matMul_sub_right scaleMat_sub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p P G R A X D Y m k a : PTm n}

def imageBasis (P m k : PTm n) := matMul P (sectionOf P m k) m k m

def basisAt (p B G m : PTm n) :=
  nonzero (determinant B m) ⋏ integralRect p (matMul (ratInv G m) B m m m) m m ⋏
    integralRect p (matMul (ratInv B m) G m m m) m m

ipra_subst imageBasis [subst_matMul,subst_sectionOf]
ipra_subst basisAt [subst_nonzero,subst_determinant,subst_integralRect,subst_matMul,subst_ratInv]

/-- The same basis works for every local factorization of the presentation. -/
theorem of_generators (hp : Γ ⊢[PRAAx] prime p) (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (inside : Γ ⊢[PRAAx] integralRect p (matMul (ratInv G m) P m m k) m k)
    (ir : Γ ⊢[PRAAx] integralRect p R k m)
    (onto : Γ ⊢[PRAAx] matEq (matMul P R m k m) G m m) :
    Γ ⊢[PRAAx] basisAt p (imageBasis P m k) G m := by
  have right := matEq_trans (matMul_replace_left _ _ onto) (ratInv_mul_right G m nz)
  have full := surjective right
  have proj := selected (Γ := Γ) P m k
  unfold projection at proj
  ipra_rw [full.andE₁] at proj using [subst_integerRect,subst_matEq,subst_matMul,subst_identityMat]
  refine .andI full.andE₂ (.andI ?_ ?_)
  · exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (integralRect_matMul _ _ _ _ _ _ hp inside (integral_of_integer hp proj.andE₂.andE₁))
  · let B := imageBasis P m k
    have coords := matEq_trans (matMul_congr_right (ratInv B m) m m k
      (matEq_symm proj.andE₂.andE₂.andE₂)) (matMul_inverse_pair_left _ _ (ratInv_mul_left B m full.andE₂))
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm onto)) (matMul_replace_left R m coords))
      (integralRect_matMul _ _ _ _ _ _ hp (integral_of_integer hp proj.andE₁) ir)

/-- A lattice containing A and generated modulo A by X has a basis
computed from [A | X]. The local correction D is only used in the proof. -/
theorem of_difference (hp : Γ ⊢[PRAAx] prime p) (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (inside : Γ ⊢[PRAAx] integralRect p (matMul (ratInv G m) A m m k) m k)
    (id : Γ ⊢[PRAAx] integralRect p D k m)
    (diff : Γ ⊢[PRAAx] matEq (matMul A D m k m) (matSub G X m m) m m) :
    Γ ⊢[PRAAx] basisAt p (imageBasis (hcatMat A X m k m) m (k+m)) G m := by
  have x := matEq_trans (matSub_congr_matEq (matEq_refl G m m) diff) (matSub_sub_cancel G X m m)
  have ix : Γ ⊢[PRAAx] integralRect p (matMul (ratInv G m) X m m m) m m := by
    have eq := matEq_trans (matMul_congr_right (ratInv G m) m m m (matEq_symm x))
      (matEq_trans (matMul_sub_right _ _ _ _ _ _) (matSub_congr_matEq (ratInv_mul_left G m nz)
        (matEq_symm (matMul_assoc _ _ _ _ _ _ _))))
    ipra_mat_integral using eq
  refine of_generators (R := vcatMat D (identityMat m) k m m) hp nz ?_ ?_ ?_
  · ipra_mat_integral using matMul_hcat_right _ _ _ _ _ _ _
  · ipra_mat_integral
  · exact matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _)
      (matEq_trans (matAdd_congr_matEq diff (matMul_id_right _ _ _)) (matAdd_sub_cancel G X m m))

def basis (a Y m : PTm n) :=
  imageBasis (hcatMat (scalarMat (natCode a) m) (scaleMat (natCode a) Y m m) m m m) m (m+m)

ipra_subst basis [subst_imageBasis,subst_hcatMat,subst_scalarMat,subst_natCode,subst_scaleMat]

theorem of_approximation (hp : Γ ⊢[PRAAx] prime p) (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (ha : Γ ⊢[PRAAx] le one a)
    (clear : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode a) (ratInv G m) m m) m m)
    (near : Γ ⊢[PRAAx] integralRect p (matSub (quotient a G m) Y m m) m m) :
    Γ ⊢[PRAAx] basisAt p (basis a Y m) G m := by
  refine of_difference (A := scalarMat (natCode a) m) (X := scaleMat (natCode a) Y m m)
    hp nz ?_ near ?_
  · exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (matEq_symm (scaleMat_eq_mul_right _ _ _ _)) clear
  · exact matEq_trans (matEq_symm (scaleMat_eq_mul_left _ _ _ _))
      (matEq_trans (scaleMat_sub _ _ _ _ _) (matSub_congr_matEq (recover a G m ha) (matEq_refl _ _ _)))

#print axioms of_generators
#print axioms of_difference
#print axioms of_approximation

end LeanProofs.IPRA.Analysis.RationalLatticePresentation
