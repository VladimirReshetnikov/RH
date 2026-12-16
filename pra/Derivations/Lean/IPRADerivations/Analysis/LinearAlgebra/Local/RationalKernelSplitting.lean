import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralSplitting

/-! # Reading the integral coordinates of a kernel element

The first rows of the inverse give the coordinates. The second
rows factor through P, so they vanish on every column killed by P. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting

open_ipra
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right
  matMul_vcat_left matMul_hcat_vcat matEq_vcatMat matAdd_congr_matEq matAdd_zero_right)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (rank sectionOf subst_sectionOf subst_rank)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P K H A B D b m p q X t : PTm n}

ipra_subst proj [RationalKernelComplement.subst_complement,subst_sectionOf,
  RationalIntegralProjection.subst_map,subst_rank]
ipra_subst nullity [subst_rank,subst_proj]
ipra_subst head [RationalKernelComplement.subst_kernel,subst_sectionOf,
  RationalIntegralProjection.subst_map,subst_rank,subst_proj,subst_nullity]
ipra_subst coords [RationalIntegralProjection.subst_map,subst_proj]

theorem recover (h : Γ ⊢[PRAAx] splitting P K H A B D b m p q)
    (zero : Γ ⊢[PRAAx] matEq (matMul P X b m t) (zeroMat b t) b t) :
    Γ ⊢[PRAAx] matEq (matMul K (matMul A X p m t) m p t) X m t := by
  unfold splitting at h
  ipra_rcases h as ⟨_,_,_,_,_,_,dp,_,inv⟩
  have vanish := matEq_trans (matMul_congr_left X q m t (matEq_symm dp))
    (matEq_trans (matMul_assoc D P X q b m t)
      (matEq_trans (matMul_congr_right _ q b t zero) (matMul_zero_right q b t D)))
  have bot := matEq_trans (matMul_congr_right H m q t vanish) (matMul_zero_right m q t H)
  have eq := matEq_trans (matMul_assoc _ _ X m (p+q) m t)
    (matEq_trans (matMul_congr_right (hcatMat K H m p q) m (p+q) t (matMul_vcat_left A B X p q m t))
      (matEq_trans (matMul_hcat_vcat K H _ _ m p q t)
        (matEq_trans (matAdd_congr_matEq (matEq_refl _ m t) bot) (matAdd_zero_right _ m t))))
  exact matEq_trans (matEq_symm eq)
    (matEq_trans (matMul_congr_left X m m t inv) (matMul_id_left X m t))

theorem integral_coordinates
    (ix : Γ ⊢[PRAAx] integerRect X m t)
    (zero : Γ ⊢[PRAAx] matEq (matMul P X b m t) (zeroMat b t) b t) :
    let p := nullity P b m
    let Z := matMul (coords P b m) X p m t
    Γ ⊢[PRAAx] integerRect Z p t ⋏ matEq (matMul (head P b m) Z m p t) X m t := by
  have h := construct (Γ := Γ) P b m
  exact .andI (integer_mul h.andE₂.andE₂.andE₂.andE₁ ix) (recover h zero)

#print axioms integral_coordinates

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
