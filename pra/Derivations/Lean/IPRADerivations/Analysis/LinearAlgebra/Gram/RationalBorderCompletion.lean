import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderAmbient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageDirectSum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitCompletion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralInverse

/-! # Inserting a pure border into an integral basis -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (interchange)
open RationalBlockTriangular (zeroMat matEq_vcatMat matMul_hcat_vcat matMul_zero_left
  matMul_zero_right matAdd_congr_matEq matAdd_zero_right matEq_hcatMat)
open RationalBorderPairing (vcat_zero hcat_zero)
open RationalImageIntersection (directSum directSum_apply directSum_integer directSum_section)
open RationalIndependentColumns (right_of_equal_width)
open RationalIntegralBlocks (integerRect integer_identity integer_zero integer_vcat integer_hcat
  subst_integerRect)
open RationalIntegralSplitting (rest restRows rest_basis)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A V X Y b p m : PTm n}

def completionReader (X Y b p q m : PTm n) :=
  vcatMat (directSum X (identityMat q) p q b q) (hcatMat Y (zeroMat m q) m b q) (p+q) m (b+q)

theorem read_lift (Y V b q m t : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat Y (zeroMat m q) m b q) (lift V b t q) m (b+q) t)
      (matMul Y V m b t) m t :=
  matEq_trans (matMul_hcat_vcat _ _ _ _ m b q t)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ m t) (matMul_zero_left m q t _))
      (matAdd_zero_right _ m t))

theorem completion_left (q : PTm n)
    (xa : Γ ⊢[PRAAx] matEq (matMul X A p b p) (identityMat p) p p)
    (xv : Γ ⊢[PRAAx] matEq (matMul X V p b m) (zeroMat p m) p m)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y A m b p) (zeroMat m p) m p)
    (yv : Γ ⊢[PRAAx] matEq (matMul Y V m b m) (identityMat m) m m) :
    let a := p+q+m
    Γ ⊢[PRAAx] matEq (matMul (completionReader X Y b p q m) (uncorrected A V b p q m)
      a (b+q) a) (identityMat a) a a := by
  refine RationalSplitBlocks.left ?_ ?_ ?_ (matEq_trans (read_lift _ _ _ _ _ _) yv)
  · exact matEq_trans (matMul_congr_right _ _ _ _ (interchange _ _ _ _ b q p q))
      (directSum_section xa (matMul_id_left (identityMat q) q q))
  · exact matEq_trans (directSum_apply _ _ _ _ p q b q m)
      (matEq_trans (matEq_vcatMat xv (matMul_zero_right q q m _)) (vcat_zero p q m))
  have last := matEq_trans (matMul_hcat_vcat (Γ := Γ) Y (zeroMat m q) (zeroMat b q) (identityMat q)
      m b q q)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_right m b q Y) (matMul_zero_left m q q _))
      (matAdd_zero_right _ m q))
  exact matEq_trans (matMul_hcat_right _ _ _ m (b+q) p q)
    (matEq_trans (matEq_hcatMat (matEq_trans (read_lift _ _ _ _ _ _) ya) last) (hcat_zero m p q))

theorem completion_basis (q : PTm n) (dim : Γ ⊢[PRAAx] p+m ≐ b)
    (ia : Γ ⊢[PRAAx] integerRect A b p) (iv : Γ ⊢[PRAAx] integerRect V b m)
    (ix : Γ ⊢[PRAAx] integerRect X p b) (iy : Γ ⊢[PRAAx] integerRect Y m b)
    (xa : Γ ⊢[PRAAx] matEq (matMul X A p b p) (identityMat p) p p)
    (xv : Γ ⊢[PRAAx] matEq (matMul X V p b m) (zeroMat p m) p m)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y A m b p) (zeroMat m p) m p)
    (yv : Γ ⊢[PRAAx] matEq (matMul Y V m b m) (identityMat m) m m) :
    let B := uncorrected A V b p q m
    let L := completionReader X Y b p q m
    Γ ⊢[PRAAx] integerRect B (b+q) (b+q) ⋏ integerRect L (b+q) (b+q) ⋏
      matEq (matMul B L (b+q) (p+q+m) (b+q)) (identityMat (b+q)) (b+q) (b+q) := by
  have size : Γ ⊢[PRAAx] p+q+m ≐ b+q := by ipra_rw [← dim]; ipra_ring
  have ii := integer_identity (Γ := Γ) q
  have ib := integer_hcat (integer_hcat (integer_vcat ia (integer_zero q p))
    (integer_vcat (integer_zero b q) ii)) (integer_vcat iv (integer_zero q m))
  have il := integer_vcat (directSum_integer ix ii) (integer_hcat iy (integer_zero m q))
  ipra_rw [size] at ib using [subst_integerRect]
  ipra_rw [size] at il using [subst_integerRect]
  exact .andI ib (.andI il (right_of_equal_width size.eqSymm (completion_left q xa xv ya yv)))

theorem complete_section (q : PTm n) (dim : Γ ⊢[PRAAx] p+m ≐ b)
    (ia : Γ ⊢[PRAAx] integerRect A b p) (ix : Γ ⊢[PRAAx] integerRect X p b)
    (xa : Γ ⊢[PRAAx] matEq (matMul X A p b p) (identityMat p) p p) :
    let V := rest A X b p
    let B := uncorrected A V b p q m
    let L := completionReader X (restRows A X b p) b p q m
    Γ ⊢[PRAAx] integerRect V b m ⋏ matEq (matMul X V p b m) (zeroMat p m) p m ⋏
      integerRect B (b+q) (b+q) ⋏ integerRect L (b+q) (b+q) ⋏
      matEq (matMul B L (b+q) (p+q+m) (b+q)) (identityMat (b+q)) (b+q) (b+q) := by
  ipra_rcases rest_basis dim ia ix xa as ⟨iv,iy,xv,ya,yv⟩
  exact .andI iv (.andI xv (completion_basis q dim ia iv ix iy xa xv ya yv))

#print axioms complete_section
#print axioms completion_left
#print axioms completion_basis

end LeanProofs.IPRA.Analysis.RationalBorderMetric
