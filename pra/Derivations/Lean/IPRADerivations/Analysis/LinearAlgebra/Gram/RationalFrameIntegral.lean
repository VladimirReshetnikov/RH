import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftVolume

/-! # A nonsingular section gives a lower bound on the frame rank -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalIntegralProjection (rank rank_le sectionOf selected surjective)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R B Y G d u a : PTm n}

theorem section_rank (nz : Γ ⊢[PRAAx] nonzero (sectionDet R a d)) :
    Γ ⊢[PRAAx] rank R a d ≐ a := by
  let J := sectionOf R a d
  let I := matMul R J a d a
  have split := matEq_trans (matEq_symm (matMul_assoc R J (ratInv I a) a d a a))
    (ratInv_mul_right I a nz)
  exact (surjective split).andE₁

theorem frame_rank
    (rows : Γ ⊢[PRAAx] matEq R (matMul (transpose (matMul B Y d u a) d a) G a d d) a d)
    (nz : Γ ⊢[PRAAx] nonzero (sectionDet R a d))
    (upper : Γ ⊢[PRAAx] le (rank B d u) a) : Γ ⊢[PRAAx] rank B d u ≐ a := by
  let r := rank B d u
  let F := matMul B (sectionOf B d u) d u r
  let P := RationalIntegralProjection.map B d u
  have span := (selected (Γ := Γ) B d u).andE₂.andE₂.andE₂
  have cols := matEq_trans (matMul_congr_left Y d u a (matEq_symm span)) (matMul_assoc F P Y d r u a)
  have adj := matEq_trans (transpose_congr_matEq cols) (transpose_matMul F _ d r a)
  have split := matEq_trans rows (matEq_trans (matMul_congr_left G a d d adj) (matMul_assoc _ _ G a r d d))
  exact le_antisymm upper (le_congr (section_rank nz) (.eqRefl r) (rank_le (matEq_symm split)))

theorem frame_rank_of_width
    (rows : Γ ⊢[PRAAx] matEq R (matMul (transpose (matMul B Y d u a) d a) G a d d) a d)
    (nz : Γ ⊢[PRAAx] nonzero (sectionDet R a d))
    (upper : Γ ⊢[PRAAx] le u a) : Γ ⊢[PRAAx] rank B d u ≐ a :=
  frame_rank rows nz (le_trans (rank_le (matMul_id_right B d u)) upper)

#print axioms section_rank
#print axioms frame_rank
#print axioms frame_rank_of_width

end LeanProofs.IPRA.Analysis.RationalMetricGraph
