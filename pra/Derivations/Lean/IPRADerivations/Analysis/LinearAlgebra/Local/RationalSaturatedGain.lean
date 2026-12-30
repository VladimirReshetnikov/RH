import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSectionIndex
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFullRank

/-! # Exact local orders along a pair of rectangular maps

Measure each map on the saturated input lattice. Its signed order is
the change in row lattice valuation. The intermediate lattice cancels
even if the original bases have denominators at the tested prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns leftInverse left_inverse full_of_left_inverse full_columns_mul
  full_of_recovery)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalDefect (optCarryGain optCarryGain_le_rowLatticeVal)
open RationalLocalOptimalCarry (rowLatticeVal_mul_right rowLatticeVal_congr_matEq)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A V Y T W R m k b : PTm n}

def onSaturation (p A V b m k : PTm n) := matMul A (rowBasisSpan p V m k) b m k

theorem saturated_gain (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] fullColumns V m k) (hy : Γ ⊢[PRAAx] fullColumns Y b k)
    (eq : Γ ⊢[PRAAx] matEq Y (matMul A V b m k) b k) :
    let U := onSaturation p A V b m k
    Γ ⊢[PRAAx] hasFullColRank p U b k ⋏
      ZT.eq (rowLatticeVal p Y b k) (rowLatticeVal p U b k + rowLatticeVal p V m k) := by
  intro U
  let S := rowBasisSpan p V m k
  let B := rowBasis p V m k
  let Z := leftInverse B k k
  have det := rowBasis_det_val p V m k hp (width_le hv) (local_rank hp hv)
  have inv := right_of_equal_width (.eqRefl _) (left_inverse B k k (row_basis_full hp hv))
  have rep : Γ ⊢[PRAAx] matEq Y (matMul U B b k k) b k :=
    matEq_trans eq (matEq_trans (matMul_congr_right A b m k (rowBasis_span_eq p V m k hp (width_le hv)))
      (matEq_symm (matMul_assoc A S B b m k k)))
  have back := matEq_trans (matMul_congr_left Z b k k rep) (matMul_inverse_pair_right U b inv)
  have hu := (rowLatticeVal_congr_matEq p _ U b k hp (width_le hy) back
    (local_rank hp (full_columns_mul hy (full_of_left_inverse inv)))).andE₁
  have a := rowLatticeVal_congr_matEq p Y _ b k hp (width_le hy) rep (local_rank hp hy)
  have c := rowLatticeVal_mul_right p U B b k hp (width_le hy) hu det.andE₁
  refine .andI hu ?_
  ipra_zlc a.andE₂ + c.andE₂ + det.andE₂

theorem return_gain (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul R V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k)) :
    let F := matMul R V b m k
    let X := onSaturation p R V b m k
    let Y := onSaturation p W F m b k
    Γ ⊢[PRAAx] hasFullColRank p X b k ⋏ hasFullColRank p Y m k ⋏
      ZT.eq (value p (determinant T k)) (rowLatticeVal p X b k + rowLatticeVal p Y m k) := by
  intro F X Y
  have ht := full_columns_mul hv (RationalFullRank.full_of_nonzero T k nz)
  have hf := full_of_recovery ht act
  have out := saturated_gain (A := R) hp hv hf (matEq_refl F b k)
  have ret := saturated_gain hp hf ht act
  have total := rowLatticeVal_mul_right p V T m k hp (width_le hv) (local_rank hp hv) nz
  refine .andI out.andE₁ (.andI ret.andE₁ ?_)
  ipra_zlc out.andE₂ + ret.andE₂ - total.andE₂

theorem return_floor (s t : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul R V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k)) :
    let F := matMul R V b m k
    let X := onSaturation p R V b m k
    let Y := onSaturation p W F m b k
    Γ ⊢[PRAAx] zle (optCarryGain p X b k s + optCarryGain p Y m k t)
      (value p (determinant T k)) := by
  intro F X Y
  have h := return_gain hp hv act nz
  have hb := width_le (full_of_recovery
    (full_columns_mul hv (RationalFullRank.full_of_nonzero T k nz)) act)
  have a := optCarryGain_le_rowLatticeVal p X b k s hp hb h.andE₁
  have c := optCarryGain_le_rowLatticeVal p Y m k t hp (width_le hv) h.andE₂.andE₁
  ipra_zle zsl a + zsl c with ZT.toZ_eq h.andE₂.andE₂

#print axioms saturated_gain
#print axioms return_gain
#print axioms return_floor

end LeanProofs.IPRA.Analysis.RationalLocalLattice
