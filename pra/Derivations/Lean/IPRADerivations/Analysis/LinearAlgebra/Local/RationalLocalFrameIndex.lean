import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstantGramIndex
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredLattice

/-! # Exact norm order of the local constant frame

Appending zero rows leaves the Gram matrix unchanged. Adjoining
standard basis vectors does not change the determinant. At a
prime the surviving order is twice the shifted row lattice order,
multiplied by the degree of the monic modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalConstantFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices
open RationalBlockTriangular
open RationalDivision (rationalEq_trans rationalEq_multiply_congr)
open RationalFullRankSolver (fullColumns complete localFrame)
open RationalLocalLattice (rowBasis rowLatticeVal rowBasis_det_val width_le determinant_scaleMat_ratio_val)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMeasuredLattice (gram_order)
open RationalMonicGramPrime (rational)
open RationalPolynomialPadding (pad)
open RationalPrimeValuation (value nonzero ratio value_multiply value_power congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k l h p W M : PTm n}

theorem cross_zero_tail (A l t : PTm n) :
    let U := vcatMat A (zeroMat t l) l t l
    Γ ⊢[PRAAx] matEq (cross U U (l+t) l) (cross A A l l) l l := by
  intro U
  have top := transpose_vcatMat (Γ := Γ) A (zeroMat t l) l t l
  refine matEq_trans (matMul_congr_left U l (l+t) l top) ?_
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _) ?_
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_zero_right _ _ _ _)) ?_
  exact matAdd_zero_right _ _ _

theorem complete_gram (A : PTm n) (hk : Γ ⊢[PRAAx] le k l) (hl : Γ ⊢[PRAAx] le l h) :
    let U := complete A k l h
    Γ ⊢[PRAAx] rationalEq (determinant (cross U U h l) l)
      (multiply (determinant A k) (determinant A k)) := by
  intro U
  let B := blockDiagMat A (identityMat (monus l k)) k (monus l k)
  have g := cross_zero_tail (Γ := Γ) B l (monus h l)
  dsimp only at g
  ipra_rw [← eq_add_of_le hl] at g using [subst_cross,subst_matEq]
  have d := determinant_blockDiag_id_right (Γ := Γ) A k (monus l k)
  ipra_rw [← eq_add_of_le hk] at d using [subst_rationalEq,subst_determinant]
  refine rationalEq_trans (determinant_congr_matEq _ _ _ g) ?_
  refine rationalEq_trans (determinant_matMul (transpose B l l) B l) ?_
  exact rationalEq_multiply_congr (rationalEq_trans (determinant_transpose B l) d) d

theorem local_frame_order (w : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns W M k)
    (hk : Γ ⊢[PRAAx] le k l) (hl : Γ ⊢[PRAAx] le l h) :
    let V := localFrame p (ratio p w.pos w.neg) W M k l h
    let c := determinant (cross V V h l) l
    let u := ZT.ofNat k*w + rowLatticeVal p W M k
    Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) (u+u) := by
  intro V c u
  let A := scaleMat (ratio p w.pos w.neg) (rowBasis p W M k) k k
  have row := rowBasis_det_val p W M k hp (width_le rank) (gram_order hp rank).andE₁
  have a := determinant_scaleMat_ratio_val p _ _ w.pos w.neg hp row.andE₁
  have b := value_multiply p _ _ hp a.andE₁ a.andE₁
  have t := congr_value p c _ hp b.andE₁ (complete_gram A hk hl)
  refine .andI t.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq t.andE₂, ZT.toZ_eq b.andE₂]
  simp only [u,ZT.toZ_add,ZT.toZ_eq a.andE₂,ZT.toZ_eq row.andE₂]

theorem local_frame_norm_order (F m d : PTm n) (w : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] fullColumns W M k)
    (hk : Γ ⊢[PRAAx] le k l) (hl : Γ ⊢[PRAAx] le l h) :
    let V := localFrame p (ratio p w.pos w.neg) W M k l h
    let U := pad (frame V h l d) d h l
    let z := rational F m U U h l (d+d)
    let u := ZT.ofNat k*w + rowLatticeVal p W M k
    Γ ⊢[PRAAx] nonzero z ⋏ ZT.eq (value p z) (ZT.ofNat m*(u+u)) := by
  intro V U z u
  have c := local_frame_order w hp rank hk hl
  have b := value_power p _ m hp c.andE₁
  have t := congr_value p z _ hp b.andE₁ (frame_norm F V V h l m d hm)
  refine .andI t.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq t.andE₂,ZT.toZ_eq b.andE₂,ZT.toZ_mul,ZT.toZ_eq c.andE₂,ZT.toZ_mul]

#print axioms cross_zero_tail
#print axioms complete_gram
#print axioms local_frame_order
#print axioms local_frame_norm_order

end LeanProofs.IPRA.Analysis.RationalConstantFrame
