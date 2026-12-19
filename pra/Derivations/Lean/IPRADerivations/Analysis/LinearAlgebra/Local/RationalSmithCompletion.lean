import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

/-! # Completing a rectangular matrix with no local loss

For a full-column-rank matrix V over the rationals, append the last
columns of the inverse left Smith transform at p. These columns are
p-integral and the completed determinant realizes the valuation of
the row lattice. This completion may depend on p. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Analysis.RationalSmithCompletion

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalPrimeValuation (nonzero value congr_value)
open RationalMatrixAlgebra
open RationalBlockMatrices (subMat hcatMat blockDiagMat determinant_blockDiag_id_right)
open RationalBlockTriangular (matEq_hcatMat)
open RationalLocalInversion (ratSmithL ratSmithLinv rat_local_smith_unimodular_left)
open RationalLocalLattice (hasFullColRank rowLatticeVal rowBasis rowBasisSpan
  rowBasis_span_eq rowBasis_det_val matMul_hcat_blockDiag)
open RationalLocalDefect (integralRect_subMat matEq_hcat_subMat)
open RationalDeterminantValuation (det_val_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tail (p V u c : PTm n) :=
  subMat (ratSmithLinv p V (u+c) u) zero u (u+c) c

theorem smith_completion (p V u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] hasFullColRank p V (u+c) u) :
    let N := u+c
    let Z := tail p V u c
    let B := hcatMat V Z N u c
    Γ ⊢[PRAAx] integralRect p Z N c ⋏ nonzero (determinant B N) ⋏
      ZT.eq (value p (determinant B N)) (rowLatticeVal p V N u) := by
  intro N Z B
  let J := ratSmithLinv p V N u
  let R := rowBasis p V N u
  let D := blockDiagMat R (identityMat c) u c
  have inv := unimodular_symm p _ _ N (rat_local_smith_unimodular_left p V N u hp)
  have unit := unimodular_det_unit p J _ N hp inv
  have top := rowBasis_det_val p V N u hp (le_add_right u c) rank
  have diag := congr_value p (determinant D N) _ hp top.andE₁ (determinant_blockDiag_id_right R u c)
  have prod := det_val_mul_right hp unit.andE₁ diag.andE₁
  have factor : Γ ⊢[PRAAx] matEq (matMul J D N N N) B N N :=
    matEq_trans (matMul_congr_left D N N N (matEq_hcat_subMat J N u c))
      (matEq_trans (matMul_hcat_blockDiag (rowBasisSpan p V N u) Z R (identityMat c) N u c)
        (matEq_hcatMat (matEq_symm (rowBasis_span_eq p V N u hp (le_add_right u c)))
          (matMul_id_right Z N c)))
  have det := congr_value p (determinant B N) _ hp prod.andE₁
    (determinant_congr_matEq _ _ N (matEq_symm factor))
  refine .andI (integralRect_subMat p J zero u N c N N
    (le_congr (zero_add N).eqSymm (.eqRefl _) (le_refl _)) (le_refl N) inv.andE₁)
    (.andI det.andE₁ (ZT.derive ?_))
  rw [ZT.toZ_eq det.andE₂,ZT.toZ_eq prod.andE₂,ZT.toZ_add,ZT.toZ_eq unit.andE₂,
    ZT.toZ_eq diag.andE₂,ZT.toZ_eq top.andE₂,ZT.toZ_ofNat,Q.mk_zero,map_zero,_root_.zero_add]

#print axioms smith_completion

end LeanProofs.IPRA.Analysis.RationalSmithCompletion
