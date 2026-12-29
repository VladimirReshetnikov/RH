import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeFactorRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient

/-! # Evaluation of an arbitrary regular multiplication matrix

Test the two rows L Z (u L) and L Z on each standard column Eᵢ u.
Since Z commutes with Eᵢ, both tests reduce to aᵢ L Z u, where aᵢ
is an eigenvalue of Eᵢ at the chosen precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockAlgebraDeterminant (inRegAlg_iff_comm_basis)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixValuation (actsLeft subst_actsLeft modAt subst_modAt read_product
  leftAt scaleAt eqAt symmAt transAt onColumns of_columns)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg
  isRatAlg_rightUnit_at stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E h L u Z i a : PTm n}

def hasLeftValue (p k T h L : PTm n) :=
  Fm.ex (actsLeft (Syn.shift p) (Syn.shift k) (Syn.shift T) (Syn.shift L) (Syn.shift h) one (var 0))

def basisEigenrow (p k E h L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    hasLeftValue (Syn.shift p) (Syn.shift k) (entry (Syn.shift E) (var 0)) (Syn.shift h) (Syn.shift L))

ipra_subst hasLeftValue [subst_actsLeft]
ipra_subst basisEigenrow [subst_hasLeftValue,subst_entry]

theorem basisEigenrow_at (eig : Γ ⊢[PRAAx] basisEigenrow p k E h L)
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] hasLeftValue p k (entry E i) h L := by
  ipra_elim eig at i with [hi] using [basisEigenrow,subst_hasLeftValue,subst_entry]

private theorem row_column (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (iu : Γ ⊢[PRAAx] integralRect p u h one) (il : Γ ⊢[PRAAx] integralRect p L one h)
    (lu : Γ ⊢[PRAAx] modAt p k (matMul L u one h one) (identityMat one) one one)
    (iz : Γ ⊢[PRAAx] integralRect p Z h h) (mem : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (hi : Γ ⊢[PRAAx] lt i h) (act : Γ ⊢[PRAAx] actsLeft p k (entry E i) L h one a) :
    let v := stdCol h i
    let R := matMul L Z one h h
    Γ ⊢[PRAAx] modAt p k (matMul (matMul R (matMul u L h one h) one h h) v one h one)
      (matMul R v one h one) one one := by
  intro v R
  have allComm := (inRegAlg_iff_comm_basis E u h Z alg).iffMp mem
  have comm : Γ ⊢[PRAAx] matEq (matMul Z (entry E i) h h h)
      (matMul (entry E i) Z h h h) h h := by
    ipra_elim allComm at i with [hi] using [subst_matEq,subst_matMul,subst_entry]
  have col : Γ ⊢[PRAAx] matEq (matMul (entry E i) u h h one) (stdCol h i) h one :=
    isRatAlg_rightUnit_at alg.andE₁ hi
  have zu := integralRect_matMul _ _ _ _ _ _ hp iz iu
  have lzu := integralRect_matMul _ _ _ _ _ _ hp il zu
  have eval := transAt hp (read_product hp act iu) (scaleAt a hp lu)
  refine transAt hp (eqAt hp ?_) (transAt hp (leftAt hp lzu eval) ?_)
  · dsimp only [R,v]
    ipra_mat_mul [col]
  refine transAt hp (eqAt hp (matEq_trans (scaleMat_mul_left (natCode a) _ _ one one one)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right _ one one)))) ?_
  refine symmAt hp (transAt hp (eqAt hp ?_) (read_product hp act zu))
  dsimp only [R,v]
  ipra_mat_mul [matEq_symm col,comm]

theorem row_regular (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (iu : Γ ⊢[PRAAx] integralRect p u h one) (il : Γ ⊢[PRAAx] integralRect p L one h)
    (lu : Γ ⊢[PRAAx] modAt p k (matMul L u one h one) (identityMat one) one one)
    (iz : Γ ⊢[PRAAx] integralRect p Z h h) (mem : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (eig : Γ ⊢[PRAAx] basisEigenrow p k E h L) :
    let R := matMul L Z one h h
    Γ ⊢[PRAAx] modAt p k (matMul R (matMul u L h one h) one h h) R one h := by
  dsimp only
  apply of_columns hp
  unfold onColumns
  ipra_enter [hi] with [hp,alg,iu,il,lu,iz,mem,eig] using [subst_prime,subst_isCommRatAlg,
    subst_integralRect,subst_modAt,subst_matMul,subst_identityMat,subst_inRegAlg,subst_basisEigenrow,
    subst_stdCol]
  have val := basisEigenrow_at eig hi
  unfold hasLeftValue at val
  ipra_obtain act := val with [hp,alg,iu,il,lu,iz,mem,hi] using [subst_prime,subst_isCommRatAlg,
    subst_integralRect,subst_modAt,subst_matMul,subst_identityMat,subst_inRegAlg,subst_stdCol,
    subst_actsLeft,subst_entry]
  exact row_column hp alg iu il lu iz mem hi act

theorem project_regular (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (iu : Γ ⊢[PRAAx] integralRect p u h one) (il : Γ ⊢[PRAAx] integralRect p L one h)
    (lu : Γ ⊢[PRAAx] modAt p k (matMul L u one h one) (identityMat one) one one)
    (iz : Γ ⊢[PRAAx] integralRect p Z h h) (mem : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (eig : Γ ⊢[PRAAx] basisEigenrow p k E h L) :
    let P := matMul u L h one h
    Γ ⊢[PRAAx] modAt p k (matMul (matMul P Z h h h) P h h h) (matMul P Z h h h) h h := by
  have e := leftAt hp iu (row_regular hp alg iu il lu iz mem eig)
  dsimp only
  exact transAt hp (eqAt hp (by ipra_mat_mul))
    (transAt hp e (eqAt hp (matEq_symm (matMul_assoc u L Z h one h h))))

#print axioms basisEigenrow_at
#print axioms row_regular
#print axioms project_regular

end LeanProofs.IPRA.Analysis.RationalSplitColumn
