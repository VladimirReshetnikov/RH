import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarFixed
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingBasis

/-! # Transporting a column of the regular representation

Let J turn multiplication by the i-th basis element into an operator U.
If U commutes with multiplication in the target algebra, the two ways
to multiply the transported columns agree after scaling by J e, the
image of the source unit. J need not send e to the target unit. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalRegularTransport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalCommutingBasis (unit_at)
open RationalCoupled (algMul_comm)
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol regRep regRep_stdCol isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F e a J U i d : PTm n}

private theorem column (x : PTm n) (src : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (hi : Γ ⊢[PRAAx] lt i d)
    (law : Γ ⊢[PRAAx] matEq (matMul J (entry E i) d d d) (matMul U J d d d) d d) :
    Γ ⊢[PRAAx] matEq (matMul J (matMul (regRep E d x) (stdCol d i) d d one) d d one)
      (matMul U (matMul J x d d one) d d one) d one :=
  ipra_chain matEq_trans [
    matMul_congr_right J d d one (algMul_comm src x (stdCol d i)),
    matMul_congr_right J d d one (matMul_congr_left x d d one (regRep_stdCol E d i hi)),
    matEq_symm (matMul_assoc J (entry E i) x d d d one),
    matMul_congr_left x d d one law,matMul_assoc U J x d d d one]

private theorem exchange {R S : PTm n} (z : PTm n) (h : Γ ⊢[PRAAx] commutes R S d) :
    Γ ⊢[PRAAx] matEq (matMul R (matMul S z d d one) d d one)
      (matMul S (matMul R z d d one) d d one) d one :=
  matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left z d d one h) (matMul_assoc _ _ _ _ _ _ _))

theorem scaled_column (x : PTm n) (src : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (dst : Γ ⊢[PRAAx] isCommRatAlg F a d) (hi : Γ ⊢[PRAAx] lt i d)
    (law : Γ ⊢[PRAAx] matEq (matMul J (entry E i) d d d) (matMul U J d d d) d d)
    (he : Γ ⊢[PRAAx] commutes (regRep F d (matMul J e d d one)) U d)
    (hx : Γ ⊢[PRAAx] commutes (regRep F d (matMul J x d d one)) U d) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (matMul (regRep F d (matMul J e d d one)) J d d d)
        (regRep E d x) d d d) (stdCol d i) d d one)
      (matMul (matMul (regRep F d (matMul J x d d one)) J d d d) (stdCol d i) d d one) d one := by
  let v := stdCol d i
  let z := matMul J x d d one
  let b := matMul J e d d one
  let L := regRep F d b
  let R := regRep F d z
  have image : Γ ⊢[PRAAx] matEq (matMul U b d d one) (matMul J v d d one) d one :=
    ipra_chain matEq_trans [
      matEq_symm (matMul_assoc U J e d d d one),
      matMul_congr_left e d d one (matEq_symm law),
      matMul_assoc J (entry E i) e d d d one,
      matMul_congr_right J d d one (unit_at src.andE₁.andE₁ hi)]
  exact ipra_chain matEq_trans [
    matMul_assoc (matMul L J d d d) (regRep E d x) v d d d one,
    matMul_assoc L J (matMul (regRep E d x) v d d one) d d d one,
    matMul_congr_right L d d one (column x src hi law),
    exchange z he, matMul_congr_right U d d one (algMul_comm dst b z),
    matEq_symm (exchange b hx), matMul_congr_right R d d one image,
    matEq_symm (matMul_assoc R J v d d d one)]

#print axioms scaled_column

end LeanProofs.IPRA.Analysis.RationalRegularTransport
