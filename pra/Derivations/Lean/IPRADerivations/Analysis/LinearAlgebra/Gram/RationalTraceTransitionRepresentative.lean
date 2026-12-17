import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJointKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTransitionBridge
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceCorrection

/-! # A common representative suffices for the frame transition

The relevant columns are the selected generators and the embedded
kernel of the difference and test rows, restricted once more by the
source projection. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.FrameMaps

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matAdd zeroMat)
open RationalInnerInverse (jointColumns kernel joint_kernel)
open RationalIntegralPlane (standardColumns compatible_of_representative)
open RationalIntegralProjection (targetColumns paddedSection)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y : FrameLift n} {s : Side n}
variable {M C F E O H U V p h r d b j t e B L R : PTm n}

def restrictedColumns (p h r : PTm n) (s : Side n) (E F O H U V b j t e d : PTm n) :=
  let m := s.generators
  let A := targetColumns F (standardColumns p h r d) t d r m
  let D := vcatMat (matSub U V b b) (forms H s.tests b e) b e b
  let Z := jointColumns A (matMul E O d j b) D d m b (b+e)
  matMul Z (kernel (matMul F Z t d (m+b)) t (m+b)) d (m+b) (m+b)

theorem fits_of_representative (hm : Γ ⊢[PRAAx] le one M)
    (left : Γ ⊢[PRAAx] x.reduced C M d)
    (right : Γ ⊢[PRAAx] y.reduced C M d)
    (rep : let W := restrictedColumns p h r s E F O H U V b j t e d
           let S := standardColumns p h r d
           let k := s.generators+b
           Γ ⊢[PRAAx] matEq W (matAdd (matMul S L d r k) B d k) d k ⋏
             matEq (matMul y.matrix B d d k)
               (matAdd (matMul S R d r k) (matMul x.matrix W d d k) d k) d k) :
    Γ ⊢[PRAAx] fits y.matrix p h r s E F (y.quotient x d) O H U V b j t e d := by
  let m := s.generators
  let A := targetColumns F (standardColumns p h r d) t d r m
  let D := vcatMat (matSub U V b b) (forms H s.tests b e) b e b
  let Z := jointColumns A (matMul E O d j b) D d m b (b+e)
  exact compatible_of_representative (U := Z) (L := L) (R := R) (V := B) hm left right rep

/-- Work with an arbitrary decomposition of a column in the restricted
span. The representative and its two coordinate matrices are unpriced. -/
theorem fits_of_lifts (hm : Γ ⊢[PRAAx] le one M)
    (left : Γ ⊢[PRAAx] x.reduced C M d)
    (right : Γ ⊢[PRAAx] y.reduced C M d)
    (lift : let S := standardColumns p h r d
            let D := vcatMat (matSub U V b b) (forms H s.tests b e) b e b
            let k := s.generators+b
            ∀ W L₀ Z : PTm n,
            (Γ ⊢[PRAAx] matEq (matMul F W t d k) (zeroMat t k) t k) →
            (Γ ⊢[PRAAx] matEq (matMul D Z (b+e) b k) (zeroMat (b+e) k) (b+e) k) →
            (Γ ⊢[PRAAx] matEq W (matAdd (matMul S L₀ d r k)
              (matMul (matMul E O d j b) Z d b k) d k) d k) →
            ∃ B L R : PTm n, Γ ⊢[PRAAx] matEq W (matAdd (matMul S L d r k) B d k) d k ⋏
              matEq (matMul y.matrix B d d k)
                (matAdd (matMul S R d r k) (matMul x.matrix W d d k) d k) d k) :
    Γ ⊢[PRAAx] fits y.matrix p h r s E F (y.quotient x d) O H U V b j t e d := by
  let S := standardColumns p h r d
  let A := paddedSection (matMul F S t d r) t r s.generators
  let D := vcatMat (matSub U V b b) (forms H s.tests b e) b e b
  have cols := joint_kernel (Γ := Γ) S A (matMul E O d j b) D F d r s.generators b (b+e) t
  obtain ⟨B,L,R,ok⟩ := lift _ _ _ cols.andE₁ cols.andE₂.andE₁ cols.andE₂.andE₂
  exact fits_of_representative (B := B) (L := L) (R := R) hm left right ok

#print axioms fits_of_lifts
#print axioms fits_of_representative

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.FrameMaps
