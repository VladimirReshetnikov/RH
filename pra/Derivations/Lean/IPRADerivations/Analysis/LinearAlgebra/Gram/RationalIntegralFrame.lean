import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRoot
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormalizedMinor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScaledRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledRepresentative

/-! # Two numerical invariants of an integral frame

Compute the minor by dividing out the scale on the last rows.
Compute the term by the integer square root of a determinant
using an integral representative of the adjoint. Neither value
requires evaluating an algebraic number at an infinite place. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
open RationalBlockAlgebraDeterminant (isBlockHermitian isBlockAlgMat)
open RationalBlockMatrices (hcatMat subMat blockDiagMat)
open RationalBlockTriangular (matNeg)
open RationalBorderScale (border)
open RationalCoupled (corner coupled coupled_representative real_basis scaled_rows)
open RationalDeterminantOrder (diagLe)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (starAdjoint regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h H N F Z W L M t R A P B f J i : PTm n}

def frameMinor (M N t h : PTm n) :=
  quo (magnitude (determinant M ((t+one)*h))) (pw N h)

def frameTerm (M P N t h : PTm n) :=
  let b := (t+one)*h
  let X := corner (matNeg (border N h) h h) (t*h) h
  isqrt (magnitude (determinant (coupled M X X P b) (b+b)))

def realColumns (s : TracePair n) (h f J i : PTm n) :=
  let K := matMul (regRep s.E h i) J h h f
  h ≐ f+f ⋏ matEq (matMul s.C J h h f) J h f ⋏ matEq (matMul s.C K h h f) (matNeg K h f) h f ⋏
    nonzero (determinant (hcatMat J K h f f) h)

def integralFrame (s : TracePair n) (M P B N t h : PTm n) :=
  let b := (t+one)*h
  integerMatrix M b ⋏ integerMatrix P b ⋏ integerMatrix B b ⋏ nonzero (determinant M b) ⋏
    matEq (starAdjoint (s.trace h) M (t+one) (t+one) h) P b b ⋏
    matEq M (matMul (blockDiagMat (identityMat (t*h)) (border N h) (t*h) h) B b b b) b b

def productMinor (M t h : PTm n) := magnitude (determinant M ((t+one)*h))

def integralProduct (s : TracePair n) (M P t h : PTm n) :=
  let b := (t+one)*h
  integerMatrix M b ⋏ integerMatrix P b ⋏ nonzero (determinant M b) ⋏
    matEq (starAdjoint (s.trace h) M (t+one) (t+one) h) P b b

/-- The determinant is integral after scaling the last block of rows.
One can keep the full determinant by taking k = 1. -/
theorem of_product (s : TracePair n) {k c d : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (hk : Γ ⊢[PRAAx] le one k)
    (size : Γ ⊢[PRAAx] k*c ≐ pw N h*frameTerm M P N t h)
    (factor : Γ ⊢[PRAAx] k*d ≐ productMinor M t h)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian s.E s.a s.C s.v h s.G)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (move : Γ ⊢[PRAAx] s.motion H h N F Z W L)
    (hl : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a one s.v h L)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H (s.v*h)))
    (real : Γ ⊢[PRAAx] s.realColumns h f J i)
    (int : Γ ⊢[PRAAx] s.integralProduct M P t h)
    (hm : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a (t+one) (t+one) h M)
    (action : Γ ⊢[PRAAx] matEq (matMul F R (s.v*h) (s.v*h) (t*h+h))
      (matMul (hcatMat A (matNeg Z (s.v*h) h) (s.v*h) (t*h) h) M
        (s.v*h) (t*h+h) (t*h+h)) (s.v*h) (t*h+h))
    (row : Γ ⊢[PRAAx] matEq (matMul L R h (s.v*h) (t*h+h))
      (scaleMat (natCode N) (subMat (identityMat (t*h+h)) (t*h) zero h (t*h+h))
        h (t*h+h)) h (t*h+h)) :
    Γ ⊢[PRAAx] le one d ⋏ s.sizes h N c d := by
  dsimp only [integralProduct] at int
  ipra_rcases int as ⟨im,ip,inv,ep⟩
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  have hd := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl one) factor.eqSymm inv)
  have minor := rationalEq_trans (abs_integer _ (determinant_denominator_one _ _ im))
    (rationalEq_of_eq (natCode_congr factor.eqSymm))
  have other := coupled_representative N dim (matEq_refl M _ _) ep im ip
  have norm := s.coupled_norm N reg.andE₁ reg.andE₂.andE₁ reg.andE₂.andE₂.andE₁ hh hm inv
  dsimp only [realColumns] at real
  ipra_rcases real as ⟨width,fixed,anti,nzBasis⟩
  have basis := real_basis width fixed anti nzBasis
  have term := s.integral_norm reg basis (rationalEq_trans (rationalEq_symm other.andE₁) norm) other.andE₂
  exact .andI hd (s.of_frame hh hk size reg herm cap move hl nz hd hm action row minor term)

theorem of_integral (s : TracePair n)
    (hh : Γ ⊢[PRAAx] le one h) (hn : Γ ⊢[PRAAx] le one N)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian s.E s.a s.C s.v h s.G)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (move : Γ ⊢[PRAAx] s.motion H h N F Z W L)
    (hl : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a one s.v h L)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H (s.v*h)))
    (real : Γ ⊢[PRAAx] s.realColumns h f J i)
    (int : Γ ⊢[PRAAx] s.integralFrame M P B N t h)
    (hm : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a (t+one) (t+one) h M)
    (action : Γ ⊢[PRAAx] matEq (matMul F R (s.v*h) (s.v*h) (t*h+h))
      (matMul (hcatMat A (matNeg Z (s.v*h) h) (s.v*h) (t*h) h) M
        (s.v*h) (t*h+h) (t*h+h)) (s.v*h) (t*h+h))
    (row : Γ ⊢[PRAAx] matEq (matMul L R h (s.v*h) (t*h+h))
      (scaleMat (natCode N) (subMat (identityMat (t*h+h)) (t*h) zero h (t*h+h))
        h (t*h+h)) h (t*h+h)) :
    Γ ⊢[PRAAx] le one (frameMinor M N t h) ⋏
      s.sizes h N (frameTerm M P N t h) (frameMinor M N t h) := by
  dsimp only [integralFrame] at int
  ipra_rcases int as ⟨im,ip,ib,inv,ep,eq⟩
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  have div := scaled_rows dim inv im ib eq
  have hk := pw_one_le hn h
  have factor := (eq_of_dvd' (Common.pos_of_one_le hk) div).eqSymm
  exact s.of_product hh hk (.eqRefl _) factor reg herm cap move hl nz real
    (.andI im (.andI ip (.andI inv ep))) hm action row

#print axioms of_product
#print axioms of_integral

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
