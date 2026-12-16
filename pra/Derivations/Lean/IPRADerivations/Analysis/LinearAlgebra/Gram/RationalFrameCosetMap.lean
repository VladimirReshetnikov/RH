import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetMatch

/-! # Recognize a change between two source types without their lifts -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIntegralBlocks (integerRect integer_mul)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalBlockTriangular (matAdd_comm matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectQuotient)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {X R Z M q t W G ctx : PTm n} {decoder : PTm 2}

open RationalLocalQuotient (difference_of_sum)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalResidualBlock (integer_of_matEq)
variable {L D B Y H : PTm n}

open RationalLatticeBox (rectKey_congr rectKey_mul_left rectKey_lt subst_rectKey)
open RationalIntegralBlocks (integer_identity)
variable {A : PTm n}

open LeanProofs.IPRA.Foundations.FilteredEnumeration (included rank eq_of_rank_transport)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalPrimeValuation (subst_nonzero)

namespace CosetTable

variable {k m : PTm n}

variable {P : CosetTable}

open RationalLatticeBox (rectKey)
variable {F : PTm 2} {J T h : PTm n}

def change (G H J T B Z q t h : PTm n) :=
  integerMatrix B q ⋏ matEq (metricGram G B q q) H q q ⋏
    matEq (matMul B Z q q t) Z q t ⋏ respects J T B q h

def inverse (G H J T B A Z q t h : PTm n) :=
  change G H J T B Z q t h ⋏ change H G T J A Z q t h ⋏
    matEq (matMul B A q q q) (identityMat q) q q ⋏
    matEq (matMul A B q q q) (identityMat q) q q

ipra_subst change [subst_integerMatrix,subst_matEq,subst_metricGram,subst_matMul,subst_respects]
ipra_subst inverse [subst_change,subst_matEq,subst_matMul,subst_identityMat]

theorem inverse_of_residue (e : Γ ⊢[PRAAx] residueEquiv G H J T X Y B A Z M q t h) :
    Γ ⊢[PRAAx] inverse G H J T B A Z q t h := by
  unfold residueEquiv residueArrow at e
  ipra_rcases e as ⟨⟨ib,gb,fb,_⟩,lb,⟨ia,ga,fa,_⟩,la,ab,ba⟩
  exact .andI (.andI ib (.andI gb (.andI fb lb)))
    (.andI (.andI ia (.andI ga (.andI fa la))) (.andI ab ba))

def acceptsInverse (P : CosetTable) (G H J T B Z M q t h ctx : PTm n) :=
  Fm.all (inverse (Syn.shift G) (Syn.shift H) (Syn.shift J) (Syn.shift T)
    (Syn.shift B) (var 0) (Syn.shift Z) (Syn.shift q) (Syn.shift t) (Syn.shift h) ⟶
    P.accepts (Syn.shift B) (Syn.shift M) (Syn.shift q) (Syn.shift ctx) ⋏
      P.accepts (var 0) (Syn.shift M) (Syn.shift q) (Syn.shift ctx))

def acceptsChanges (P : CosetTable) (G H J T Z M q t h ctx : PTm n) :=
  Fm.all (P.acceptsInverse (Syn.shift G) (Syn.shift H) (Syn.shift J) (Syn.shift T)
    (var 0) (Syn.shift Z) (Syn.shift M) (Syn.shift q) (Syn.shift t) (Syn.shift h) (Syn.shift ctx))

ipra_subst acceptsInverse [Syn.subst_shift,Syn.shift_subst,subst_inverse,subst_accepts]
ipra_subst acceptsChanges [Syn.subst_shift,Syn.shift_subst,subst_acceptsInverse]

theorem accepts_of_inverse (ok : Γ ⊢[PRAAx] P.acceptsChanges G H J T Z M q t h ctx)
    (e : Γ ⊢[PRAAx] inverse G H J T B A Z q t h) :
    Γ ⊢[PRAAx] P.accepts B M q ctx ⋏ P.accepts A M q ctx := by
  have r : Γ ⊢[PRAAx] P.acceptsInverse G H J T B Z M q t h ctx := by
    ipra_elim ok at B using [acceptsChanges,subst_acceptsInverse]
  ipra_elim r at A with [e] using [acceptsInverse,subst_inverse,subst_accepts]

#print axioms inverse_of_residue
#print axioms accepts_of_inverse

end CosetTable


end LeanProofs.IPRA.Analysis.RationalSplitColumn
