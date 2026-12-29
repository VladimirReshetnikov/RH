import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSharedRecords
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSharedDepth

/-! # One local splitting test for each trace signature

Each matrix in a finite family comes with its own resolved
relation. At the uniform depth, keep just the relation at the
first occurrence of each signature. The resulting records pass
the integral coefficient and coverage checks at every row. -/

set_option autoImplicit false
set_option maxHeartbeats 1390000
set_option maxRecDepth 26600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField isBlockAlgMat subst_isBlockAlgMat)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixHorner (companionCoefficients)
open RationalPrimeSplitting (resolved subst_resolved)
open RationalSplitColumn (unitBasisEigenrow subst_unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2} {p a s E m h u R L i x : PTm n}

def resolvedRow (G H : PTm 2) (p E u m h x i : PTm n) :=
  let K := inst2 G i x
  integralRect p K (m*h) (m*h) ⋏ isBlockAlgMat E u m m h K ⋏
    resolved E u K m h (inst2 H i x)

def resolvedFamily (G H : PTm 2) (p E u m h L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ resolvedRow G H (Syn.shift p) (Syn.shift E)
    (Syn.shift u) (Syn.shift m) (Syn.shift h) (Syn.shift x) (var 0))

ipra_subst resolvedRow [subst_integralRect,subst_isBlockAlgMat,subst_resolved,subst_inst2]
ipra_subst resolvedFamily [Syn.shift_subst,Syn.subst_shift,subst_resolvedRow]

theorem resolvedFamily.row (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] resolvedRow G H p E u m h x i := by
  ipra_elim fam at i with [hi] using [resolvedFamily,subst_resolvedRow]

theorem resolvedFamily.acceptedRow (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] acceptedRow companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) i := by
  ipra_obtain ⟨hj,key,_⟩ := splitOwner_spec (localFamily G) p a m (readingContext p a m h u R x) hi
  ipra_obtain ⟨width,high,deep,long⟩ := sharedDepth.bounds hj hi depth
  ipra_obtain ⟨ia,ma,out⟩ := resolvedFamily.row fam hj
  ipra_obtain ⟨ib,mb,_⟩ := resolvedFamily.row fam hi
  exact acceptedRow.of_localFamily (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ib)
    (resolved_reading_of_signature hp field prec row hm ia ib ma mb out width high deep long
      (localFamily_key key))

theorem resolvedFamily.accepted (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) :
    Γ ⊢[PRAAx] acceptedTable companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) := by
  unfold acceptedTable
  ipra_enter [hi] with [hp,field,prec,row,hm,fam,depth] using [Fermat.subst_prime,subst_isRatField,
    subst_pieceDepth,subst_unitBasisEigenrow,subst_resolvedFamily,subst_sharedDepth,subst_acceptedRow,
    subst_readingContext]
  exact resolvedFamily.acceptedRow hp field prec row hm fam depth hi

#print axioms resolvedFamily.row
#print axioms resolvedFamily.acceptedRow
#print axioms resolvedFamily.accepted

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
