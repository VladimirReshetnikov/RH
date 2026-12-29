import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSplitSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitCover
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignature

/-! # The scalar summand at a matched input

At the code of a member of a shear piece, the piece and residue
tests both give one. The signature test gives back the original
unit value. These statements concern one summand, before adding
other codes in the same piece. -/

set_option autoImplicit false
set_option maxHeartbeats 1230000
set_option maxRecDepth 23800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open Primes (prime)
open PackedRectangle (shearPiece pieceCode pieceModulus pieceDepth pieceBit_iff
  pointData pointWeights pointWeights_at localPack size signatureWeight signatureArgs
  splitMatch splitData splitKey splitMark splitIntegrals)
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalEq)
open RationalDivision (multiply_one_left rationalEq_of_eq rationalEq_trans rationalEq_recode)
open RationalGaussianEmbedding (scalarOne scalarZero)
open RationalMatrixAlgebra (condVal condVal_one isEq_of_eq)
open RationalMatrixHorner (coefficientsIntegral)
open RationalMatrixValuation (traceSignature)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x i w d y z W T K b : PTm n}

theorem member_pointWeight (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K) :
    let j := pieceCode p a m z K
    let w := pointData p a m d y z W T (localPack p one m m K)
    Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m) ⋏ inst2 (pointWeights F) j w ≐ scalarOne := by
  ipra_obtain ⟨on,r,_⟩ := shearPiece.selected hp hf h
  have c := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp on
  exact .andI c.andE₁ (ipra_chain [pointWeights_at _ _ _ _ _ _ _ _ _ _ _,
    condVal_one on,condVal_one (isEq_of_eq r)])

theorem member_unitTerms (D : PTm 2) (u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K)
    (e : Γ ⊢[PRAAx] b ≐ traceSignature p (pieceDepth a) m (m+a) K) :
    let j := pieceCode p a m z K
    let q := pieceModulus p a
    let w := pointData p a m d y z W T (localPack p one m m K)
    let t := signatureArgs p (a+pieceDepth a) (pieceDepth a) m (m+a) b u
    Γ ⊢[PRAAx] lt j (size q m m) ⋏ rationalEq
      (inst2 (unitTerms (pointWeights F) (signatureWeight D)) j (massData q m t w))
      (unitValue D q m u j) := by
  ipra_obtain ⟨low,hit⟩ := member_pointWeight hp hf h
  have key := (shearPiece.signature (m+a) hp hf h).eqTrans e.eqSymm
  have value := unitValue_signature_hit D (pieceModulus p a) u key
  refine .andI low (rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode _))
  exact ipra_chain [unitTerms_at _ _ _ _ _ _ _,RationalAlgebra.multiply_congr hit value,
    multiply_one_left _]

theorem match_unitTerms (D : PTm 2) (u C : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (hi : Γ ⊢[PRAAx] lt i L) (h : Γ ⊢[PRAAx] splitMatch F G B p a m L x K i w) :
    let q := pieceModulus p a
    let b := splitData G B p a m L x i
    let j := pieceCode p a m (fstT w) K
    let test := pointData p a m (fstT b) (fstT (sndT b)) (fstT w) (fstT (sndT w)) (sndT (sndT w))
      (localPack p one m m K)
    let t := signatureArgs p (a+pieceDepth a) (pieceDepth a) m (m+a) (splitKey G p a m x i) u
    Γ ⊢[PRAAx] condVal (splitMark G p a m L x i w) C scalarZero ≐ C ⋏
      lt j (size q m m) ⋏ rationalEq
        (inst2 (unitTerms (pointWeights F) (signatureWeight D)) j (massData q m t test))
        (unitValue D q m u j) :=
  .andI (condVal_one h.andE₁) (member_unitTerms D u hp (splitIntegrals.atIndex tab hi)
    h.andE₂.andE₂ h.andE₂.andE₁)

#print axioms member_pointWeight
#print axioms member_unitTerms
#print axioms match_unitTerms

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
