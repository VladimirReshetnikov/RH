import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIndexPresentation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSelection

/-! # Removing an integral direct summand preserves the saturation index

The hypothesis L Q = U with Q integral ensures that the summand is
already in the original column lattice. A rational lift would only
put it in the saturation and would not suffice for this conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalBlockTriangular (matEq_hcatMat)
open RationalIntegralBlocks (integerRect integer_mul integer_hcat integer_vcat integer_add integer_neg
  integer_identity identity_pair)
open RationalIntegralProjection (rank selected)
open RationalMatrixAlgebra
open RationalBorderedColumns (hcat_direct)
open RationalCommonIndex (frameIndex)
open RationalImageIntersection (directSum directSum_integer directSum_magnitude)
open RationalIntegralPlane (pair_magnitude)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L U R Q d m l : PTm n}

theorem removal_index (il : Γ ⊢[PRAAx] integerRect L d m)
    (iu : Γ ⊢[PRAAx] integerRect U d l) (ir : Γ ⊢[PRAAx] integerRect R l d)
    (iq : Γ ⊢[PRAAx] integerRect Q m l)
    (left : Γ ⊢[PRAAx] matEq (matMul R U l d l) (identityMat l) l l)
    (lift : Γ ⊢[PRAAx] matEq (matMul L Q d m l) U d l) :
    let P := removeColumns L U R d m l
    Γ ⊢[PRAAx] rank L d m ≐ l + rank P d m ⋏ frameIndex P d m ≐ frameIndex L d m := by
  intro P
  let a := rank P d m
  let A := directSum (identityMat l) (change P d m) l a l a
  have ip := remove_integer il iu ir
  ipra_rcases split_basis (Γ := Γ) (.eqRefl (rank P d m)) as ⟨ib,id',inv⟩
  ipra_rcases spec ip as ⟨ic,_,_,back,_⟩
  have ii := integer_identity (Γ := Γ) l
  have ia := directSum_integer ii ic
  have mag := (directSum_magnitude ii ic ia (matEq_refl A _ _)).eqTrans
    ((congrMul (pair_magnitude (identity_pair l)) (.eqRefl _)).eqTrans (one_mul _))
  have pos := le_congr (.eqRefl _) mag.eqSymm (index_positive ip)
  have inj := join_reader left (kill_basis (kill_remove L m left)) inv
  have ie := integer_vcat ir (integer_add id' (integer_neg (integer_mul (integer_mul id' iu) ir)))
  have sel := selected (Γ := Γ) P d m
  have ix := integer_mul ir il
  have ij := integer_vcat ix sel.andE₁
  have iv := integer_hcat iq (remove_integer sel.andE₂.andE₁ iq ix)
  have cols := matEq_trans (hcat_direct U (basis P d m) (identityMat l) (change P d m) d l a l a)
    (matEq_hcatMat (matMul_id_right U d l) back)
  have eq := matEq_trans (matMul_congr_left (joinedMap L U R d m l) d (l+a) m cols)
    (joined_recover L U R d m l)
  have idx := presentation_index il (integer_hcat iu ib) ie ia ij iv inj (joined_split left lift) pos eq
  exact .andI idx.andE₁ (idx.andE₂.eqTrans mag).eqSymm

#print axioms removal_index

end LeanProofs.IPRA.Analysis.RationalFrameIndex
