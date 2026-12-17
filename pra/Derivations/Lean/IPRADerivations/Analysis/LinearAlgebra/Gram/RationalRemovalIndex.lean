import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIndexPresentation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSelection

/-! # Adjoining or removing an integral direct summand preserves the saturation index

The hypothesis L Q = U with Q integral ensures that the summand is
already in the original column lattice. A rational lift would only
put it in the saturation and would not suffice for this conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (matEq_hcatMat zeroMat)
open RationalIntegralBlocks (integerRect integer_mul integer_hcat integer_vcat integer_add integer_neg
  integer_identity identity_pair)
open RationalIntegralProjection (rank selected)
open RationalMatrixAlgebra
open RationalBorderedColumns (hcat_direct)
open RationalCommonIndex (frameIndex)
open RationalImageIntersection (directSum directSum_integer directSum_magnitude directSum_section)
open RationalIntegralPlane (pair_magnitude)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L U R Q d m l : PTm n}

/-- The presentation may have an arbitrary number of redundant generators. -/
theorem joined_index {P J V t : PTm n} (il : Γ ⊢[PRAAx] integerRect L d m)
    (iu : Γ ⊢[PRAAx] integerRect U d l) (ir : Γ ⊢[PRAAx] integerRect R l d)
    (ip : Γ ⊢[PRAAx] integerRect P d t)
    (left : Γ ⊢[PRAAx] matEq (matMul R U l d l) (identityMat l) l l)
    (zero : Γ ⊢[PRAAx] matEq (matMul R P l d t) (zeroMat l t) l t) :
    let a := rank P d t
    (Γ ⊢[PRAAx] integerRect J (l+a) m) → (Γ ⊢[PRAAx] integerRect V m (l+a)) →
    (Γ ⊢[PRAAx] matEq (matMul J V (l+a) m (l+a)) (identityMat (l+a)) (l+a) (l+a)) →
    (Γ ⊢[PRAAx] matEq (matMul (hcatMat U (frame P d t) d l a) J d (l+a) m) L d m) →
    (Γ ⊢[PRAAx] rank L d m ≐ l+a ⋏ frameIndex L d m ≐ frameIndex P d t) := by
  intro a ij iv split backL
  let A := directSum (identityMat l) (change P d t) l a l a
  ipra_rcases split_basis (Γ := Γ) (.eqRefl (rank P d t)) as ⟨ib,id',inv⟩
  ipra_rcases spec ip as ⟨ic,_,_,back,_⟩
  have ii := integer_identity (Γ := Γ) l
  have ia := directSum_integer ii ic
  have mag := (directSum_magnitude ii ic ia (matEq_refl A _ _)).eqTrans
    ((congrMul (pair_magnitude (identity_pair l)) (.eqRefl _)).eqTrans (one_mul _))
  have pos := le_congr (.eqRefl _) mag.eqSymm (index_positive ip)
  have inj := join_reader left (kill_basis zero) inv
  have ie := integer_vcat ir (integer_add id' (integer_neg (integer_mul (integer_mul id' iu) ir)))
  have cols := matEq_trans (hcat_direct U (basis P d t) (identityMat l) (change P d t) d l a l a)
    (matEq_hcatMat (matMul_id_right U d l) back)
  have eq := matEq_trans (matMul_congr_left J d (l+a) m cols) backL
  have idx := presentation_index il (integer_hcat iu ib) ie ia ij iv inj split pos eq
  exact .andI idx.andE₁ (idx.andE₂.eqTrans mag)

theorem adjoin_index {P : PTm n} (iu : Γ ⊢[PRAAx] integerRect U d l)
    (ir : Γ ⊢[PRAAx] integerRect R l d) (ip : Γ ⊢[PRAAx] integerRect P d m)
    (left : Γ ⊢[PRAAx] matEq (matMul R U l d l) (identityMat l) l l)
    (zero : Γ ⊢[PRAAx] matEq (matMul R P l d m) (zeroMat l m) l m) :
    let L := hcatMat U P d l m
    Γ ⊢[PRAAx] rank L d (l+m) ≐ l + rank P d m ⋏ frameIndex L d (l+m) ≐ frameIndex P d m := by
  have sel := selected (Γ := Γ) P d m
  have ii := integer_identity (Γ := Γ) l
  refine joined_index (integer_hcat iu ip) iu ir ip left zero (directSum_integer ii sel.andE₁)
    (directSum_integer ii sel.andE₂.andE₁)
    (directSum_section (matMul_id_left _ l l) sel.andE₂.andE₂.andE₁) ?_
  exact matEq_trans (hcat_direct U _ _ _ d l (rank P d m) l m)
    (matEq_hcatMat (matMul_id_right U d l) sel.andE₂.andE₂.andE₂)

theorem removal_index (il : Γ ⊢[PRAAx] integerRect L d m)
    (iu : Γ ⊢[PRAAx] integerRect U d l) (ir : Γ ⊢[PRAAx] integerRect R l d)
    (iq : Γ ⊢[PRAAx] integerRect Q m l)
    (left : Γ ⊢[PRAAx] matEq (matMul R U l d l) (identityMat l) l l)
    (lift : Γ ⊢[PRAAx] matEq (matMul L Q d m l) U d l) :
    let P := removeColumns L U R d m l
    Γ ⊢[PRAAx] rank L d m ≐ l + rank P d m ⋏ frameIndex P d m ≐ frameIndex L d m := by
  intro P
  have sel := selected (Γ := Γ) P d m
  have ix := integer_mul ir il
  have ij := integer_vcat ix sel.andE₁
  have iv := integer_hcat iq (remove_integer sel.andE₂.andE₁ iq ix)
  have idx := joined_index il iu ir (remove_integer il iu ir) left (kill_remove L m left)
    ij iv (joined_split left lift) (joined_recover L U R d m l)
  exact .andI idx.andE₁ idx.andE₂.eqSymm

#print axioms joined_index
#print axioms adjoin_index
#print axioms removal_index

end LeanProofs.IPRA.Analysis.RationalFrameIndex
