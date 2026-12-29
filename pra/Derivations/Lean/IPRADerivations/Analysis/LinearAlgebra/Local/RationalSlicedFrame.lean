import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Core.Conjunction

/-! # Complementary frames from a local change of basis

Cut the columns of a basis and the rows of its inverse at the same
index. Each pair retracts onto its own coordinates and kills the
other coordinates. Their two projections sum to the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open RationalBlockMatrices (subMat)
open RationalBlockPartitions (identity_blocks upper lower)
open RationalBlockTriangular (matAdd zeroMat matMul_hcat_vcat)
open RationalLocalDefect (integralRect_splitCols integralRect_splitRows matEq_hcat_subMat
  matEq_vcat_subMat matEq_subMat matEq_subMat_of_hcat matEq_subMat_vcat_top
  matEq_subMat_vcat_bot subMat_matMul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p L V m b r k : PTm n}

/-- Partition the shared dimension in a rectangular product. -/
theorem split_product (A B u v : PTm n) (dim : Γ ⊢[PRAAx] m ≐ b+r) :
    Γ ⊢[PRAAx] matEq (matMul A B u m v)
      (matAdd (matMul (subMat A zero zero u b) (subMat B zero zero b v) u b v)
        (matMul (subMat A zero b u r) (subMat B b zero r v) u r v) u v) u v :=
  ipra_chain matEq_trans [
    matEq_of_eq (matMul_congr (.eqRefl A) (.eqRefl B) (.eqRefl u) dim (.eqRefl v)),
    matEq_matMul (matEq_hcat_subMat A u b r) (matEq_vcat_subMat B b r v),
    matMul_hcat_vcat _ _ _ _ u b r v]

/-- A rectangular left inverse gives the four pairings between the two frames. -/
theorem pairings (inv : Γ ⊢[PRAAx] matEq (matMul L V m k m) (identityMat m) m m)
    (dim : Γ ⊢[PRAAx] m ≐ b+r) :
    Γ ⊢[PRAAx]
      matEq (matMul (subMat L zero zero b k) (subMat V zero zero k b) b k b) (identityMat b) b b ⋏
      matEq (matMul (subMat L b zero r k) (subMat V zero b k r) r k r) (identityMat r) r r ⋏
      matEq (matMul (subMat L zero zero b k) (subMat V zero b k r) b k r) (zeroMat b r) b r ⋏
      matEq (matMul (subMat L b zero r k) (subMat V zero zero k b) r k b) (zeroMat r b) r b := by
  have eid : Γ ⊢[PRAAx] identityMat m ≐ identityMat (b+r) := by
    ipra_congr (identityMat (var 0) : PTm 1) with [dim] using [subst_identityMat]
  have eq := matEq_trans (matEq_congr
    (matMul_congr (.eqRefl L) (.eqRefl V) dim (.eqRefl k) dim) eid dim dim inv)
    (identity_blocks b r)
  have first := le_congr (Γ := Γ) (zero_add b).eqSymm (.eqRefl _) (le_add_right b r)
  have last := le_refl (Γ := Γ) (b+r)
  have full := Order.le_of_eq (Γ := Γ) (zero_add (b+r))
  have top := matEq_subMat_of_hcat (matEq_trans (matEq_subMat first full eq)
    (matEq_subMat_vcat_top (upper b r) (lower b r) b r (b+r)))
  have bot := matEq_subMat_of_hcat (matEq_trans (matEq_subMat last full eq)
    (matEq_subMat_vcat_bot (upper b r) (lower b r) b r (b+r)))
  exact ipra_and [
    matEq_trans (matEq_symm (subMat_matMul L V zero zero b b _ k _ first first)) top.andE₁,
    matEq_trans (matEq_symm (subMat_matMul L V b b r r _ k _ last last)) bot.andE₂,
    matEq_trans (matEq_symm (subMat_matMul L V zero b b r _ k _ first last)) top.andE₂,
    matEq_trans (matEq_symm (subMat_matMul L V b zero r b _ k _ last first)) bot.andE₁]

/-- The slices are integral and complementary even if one interval is empty. -/
theorem frame (inv : Γ ⊢[PRAAx] unimodular p L V m) (dim : Γ ⊢[PRAAx] m ≐ b+r) :
    Γ ⊢[PRAAx]
      integralRect p (subMat V zero zero m b) m b ⋏ integralRect p (subMat L zero zero b m) b m ⋏
      integralRect p (subMat V zero b m r) m r ⋏ integralRect p (subMat L b zero r m) r m ⋏
      matEq (matMul (subMat L zero zero b m) (subMat V zero zero m b) b m b) (identityMat b) b b ⋏
      matEq (matMul (subMat L b zero r m) (subMat V zero b m r) r m r) (identityMat r) r r ⋏
      matEq (matMul (subMat L zero zero b m) (subMat V zero b m r) b m r) (zeroMat b r) b r ⋏
      matEq (matMul (subMat L b zero r m) (subMat V zero zero m b) r m b) (zeroMat r b) r b ⋏
      matEq (matAdd (matMul (subMat V zero zero m b) (subMat L zero zero b m) m b m)
        (matMul (subMat V zero b m r) (subMat L b zero r m) m r m) m m) (identityMat m) m m := by
  unfold unimodular at inv
  ipra_rcases inv as ⟨il,iv,lv,vl⟩
  have cols := integralRect_splitCols (integralRect_congr (.eqRefl p) (.eqRefl V) (.eqRefl m) dim iv)
  have rows := integralRect_splitRows (integralRect_congr (.eqRefl p) (.eqRefl L) dim (.eqRefl m) il)
  ipra_rcases pairings lv dim as ⟨cb,ud,cd,ub⟩
  exact ipra_and [cols.andE₁,rows.andE₁,cols.andE₂,rows.andE₂,cb,ud,cd,ub,
    matEq_trans (matEq_symm (split_product V L m m dim)) vl]

#print axioms split_product
#print axioms pairings
#print axioms frame

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
