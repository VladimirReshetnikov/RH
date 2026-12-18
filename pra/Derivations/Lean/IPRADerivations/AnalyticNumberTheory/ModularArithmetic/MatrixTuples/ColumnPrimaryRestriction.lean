import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSupportRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimarySeparation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryBlocks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryTransform

/-! # An invariant companion prefix determines the primary label

A nonempty sum of copies of a fixed companion in the leading block
excludes every other primary support, regardless of both remaining
blocks. The lower-right block need not have any prescribed type. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.Algebra.FiniteFields
  (companionMatrix primarySupport primarySupport_cases subst_primarySupport primary_overlap)
open PackedRectangle (copies_lt homSupport_submodule homSupport_copies)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d e H K b r g T X : PTm n}

theorem primary_prefix_label (h : Γ ⊢[PRAAx] valid p d H) (k : Γ ⊢[PRAAx] valid p e K)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] le b r)
    (a : Γ ⊢[PRAAx] packedWord p (d*r) g ≐ blockCode p (d*r) (d*b) (standard p d H r) T X)
    (u : Γ ⊢[PRAAx] primarySupport p (d*r) (d*r) e K (packedWord p (d*r) g) ≐ one) :
    Γ ⊢[PRAAx] e ≐ d ⋏ K ≐ H := by
  let C := companionMatrix p d H
  have hd := h.andE₂.andE₁
  have eq := a.eqTrans (blockCode_copies C T X (base h) hd hb)
  ipra_rw [eq] at u using [subst_primarySupport]
  have x := homSupport_submodule (base h) (eq_add_of_le (mul_le_mul_left d hb)) u
  have y := homSupport_copies (d*r) b C (base h) hd
  exact primary_overlap k h (Common.one_le_mul _ _ hd hl)
    (mul_le_mul_left d hb) (mul_le_mul_left d hb) (copies_lt _ _ _ (pos h)) x y

private theorem times_one (a : ZT n) : Γ ⊢[PRAAx] ZT.eq a (a * ZT.ofNat one) := by
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one,_root_.mul_one]

theorem primary_prefix_value (h : Γ ⊢[PRAAx] valid p d H) (k : Γ ⊢[PRAAx] valid p e K)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] le b r)
    (a : Γ ⊢[PRAAx] packedWord p (d*r) g ≐ blockCode p (d*r) (d*b) (standard p d H r) T X) :
    let v := fun i B => primary.val g (primaryData p (d*r) i B)
    Γ ⊢[PRAAx] ZT.eq (v e K) (v d H * ZT.ofNat (eqb (pairT e K) (pairT d H))) := by
  dsimp only
  ipra_cases (eq_or_ne (pairT e K) (pairT d H)) as [same,diff] with [h,k,hl,hb,a]
  · have ed := (fst_pair _ _).eqSymm.eqTrans ((congrFst same).eqTrans (fst_pair _ _))
    have ek := (snd_pair _ _).eqSymm.eqTrans ((congrSnd same).eqTrans (snd_pair _ _))
    have o := eqb_of_eq same
    ipra_rw [o,ed,ek] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val,subst_primaryData]
    exact times_one _
  ipra_cases (primarySupport_cases p (d*r) (d*r) e K (packedWord p (d*r) g)) as [off,on]
    with [h,k,hl,hb,a,diff]
  · apply ZT.derive
    unfold primaryData
    rw [ZT.toZ_eq (primary_absent zero off),ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (eqb_of_ne diff)]
    simp
  have b := primary_prefix_label h k hl hb a on
  exact .botE _ (diff.impE (congrPairT b.andE₁ b.andE₂))

#print axioms primary_prefix_label
#print axioms primary_prefix_value

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
