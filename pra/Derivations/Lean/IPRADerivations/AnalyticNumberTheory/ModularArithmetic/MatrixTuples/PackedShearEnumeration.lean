import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomZero
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearDegree
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearIndex
import IPRADerivations.Core.BlockSum
import IPRADerivations.Foundations.DivisionBounds

/-! # Enumerating shear moves by a single bounded index

Each label occupies a consecutive block of length homCount. The
remainder selects a solution in that block. The inverse uses the
rank of the actual solution word for its label. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q P m t W T h R Z S X a j : PTm n}

def shearReadLabel (P m t W T a : PTm n) := quo a (homCount P m t W T)

def shearReadWord (q P m t W T h a : PTm n) :=
  shearSelect q P m t W T h (shearReadLabel P m t W T a) (rem a (homCount P m t W T))

def shearEncode (q P m t W T h R Z : PTm n) :=
  R*homCount P m t W T + shearIndex q P m t W T h R Z

ipra_subst shearReadLabel [quo,subst_ap2,subst_homCount]
ipra_subst shearReadWord [subst_shearSelect,subst_shearReadLabel,rem,subst_ap2,subst_homCount]
ipra_subst shearEncode [subst_homCount,subst_shearIndex]

theorem shearDegree_positive (m t W T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (shearDegree q P m t W T) :=
  Common.one_le_mul _ _ (zero_lt m t hq) (homCount_positive m t W T hp)

theorem shearRead_spec (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (ha : Γ ⊢[PRAAx] lt a (shearDegree q P m t W T)) :
    let R := shearReadLabel P m t W T a
    let Z := shearReadWord q P m t W T h a
    Γ ⊢[PRAAx] shearMove q P m t W T h R Z ⋏ shearEncode q P m t W T h R Z ≐ a := by
  have b := rectangle_bounds (size q m t) (homCount P m t W T) a ha
  have s := shearSelect_spec hc b.andE₁ b.andE₂
  exact .andI s.andE₁ ((congrAdd (IPRA.mul_comm _ _) s.andE₂).eqTrans (div_mod_eq a _).eqSymm)

theorem shearRead_block (q h R : PTm n) (hj : Γ ⊢[PRAAx] lt j (homCount P m t W T)) :
    let a := R*homCount P m t W T + j
    Γ ⊢[PRAAx] shearReadLabel P m t W T a ≐ R ⋏
      shearReadWord q P m t W T h a ≐ shearSelect q P m t W T h R j := by
  have pos := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hj)
  have qr := BlockSum.qr_block (i := R) pos hj
  refine .andI qr.andE₁ ?_
  dsimp only [shearReadWord,shearReadLabel]
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_shearSelect]

theorem shearEncode_spec (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (move : Γ ⊢[PRAAx] shearMove q P m t W T h R Z) :
    let a := shearEncode q P m t W T h R Z
    Γ ⊢[PRAAx] lt a (shearDegree q P m t W T) ⋏ shearReadLabel P m t W T a ≐ R ⋏
      shearReadWord q P m t W T h a ≐ Z := by
  have idx := shearIndex_spec hc move
  have b := shearRead_block q h R idx.andE₁
  exact ipra_and [Order.mul_add_lt_mul move.andE₁ idx.andE₁,b.andE₁,b.andE₂.eqTrans idx.andE₂]

theorem shearEncode_eq (q P m t W T h : PTm n)
    (r : Γ ⊢[PRAAx] R ≐ S) (z : Γ ⊢[PRAAx] Z ≐ X) :
    Γ ⊢[PRAAx] shearEncode q P m t W T h R Z ≐ shearEncode q P m t W T h S X :=
  congrAdd (congrMul r (.eqRefl _)) (shearIndex_eq q P m t W T h r z)

#print axioms shearDegree_positive
#print axioms shearRead_spec
#print axioms shearRead_block
#print axioms shearEncode_spec
#print axioms shearEncode_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
