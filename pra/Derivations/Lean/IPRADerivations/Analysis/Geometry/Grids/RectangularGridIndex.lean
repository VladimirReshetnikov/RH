import IPRADerivations.Core.Division
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.BooleanBits

/-! Row-major enumeration of the inclusive integer rectangle
[0,W] by [0,H], with a Boolean boundary test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RectangularGridIndex

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (bor bor_left bor_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def last (W H : PTm n) : PTm n := pred (succ W*succ H)
def index (W x y : PTm n) : PTm n := succ W*y+x
def column (W i : PTm n) : PTm n := rem i (succ W)
def row (W i : PTm n) : PTm n := quo i (succ W)

def leftIndex (W i : PTm n) : PTm n := index W (pred (column W i)) (row W i)
def rightIndex (W i : PTm n) : PTm n := index W (succ (column W i)) (row W i)
def downIndex (W i : PTm n) : PTm n := index W (column W i) (pred (row W i))
def upIndex (W i : PTm n) : PTm n := index W (column W i) (succ (row W i))

private def face (m x : PTm n) : PTm n := bor (eqb x zero) (eqb x m)
def edge (W H i : PTm n) : PTm n := bor (face W (column W i)) (face H (row W i))

ipra_subst last
ipra_subst index
ipra_subst column [rem]
ipra_subst row [quo]
ipra_subst leftIndex
ipra_subst rightIndex
ipra_subst downIndex
ipra_subst upIndex
ipra_subst face [bor, PTm.subst_monus]
ipra_subst edge [bor, PTm.subst_monus]

private theorem last_succ (W H : PTm n) : Γ ⊢[PRAAx] succ (last W H) ≐ succ W*succ H :=
  (Common.pos_of_one_le (Common.one_le_mul _ _ (Common.one_le_succ W) (Common.one_le_succ H))).eqSymm

/-- Every encoded rectangle index has the stated coordinate bounds. -/
theorem coordinate_bounds (W H i : PTm n) (hi : Γ ⊢[PRAAx] le i (last W H)) :
    Γ ⊢[PRAAx] le (column W i) W ⋏ le (row W i) H := by
  have upper := lt_congr (.eqRefl i) (last_succ W H) (Order.lt_succ_of_le hi)
  exact .andI (Order.le_of_lt_succ (div_mod_at (x := i) (.eqRefl (succ W))).andE₂)
    (Order.le_of_lt_succ (Division.quo_lt_of_lt_mul (.eqRefl (succ W)) upper))

/-- Encoding a rectangular coordinate gives an in-range index, and
decoding that exact index recovers both given coordinates. -/
theorem at_index (W H x y : PTm n)
    (hx : Γ ⊢[PRAAx] le x W) (hy : Γ ⊢[PRAAx] le y H) :
    Γ ⊢[PRAAx] le (index W x y) (last W H) ⋏
      ((column W (index W x y) ≐ x) ⋏ (row W (index W x y) ≐ y)) := by
  have read := div_mod_unique (.eqRefl (index W x y)) (Order.lt_succ_of_le hx)
  have hi := Order.mul_add_lt_mul (Order.lt_succ_of_le hy) (Order.lt_succ_of_le hx)
  have placed : Γ ⊢[PRAAx] lt (index W x y) (succ (last W H)) :=
    lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) ((mul_comm _ _).eqTrans (last_succ W H).eqSymm) hi
  exact .andI (Order.le_of_lt_succ placed) (.andI read.andE₂ read.andE₁)

private theorem face_off (m x : PTm n) (hx : Γ ⊢[PRAAx] le x m)
    (off : Γ ⊢[PRAAx] neg (face m x ≐ one)) :
    Γ ⊢[PRAAx] lt zero x ⋏ lt x m := by
  have low : Γ ⊢[PRAAx] neg (zero ≐ x) := by
    ipra_enter [equal] with [off]
    exact off.impE (bor_left (eqb_of_eq equal.eqSymm))
  have top : Γ ⊢[PRAAx] neg (x ≐ m) := by
    ipra_enter [equal] with [off]
    exact off.impE (bor_right (eqb_of_eq equal))
  exact .andI (Order.lt_of_le_of_ne (zero_le x) low) (Order.lt_of_le_of_ne hx top)

/-- An unmarked boundary test exposes exactly the strict coordinate
inequalities used to place all four neighbors. -/
theorem interior (W H i : PTm n) (hi : Γ ⊢[PRAAx] le i (last W H))
    (off : Γ ⊢[PRAAx] neg (edge W H i ≐ one)) :
    Γ ⊢[PRAAx] lt zero (column W i) ⋏ (lt (column W i) W ⋏
      (lt zero (row W i) ⋏ lt (row W i) H)) := by
  have xOff : Γ ⊢[PRAAx] neg (face W (column W i) ≐ one) := by
    ipra_enter [hit] with [off]
    exact off.impE (bor_left hit)
  have yOff : Γ ⊢[PRAAx] neg (face H (row W i) ≐ one) := by
    ipra_enter [hit] with [off]
    exact off.impE (bor_right hit)
  have bounds := coordinate_bounds W H i hi
  have x := face_off W (column W i) bounds.andE₁ xOff
  exact .andI x.andE₁ (.andI x.andE₂ (face_off H (row W i) bounds.andE₂ yOff))

private theorem face_cases (m x : PTm n) (hit : Γ ⊢[PRAAx] face m x ≐ one) :
    Γ ⊢[PRAAx] (x ≐ zero) ⋎ (x ≐ m) := by
  have bit := LeanProofs.IPRA.Foundations.BooleanBits.cases_of_bor
    (Common.eqb_zero_or_one x zero) (Common.eqb_zero_or_one x m) hit
  exact .orE bit (.orI₁ (Common.eq_of_eqb Prf.hyp0)) (.orI₂ (Common.eq_of_eqb Prf.hyp0))

/-- A marked boundary index lies on one of the four explicitly named faces. -/
theorem edge_cases (W H i : PTm n) (hit : Γ ⊢[PRAAx] edge W H i ≐ one) :
    Γ ⊢[PRAAx] ((column W i ≐ zero) ⋎ (column W i ≐ W)) ⋎
      ((row W i ≐ zero) ⋎ (row W i ≐ H)) := by
  let x := column W i
  let y := row W i
  have b (m z : PTm n) : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.BooleanBits.Bit (face m z) :=
    LeanProofs.IPRA.Foundations.BooleanBits.bor_bit
      (Common.eqb_zero_or_one z zero) (Common.eqb_zero_or_one z m)
  have hits := LeanProofs.IPRA.Foundations.BooleanBits.cases_of_bor (b W x) (b H y) hit
  exact .orE hits (.orI₁ (face_cases W x Prf.hyp0)) (.orI₂ (face_cases H y Prf.hyp0))

#print axioms at_index
#print axioms interior
#print axioms edge_cases

end LeanProofs.IPRA.Analysis.RectangularGridIndex
