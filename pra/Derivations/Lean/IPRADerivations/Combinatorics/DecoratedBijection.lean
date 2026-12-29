import IPRADerivations.Combinatorics.FiniteBijection
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.Conjunction
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.DivisionBounds

/-! # Bijections of decorated moves

Move a with decoration k has index a·B + k. Reversal can be checked
directly on these two coordinates. The packed maps then give a bijection
of the accepted indices even when the two rectangles have different
shapes or one of the widths is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Combinatorics.DecoratedBijection

open_ipra
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.BlockSum (qr_block)
open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds)
open FiniteBijection (mapsAll retAll' finite_bijection)

/-- On each side, keep tests a flat index and width reads the number
of decorations at argument zero. The other two readers give the move
and decoration on the opposite side as functions of a, k and z. -/
structure Side where
  keep : PTm 2
  width : PTm 2
  move : PTm 3
  decoration : PTm 3

variable {n : ℕ} {Γ : List (Fm PTm n)} {s t : Side} {H B J D a k i z : PTm n}

def encode (s : Side) (D a k z : PTm n) :=
  inst3 s.move a k z * D + inst3 s.decoration a k z

def packed (s t : Side) : PTm 2 :=
  let B := inst2 s.width zero (var 1)
  let D := inst2 t.width zero (var 1)
  encode s D (quo (var 0) B) (rem (var 0) B) (var 1)

ipra_subst encode [subst_inst3]

theorem packed_at (s t : Side) (i z : PTm n) :
    let B := inst2 s.width zero z
    Γ ⊢[PRAAx] inst2 (packed s t) i z ≐ encode s (inst2 t.width zero z) (quo i B) (rem i B) z := by
  dsimp only
  ipra_eval! [packed,subst_encode,subst_inst2,quo,rem]

theorem packed_pair (wb : Γ ⊢[PRAAx] inst2 s.width zero z ≐ B)
    (wd : Γ ⊢[PRAAx] inst2 t.width zero z ≐ D) (hk : Γ ⊢[PRAAx] lt k B) :
    Γ ⊢[PRAAx] inst2 (packed s t) (a*B+k) z ≐ encode s D a k z := by
  have qr := qr_block (i := a) (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hk)) hk
  refine (packed_at s t _ _).eqTrans ?_
  ipra_rw [wb,wd,qr.andE₁,qr.andE₂] using [subst_encode,quo,rem,subst_inst2]

/-- Both output coordinates fit, the image is accepted, and the
opposite readers recover the original code. -/
def image (s t : Side) (B J D a k z : PTm n) :=
  let b := inst3 s.move a k z
  let l := inst3 s.decoration a k z
  lt b J ⋏ lt l D ⋏ (sg (inst2 t.keep (b*D+l) z) ≐ one) ⋏
    (encode t B b l z ≐ a*B+k)

def reverseMove (s t : Side) (B J D a z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    (sg (inst2 s.keep (Syn.shift a * Syn.shift B + var 0) (Syn.shift z)) ≐ one) ⟶
    image s t (Syn.shift B) (Syn.shift J) (Syn.shift D) (Syn.shift a) (var 0) (Syn.shift z))

def reversal (s t : Side) (H B J D z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    reverseMove s t (Syn.shift B) (Syn.shift J) (Syn.shift D) (var 0) (Syn.shift z))

ipra_subst image [subst_inst3,subst_inst2,subst_encode,sg,Signum.sg]
ipra_subst reverseMove [Syn.shift_subst,Syn.subst_shift,subst_image,subst_inst2,sg,Signum.sg]
ipra_subst reversal [Syn.shift_subst,Syn.subst_shift,subst_reverseMove]

theorem reversal.pair (h : Γ ⊢[PRAAx] reversal s t H B J D z)
    (ha : Γ ⊢[PRAAx] lt a H) (hk : Γ ⊢[PRAAx] lt k B)
    (on : Γ ⊢[PRAAx] sg (inst2 s.keep (a*B+k) z) ≐ one) :
    Γ ⊢[PRAAx] image s t B J D a k z := by
  ipra_elim h at a with [ha] using [reversal,subst_reverseMove]
    at k with [hk,on] using [reverseMove,subst_image,subst_inst2,sg,Signum.sg]

theorem reversal.index (wb : Γ ⊢[PRAAx] inst2 s.width zero z ≐ B)
    (wd : Γ ⊢[PRAAx] inst2 t.width zero z ≐ D)
    (h : Γ ⊢[PRAAx] reversal s t H B J D z)
    (hi : Γ ⊢[PRAAx] lt i (H*B)) (on : Γ ⊢[PRAAx] sg (inst2 s.keep i z) ≐ one) :
    let j := inst2 (packed s t) i z
    Γ ⊢[PRAAx] ((sg (inst2 t.keep j z) ≐ one) ⋏ lt j (J*D)) ⋏
      (inst2 (packed t s) j z ≐ i) := by
  have qr := rectangle_bounds H B i hi
  have e := (div_mod_eq (Γ := Γ) i B).eqTrans (congrAdd (mul_comm B _) (.eqRefl _))
  have p := reversal.pair h qr.andE₁ qr.andE₂
    ((Common.congrSg (congrInst2 s.keep e.eqSymm (.eqRefl z))).eqTrans on)
  ipra_obtain ⟨hb,hl,keep,back⟩ := p
  have out := (congrInst2 (packed s t) e (.eqRefl z)).eqTrans (packed_pair wb wd qr.andE₂)
  refine .andI (.andI ?_ ?_) ?_
  · exact (Common.congrSg (congrInst2 t.keep out (.eqRefl z))).eqTrans keep
  · exact lt_congr out.eqSymm (.eqRefl _) (Order.mul_add_lt_mul hb hl)
  exact (congrInst2 (packed t s) out (.eqRefl z)).eqTrans
    ((packed_pair wd wb hl).eqTrans (back.eqTrans e.eqSymm))

theorem reversal.maps (wb : Γ ⊢[PRAAx] inst2 s.width zero z ≐ B)
    (wd : Γ ⊢[PRAAx] inst2 t.width zero z ≐ D)
    (h : Γ ⊢[PRAAx] reversal s t H B J D z) :
    Γ ⊢[PRAAx] mapsAll (packed s t) s.keep t.keep (H*B) (J*D) z := by
  unfold mapsAll
  ipra_enter [hi,on] with [wb,wd,h] using [subst_inst2,subst_reversal]
  exact (reversal.index wb wd h hi on).andE₁

theorem reversal.returns (wb : Γ ⊢[PRAAx] inst2 s.width zero z ≐ B)
    (wd : Γ ⊢[PRAAx] inst2 t.width zero z ≐ D)
    (h : Γ ⊢[PRAAx] reversal s t H B J D z) :
    Γ ⊢[PRAAx] retAll' (packed s t) (packed t s) s.keep (H*B) z := by
  unfold retAll'
  ipra_enter [hi,on] with [wb,wd,h] using [subst_inst2,subst_reversal]
  exact (reversal.index wb wd h hi on).andE₂

theorem bijection (wb : Γ ⊢[PRAAx] inst2 s.width zero z ≐ B)
    (wd : Γ ⊢[PRAAx] inst2 t.width zero z ≐ D)
    (forward : Γ ⊢[PRAAx] reversal s t H B J D z)
    (backward : Γ ⊢[PRAAx] reversal t s J D H B z) :
    Γ ⊢[PRAAx] mapsAll (packed s t) s.keep t.keep (H*B) (J*D) z ⋏
      mapsAll (packed t s) t.keep s.keep (J*D) (H*B) z ⋏
      retAll' (packed s t) (packed t s) s.keep (H*B) z ⋏
      retAll' (packed t s) (packed s t) t.keep (J*D) z :=
  ipra_and [reversal.maps wb wd forward, reversal.maps wd wb backward,
    reversal.returns wb wd forward, reversal.returns wd wb backward]

theorem count (wb : Γ ⊢[PRAAx] inst2 s.width zero z ≐ B)
    (wd : Γ ⊢[PRAAx] inst2 t.width zero z ≐ D)
    (forward : Γ ⊢[PRAAx] reversal s t H B J D z)
    (backward : Γ ⊢[PRAAx] reversal t s J D H B z) :
    Γ ⊢[PRAAx] ap2 (sumF (sg s.keep)) (H*B) z ≐ ap2 (sumF (sg t.keep)) (J*D) z := by
  ipra_obtain ⟨f,g,fg,gf⟩ := bijection wb wd forward backward
  exact finite_bijection _ _ _ _ f g fg gf

#print axioms packed_at
#print axioms packed_pair
#print axioms reversal.pair
#print axioms reversal.index
#print axioms reversal.maps
#print axioms reversal.returns
#print axioms bijection
#print axioms count

end LeanProofs.IPRA.Combinatorics.DecoratedBijection
