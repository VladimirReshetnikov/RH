import IPRADerivations.Combinatorics.SignedBoxShell
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Core.IntegerEquality

/-! # Packing a vector of signed coefficients into a word

At a common bound r, store x as x+r. The digit is computed on any
difference of naturals representing x. The inverse law concerns
signed values, so it does not require normalizing the input. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Combinatorics.SignedBoxShell

open_ipra


open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt ev_curry_of_lt)
open LeanProofs.IPRA.Foundations.NaturalDistance (le_absd_l le_absd_r)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digit (f : ZB) : PTm 2 :=
  let z := f.val (var 0) (sndT (var 1))
  monus (z.pos + fstT (var 1)) z.neg

def pack (f : ZB) (H r x : PTm n) :=
  code (digit f) (two*H) (radix r) (pairT r x)

ipra_subst pack [Foundations.FiniteSetExponential.code,subst_ap2,two,subst_radix]

theorem digit_at (f : ZB) (i r x : PTm n) :
    Γ ⊢[PRAAx] inst2 (digit f) i (pairT r x) ≐
      monus ((f.val i x).pos + r) (f.val i x).neg := by
  dsimp [digit,ZB.val]
  ipra_eval! [subst_inst2]

theorem digit_spec (f : ZB) (i r x : PTm n) (h : Γ ⊢[PRAAx] le (zabs (f.val i x)) r) :
    Γ ⊢[PRAAx] lt (inst2 (digit f) i (pairT r x)) (radix r) ⋏
      ZT.eq ⟨inst2 (digit f) i (pairT r x),r⟩ (f.val i x) := by
  let z := f.val i x
  have upper : Γ ⊢[PRAAx] le z.pos (z.neg + r) :=
    le_trans (le_absd_l _ _) (add_le_add_left _ h)
  have lower : Γ ⊢[PRAAx] le z.neg (z.pos + r) :=
    le_trans (le_absd_r _ _) (add_le_add_left _ h)
  have e : Γ ⊢[PRAAx] inst2 (digit f) i (pairT r x) + z.neg ≐ z.pos + r :=
    (congrAdd (digit_at f i r x) (.eqRefl _)).eqTrans
      ((add_comm _ _).eqTrans (eq_add_of_le lower).eqSymm)
  refine .andI (Common.lt_succ_of_le (le_of_add_le_add_right (c := z.neg) ?_)) e
  exact le_congr e.eqSymm (by ipra_ring) (add_le_add_right r upper)

theorem pack_lt (f : ZB) (H r x : PTm n) :
    Γ ⊢[PRAAx] lt (pack f H r x) (capacity H r) :=
  code_lt (digit f) (Common.succ_pos (two*r)) _ _

theorem pack_at (f : ZB) (H r x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (two*H))
    (h : Γ ⊢[PRAAx] le (zabs (f.val i x)) r) :
    Γ ⊢[PRAAx] ZT.eq ⟨first r (pack f H r x) i,r⟩ (f.val i x) := by
  have d := digit_spec f i r x h
  have e := ev_curry_of_lt (digit f) (Common.succ_pos (two*r)) hi d.andE₁
  exact (congrAdd e (.eqRefl _)).eqTrans d.andE₂

theorem pack_extreme (f : ZB) (H r x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (two*H))
    (h : Γ ⊢[PRAAx] zabs (f.val i x) ≐ r) :
    Γ ⊢[PRAAx] Common.ad (first r (pack f H r x) i) r ≐ r :=
  (zabs_congr (ZT.toZ_eq (pack_at f H r x i hi (le_congr h.eqSymm (.eqRefl _) (le_refl r))))).eqTrans h

#print axioms digit_at
#print axioms digit_spec
#print axioms pack_lt
#print axioms pack_at
#print axioms pack_extreme

end LeanProofs.IPRA.Combinatorics.SignedBoxShell
