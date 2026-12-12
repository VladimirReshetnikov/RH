import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedEnergy

/-! The z free coefficients of a length z+1 fibre. Store them at
positions 1 through z, including zero padding in the actual term.
Taking differences now needs no side conditions on the input. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedDifference

open_ipra
open LeanProofs.IPRA.Signum (sg sg_succ sg_zero)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def padTerm (f : PTm 2) (i y : PTm n) :=
  sg i * sg (monus (fstT y) (pred i)) * inst2 f (pred i) (sndT y)

def padBody (f : PTm 2) := padTerm f (var 0 : PTm 2) (var 1)
def pad (a : ZB) : ZB := ⟨padBody a.pos,padBody a.neg⟩
def column (a : ZB) := diff (pad a)

ipra_subst padTerm [sg]

theorem pad_at (f : PTm 2) (i y : PTm n) :
    inst2 (padBody f) i y = padTerm f i y := by
  simp only [padBody,inst2,subst_padTerm]
  rfl

private theorem first (f : PTm 2) (y : PTm n) :
    Γ ⊢[PRAAx] inst2 (padBody f) zero y ≐ zero := by
  rw [pad_at]
  unfold padTerm
  ipra_rw [sg_zero]
  ipra_ring

private theorem last (f : PTm 2) (z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (padBody f) (succ z) (pairT z x) ≐ zero := by
  rw [pad_at]
  unfold padTerm
  ipra_rw [fst_pair,pred_succ,monus_self,sg_zero]
  ipra_ring

theorem interior (f : PTm 2) (i z x : PTm n) (hi : Γ ⊢[PRAAx] lt i z) :
    Γ ⊢[PRAAx] inst2 (padBody f) (succ i) (pairT z x) ≐ inst2 f i x := by
  rw [pad_at]
  unfold padTerm
  have h := Common.sg_of_one_le (Common.one_le_monus_of_lt i z hi)
  ipra_rw [sg_succ,fst_pair,pred_succ,snd_pair,h]
  ipra_ring

theorem padded (a : ZB) (z x : PTm n) :
    Γ ⊢[PRAAx] endpoints (pad a) (succ z) (pairT z x) := by
  unfold endpoints ZT.eq ZB.val pad
  ipra_split!
  · ipra_rw* [first]
  · ipra_rw* [last]

theorem interior_value (a : ZB) (i z x : PTm n) (hi : Γ ⊢[PRAAx] lt i z) :
    ZT.toZ Γ ((pad a).val (succ i) (pairT z x)) = ZT.toZ Γ (a.val i x) := by
  rw [ZB.toZ_val,ZB.toZ_val]
  unfold pad
  simp only [natEq (interior a.pos i z x hi),natEq (interior a.neg i z x hi)]

theorem column_zero (a : ZB) (z x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((column a).sum (succ z) (pairT z x)) (ZT.natLit 0) :=
  sum_zero _ _ _ (padded a z x)

theorem inverse (a : ZB) (i z x : PTm n) (hi : Γ ⊢[PRAAx] lt i z) :
    Γ ⊢[PRAAx] ZT.eq ((column a).sum (succ i) (pairT z x)) (a.val i x) := by
  have h := ZT.toZ_eq (recover _ _ (succ i) _ (padded (Γ := Γ) a z x))
  rw [primitive_at] at h
  exact ZT.derive (h.trans (interior_value a i z x hi))

theorem lower (a : ZB) (z x : PTm n) :
    Γ ⊢[PRAAx] le (energy a z x)
      (succ z * (succ z * energy (column a) (succ z) (pairT z x))) := by
  refine le_trans ?_ (frame _ _ _ (padded a z x))
  unfold energy
  ipra_rw [sum_shift]
  refine le_congr ?_ (.eqRefl _) (le_add_left _ _)
  apply sum_congr_bounded
  ipra_enter [hi]
  rw [inst2_shiftBody,square_at,square_at]
  have h := zabs_congr (interior_value a _ _ (Syn.shift x) hi)
  exact congrMul h h

#print axioms column_zero
#print axioms inverse
#print axioms lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedDifference
