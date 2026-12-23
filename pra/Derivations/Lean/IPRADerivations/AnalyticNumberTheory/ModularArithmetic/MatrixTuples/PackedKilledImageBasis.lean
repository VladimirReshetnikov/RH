import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKilledImageCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange

/-! # Changing the ambient basis in a filtered list of images

A change of basis V from the S-action to the U-action transports
the test ZX = 0 to Y(VX) = 0. Representatives can change on each
pass, but applying the inverse recovers the original image index. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration (retractsVia rank_eq_via)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m l w d j U S B V J X Y Z : PTm n}

def killChange (p m l w Y Z V : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift l) (Syn.shift w)) ⟶ Fm.iff
    (mul (Syn.shift p) (Syn.shift m) (Syn.shift l) (Syn.shift w) (Syn.shift Y)
      (mul (Syn.shift p) (Syn.shift l) (Syn.shift l) (Syn.shift w) (Syn.shift V) (var 0)) ≐ zero)
    (mul (Syn.shift p) (Syn.shift m) (Syn.shift l) (Syn.shift w) (Syn.shift Z) (var 0) ≐ zero))

ipra_subst killChange [Syn.shift_subst,Syn.subst_shift,subst_size,subst_mul,Fm.iff]

theorem killChange_at (a : Γ ⊢[PRAAx] killChange p m l w Y Z V)
    (hx : Γ ⊢[PRAAx] lt X (size p l w)) :
    Γ ⊢[PRAAx] Fm.iff (mul p m l w Y (mul p l l w V X) ≐ zero) (mul p m l w Z X ≐ zero) := by
  unfold killChange at a
  ipra_elim a at X with [hx] using [subst_size,subst_mul,Fm.iff]

theorem killChange_reverse (hp : Γ ⊢[PRAAx] le two p)
    (r : Γ ⊢[PRAAx] mul p l l l V J ≐ unit p l)
    (a : Γ ⊢[PRAAx] killChange p m l w Y Z V) :
    Γ ⊢[PRAAx] killChange p m l w Z Y J := by
  unfold killChange
  ipra_enter [hx] with [hp,r,a] using [subst_size,subst_mul,subst_unit,subst_killChange,Fm.iff]
  ipra_scope X sh Δ shifting [l,w,J]
  have e := killChange_at a (mul_lt l' l' w' J' X (le_trans Common.one_le_two hp))
  ipra_rw [frame_recovers hp r hx] at e using [subst_mul,Fm.iff]
  exact .andI e.andE₂ e.andE₁

theorem map_killed (B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p l V J)
    (e : Γ ⊢[PRAAx] mul p l l l U V ≐ mul p l l l V S)
    (g : Γ ⊢[PRAAx] mul p l l l S J ≐ mul p l l l J U)
    (a : Γ ⊢[PRAAx] killChange p m l (d*j) Y Z V) :
    Γ ⊢[PRAAx] retractsVia killTest killTest mapCode mapCode (count p l d j S B) (count p l d j U B)
      (killData p m l d j Z S B) (killData p m l d j Y U B)
      (mapData p l l d j U S B V) (mapData p l l d j S U B J) := by
  unfold retractsVia
  ipra_enter [hi,ok] with [hp,b,e,g,a] using
    [subst_count,subst_mapData,subst_killData,subst_basisChange,subst_mul,subst_killChange]
  have x := representative_spec hi
  have y := member_mul hp (frameTest_of b.andE₂.andE₁ b.andE₂.andE₂) e x.andE₁
  have hy := (index_spec hp y).andE₁
  have z := representative_spec hy
  have keep := (killChange_at a x.andE₁.andE₁).andE₂.impE (killed_of_test ok)
  have kill := kill_of_index hp y z.andE₁ z.andE₂.eqSymm keep
  have back := mapIndex_of_member hp (frameTest_of b.andE₁ (basisChange_reverse hp b)) g y
  ipra_rw [frame_recovers hp b.andE₂.andE₂ x.andE₁.andE₁] at back using [subst_index]
  ipra_rw [mapCode_at] using [subst_inst2]
  exact .andI hy (.andI (test_of_killed kill)
    ((mapCode_at _ _ _ _ _ _ _ _ _ _).eqTrans (back.eqTrans x.andE₂)))

theorem killedCount_basis (B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt U (size p l l)) (b : Γ ⊢[PRAAx] basisChange p l V J)
    (e : Γ ⊢[PRAAx] mul p l l l U V ≐ mul p l l l V S)
    (a : Γ ⊢[PRAAx] killChange p m l (d*j) Y Z V) :
    Γ ⊢[PRAAx] killedCount p m l d j Z S B ≐ killedCount p m l d j Y U B := by
  have r := basisChange_reverse hp b
  have c : Γ ⊢[PRAAx] basisChange p l J V := .andI b.andE₂.andE₁ (.andI b.andE₁ r)
  have g := factor_intertwines hp b.andE₂.andE₂ e ((mul_unit hp hu).eqTrans (unit_mul hp hu).eqSymm) r
  exact rank_eq_via (map_killed B hp b e g a) (map_killed B hp c g e (killChange_reverse hp r a))

#print axioms killChange_at
#print axioms killChange_reverse
#print axioms map_killed
#print axioms killedCount_basis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages
