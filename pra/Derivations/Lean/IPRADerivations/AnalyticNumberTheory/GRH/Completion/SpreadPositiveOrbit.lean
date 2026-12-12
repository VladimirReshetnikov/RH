import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveInteger
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueDeterminant

/-! Supply the positive-type part of every residue orbit test
from the recorded Gaussian panel and its isometries. The remaining
orbit identities are entirely in the finite residue labels. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveOrbit

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadTranslatedUnitary (action recorded subst_action subst_recorded)
open SpreadPositiveWeight (coefficient)
open SpreadPositiveVector (columns payload subst_payload)
open SpreadResidueKernel (balance range wave)
open SpreadResidueOrbit (certified atRow stabilizes evaluate subst_atRow subst_relation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compatible (D X Y : PTm 2) (N q z g h s : PTm n) :=
  lt (inst2 X g z) N ⋏ range (wave D) N q (inst2 Y g z) ⋏
  balance D N q (inst2 Y g z) (inst2 Y h z) ⋏
  (stabilizes X s z ≐ eqb (inst2 X h z) (inst2 X g z)) ⋏
  (stabilizes Y s z ≐ eqb (inst2 Y h z) (inst2 Y g z)) ⋏
  (evaluate D X Y s z ≐ inst2 D (inst2 X g z) (inst2 Y h z))

def row (p D X Y : PTm 2) (G N q y z g : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    compatible D X Y (Syn.shift N) (Syn.shift q) (Syn.shift z) (Syn.shift g) (var 0)
      (inst2 p (var 0) (pairT (Syn.shift g) (Syn.shift y))))

def orbit (p D X Y : PTm 2) (G N q y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ row p D X Y
    (Syn.shift G) (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift z) (var 0))

ipra_subst compatible
ipra_subst row [Syn.subst_shift,Syn.shift_subst]
ipra_subst orbit [Syn.subst_shift,Syn.shift_subst]

def size (L : PTm n) := L*L+L*L

ipra_subst size

private theorem row_at (p D X Y : PTm 2) (G N q y z g h : PTm n)
    (b : Γ ⊢[PRAAx] row p D X Y G N q y z g)
    (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] compatible D X Y N q z g h (inst2 p h (pairT g y)) := by
  ipra_elim b at h with [hh] using [row,subst_compatible]

theorem certify (C : Coordinates) (T : PTm 3) (p inv U D X Y : PTm 2) (G L d y R N q z : PTm n)
    (r : Γ ⊢[PRAAx] recorded C T G L d y R)
    (a : Γ ⊢[PRAAx] action T p inv U G L d y)
    (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le one d)
    (o : Γ ⊢[PRAAx] orbit p D X Y G N q y z) :
    Γ ⊢[PRAAx] certified (columns C) p (coefficient C) D X Y G N q (size L)
      (payload L d (pairT zero y)) y z := by
  unfold certified
  ipra_enter [hg] with [r,a,hL,hd] using [subst_atRow,subst_payload,subst_size,subst_recorded,subst_action]
  have b := o.allOpen.wk.impE hg
  unfold atRow
  ipra_enter [hh] with [r,a,hL,hd,hg,b] using
    [subst_relation,subst_payload,subst_size,subst_recorded,subst_action,subst_row]
  refine .andI (SpreadPositiveInteger.gram C T p inv U _ _ _ _ _ _ _ r a hL hd hg hh) ?_
  exact row_at p D X Y _ _ _ _ _ _ _ b hh

#print axioms certify

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveOrbit
