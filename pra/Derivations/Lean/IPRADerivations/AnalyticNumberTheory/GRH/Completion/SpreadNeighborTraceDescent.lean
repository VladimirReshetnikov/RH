import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLiftMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLineDescent

/-! Install both auxiliary matrices on each descending chart.
The inverse table G depends on the orientation. In contrast V is
indexed by the complement and the stage alone. The programs read
p from the preceding rank and use the current rank's dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 95000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborPartMatrix (parts subst_parts signed_rows)
open SpreadNeighborLiftMatrix (lift subst_lift subst_cleared integral_lift reads)
open SpreadNeighborIntegralBasis (coordinate shape)
open SpreadNeighborIntegral (integral column)
open SpreadNeighborLineMembership (places)
open SpreadNeighborNormalize (two_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftProgram (M split : PTm 1) (C Y V : PTm 2) : PTm 2 :=
  let p := inst1 split (inst1 previous (var 1))
  let N := inst1 M (var 1)
  let u := pairT (inst2 C (var 0) (var 1)) (var 1)
  lift V N (p*p) u (SpreadNeighborLiftMatrix.cleared (inst2 Y (var 0) (var 1)) N (p*p))

def partProgram (M split : PTm 1) (Y : PTm 2) : PTm 2 :=
  let p := inst1 split (inst1 previous (var 1))
  parts (inst2 Y (var 0) (var 1)) (inst1 M (var 1)) (p*p)

def withDual (A : Program) (seed split places : PTm 1) (G V : PTm 2) :=
  let J := ((A.withReaders split).chartsFor split).labeled seed split places
  let C := (J.descend seed).install.finalTables.complement
  let Y := (J.sized seed).inverseProgram G
  {A with base := {A.base with
    parts := partProgram A.base.size split Y
    lifts := liftProgram A.base.size split C Y V}}

def dualProgram (A : Program) (seed split places : PTm 1) (G V : PTm 2) :=
  let Z := A.withDual seed split places G V
  ((Z.withReaders split).chartsFor split).labeled seed split places

theorem lift_read (M split : PTm 1) (C Y V : PTm 2) (i x d : PTm n) :
    let y := pairT (succ i) x
    let p := inst1 split (pairT i x)
    let N := inst1 M y
    Γ ⊢[PRAAx] inst2 (liftProgram M split C Y V) d y ≐
      lift V N (p*p) (pairT (inst2 C d y) y) (SpreadNeighborLiftMatrix.cleared (inst2 Y d y) N (p*p)) := by
  intro y p N
  change Γ ⊢[PRAAx] Syn.subst ![d,y] (liftProgram M split C Y V) ≐ _
  simp only [liftProgram,y,p,N,subst_lift,subst_cleared,subst_pairT,subst_inst1,subst_inst2,
    PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [previous_at] using [subst_lift,subst_cleared,subst_inst1]

theorem part_read (M split : PTm 1) (Y : PTm 2) (i x d : PTm n) :
    let y := pairT (succ i) x
    let p := inst1 split (pairT i x)
    Γ ⊢[PRAAx] inst2 (partProgram M split Y) d y ≐ parts (inst2 Y d y) (inst1 M y) (p*p) := by
  intro y p
  change Γ ⊢[PRAAx] Syn.subst ![d,y] (partProgram M split Y) ≐ _
  simp only [partProgram,y,p,subst_parts,subst_inst1,subst_inst2,PTm.subst_mul,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [previous_at] using [subst_parts,subst_inst1]

def liftColumns (T : Tables) (p i f N d y R : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    places T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift (pairT d y))
      (column (Syn.shift R) (Syn.shift u) (var 0)))

def dualTests (T : Tables) (W : Matrices) (V : PTm 2) (p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let X := SpreadNeighborLiftMatrix.cleared (inst2 W.inverse d y) N (p*p)
  lineMatrix T p i f N d y (inst2 W.map d y) ⋏
    SpreadNeighborDualBasis.inverse T.basis V i f N (p*p) u ⋏
    integral X N ⋏ liftColumns T p i f N d y (lift V N (p*p) u X)

ipra_subst lineMatrix [SpreadNeighborLineMembership.subst_matrix]

theorem lines_of_dual (T : Tables) (W : Matrices) (V : PTm 2) (p i f N d y : PTm n) :
    let u := pairT (inst2 T.complement d y) y
    let X := SpreadNeighborLiftMatrix.cleared (inst2 W.inverse d y) N (p*p)
    (Γ ⊢[PRAAx] Primes.prime p) →
    (Γ ⊢[PRAAx] shape T.basis N (p*p) u) →
    (Γ ⊢[PRAAx] inst2 T.lifts d y ≐ lift V N (p*p) u X) →
    (Γ ⊢[PRAAx] inst2 T.parts d y ≐ parts (inst2 W.inverse d y) N (p*p)) →
    (Γ ⊢[PRAAx] dualTests T W V p i f N d y) →
    (Γ ⊢[PRAAx] lineTests T W p i f N d y) := by
  intro u X hp hb hl hr h
  ipra_obtain ⟨forward,dual,g,columns⟩ := h
  refine .andI forward ?_
  ipra_rw* [hl,hr] using [subst_lineMatrix,SpreadNeighborFiniteChart.subst_rows]
  have positive := le_trans Common.one_le_two (two_square hp.andE₁)
  exact .andI (.andI (integral_lift V N (p*p) u X) columns)
    (signed_rows positive (reads positive hb dual g))

theorem same_complement (A : Program) (seed split places : PTm 1) (G V : PTm 2) :
    let J := ((A.withReaders split).chartsFor split).labeled seed split places
    let P := A.dualProgram seed split places G V
    (J.descend seed).install.finalTables.complement = (P.descend seed).install.finalTables.complement := by
  intros
  rfl

theorem same_inverse (A : Program) (seed split places : PTm 1) (G V : PTm 2) :
    let J := ((A.withReaders split).chartsFor split).labeled seed split places
    let P := A.dualProgram seed split places G V
    (J.sized seed).inverseProgram G = (P.sized seed).inverseProgram G := by
  intros
  rfl

theorem dual_chart (A : Program) (seed split places : PTm 1) (F G V : PTm 2) (E : PTm 1)
    (i x d f : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let J := A.dualProgram seed split places G V
    let T := (J.descend seed).install.finalTables
    let W := (J.sized seed).chosenMaps F G E
    let p := inst1 split (pairT i x)
    let y := pairT (succ i) x
    let N := inst1 J.base.size y
    (Γ ⊢[PRAAx] dualTests T W V p i f N d y) →
    (Γ ⊢[PRAAx] lineTests T W p i f N d y) := by
  intro J T W p y N h
  let U := ((A.withReaders split).chartsFor split).labeled seed split places
  let C := (U.descend seed).install.finalTables.complement
  let Y := (U.sized seed).inverseProgram G
  have c : C = T.complement := same_complement A seed split places G V
  have e : Y = W.inverse := same_inverse A seed split places G V
  have l : T.lifts = liftProgram A.base.size split C Y V := rfl
  have r : T.parts = partProgram A.base.size split Y := rfl
  rw [c,e] at l
  rw [e] at r
  refine lines_of_dual T W V p i f N d y hp
    (integral_shape A.base.basis split A.base.size i x (inst2 T.complement d y)) ?_ ?_ h
  · rw [l]
    exact lift_read A.base.size split T.complement W.inverse V i x d
  · rw [r]
    exact part_read A.base.size split W.inverse i x d

#print axioms dual_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
