import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceEntry

import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutInputs

/-! # Evaluation of the normalized pair row at two arguments -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalMetricGraph (topForm subst_twist subst_coefficientPair)
open RationalStarAlgebraTraceForm (subst_traceForm)

variable {n : ℕ}

def read (s : TracePair 2) (w u : PTm n) : TracePair n :=
  let get := fun t => inst2 t w u
  ⟨get s.E, get s.a, get s.C, get s.G, get s.Y, get s.v⟩

theorem read_row (s : TracePair 2) (x y : Side 2) (J l t M N T f k c d c' d' : PTm 2)
    (w u : PTm n) :
    let get := fun t => inst2 t w u
    (s.row x y J l t M N T f k c d c' d').read w u =
      (s.read w u).row (x.read w u) (y.read w u) (get J) (get l) (get t) (get M) (get N)
        (get T) (get f) (get k) (get c) (get d) (get c') (get d') := by
  simp [row, PairRow.read, read, Side.read, Cut.read, Side.reprice, topForm, inst2,
    subst_traceForm, subst_twist, subst_coefficientPair, two, one]

variable {Γ : List (Fm PTm n)} {count u z : PTm n}
theorem mixed_table (s : TracePair 2) (x y : Side 2) (J l t M N T f k c d c' d' : PTm 2)
    (entry :
      let w : PTm (n+1) := var 0
      let v := Syn.shift u
      let get := fun t => inst2 t w v
      let r := (s.read w v).row (x.read w v) (y.read w v) (get J) (get l) (get t) (get M)
        (get N) (get T) (get f) (get k) (get c) (get d) (get c') (get d')
      (lt w (Syn.shift count) :: Γ.map Fm.shift) ⊢[PRAAx] r.mixedEntry) :
    Γ ⊢[PRAAx] (s.row x y J l t M N T f k c d c' d').mixedTable count u := by
  unfold PairRow.mixedTable
  ipra_enter [hw]
  rw [read_row]
  exact entry

theorem same_table (s : TracePair 2) (x y : Side 2) (J l t M N T f k c d c' d' : PTm 2)
    (entry :
      let w : PTm (n+1) := var 0
      let v := Syn.shift u
      let get := fun t => inst2 t w v
      let r := (s.read w v).row (x.read w v) (y.read w v) (get J) (get l) (get t) (get M)
        (get N) (get T) (get f) (get k) (get c) (get d) (get c') (get d')
      (lt w (Syn.shift count) :: Γ.map Fm.shift) ⊢[PRAAx] r.sameEntry (Syn.shift z)) :
    Γ ⊢[PRAAx] (s.row x y J l t M N T f k c d c' d').sameTable count u z := by
  unfold PairRow.sameTable
  ipra_enter [hw]
  rw [read_row]
  exact entry

#print axioms read_row
#print axioms mixed_table
#print axioms same_table

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
