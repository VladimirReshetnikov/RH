import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleEnumeration

/-! # Filtering invertible tuples by prescribed entries

A mask on row and column indices picks out entries that must agree
with the identity in every slot. Filtering ranks already known to
represent units avoids a second invertibility check. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple.Fixed

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_cases all_intro all_elim one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteGluing (one_of_ne)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M : PTm 3} {q d f z g i j l w : PTm n}

def params (q d f z : PTm n) := pairT (args q d f) z
def field (M : PTm 3) (q d z w l i j : PTm n) :=
  inst3 M i j z * digit q (get q d w l) (d*i+j)

ipra_subst params [subst_args]
ipra_subst field [subst_inst3,subst_digit,subst_get]

def testEntry (M : PTm 3) : PTm 2 :=
  let i := fstT (var 1)
  let l := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  let q := fstT (fstT x)
  let d := sndT (fstT x)
  let z := fstT (sndT x)
  let w := fstT (sndT (sndT x))
  let v := sndT (sndT (sndT x))
  eqb (field M q d z w l i (var 0)) (field M q d z v l i (var 0))

def testRow (M : PTm 3) : PTm 2 :=
  allB (testEntry M) (sndT (fstT (sndT (var 1)))) (pairT (var 0) (var 1))

def testSlot (M : PTm 3) : PTm 2 :=
  allB (testRow M) (sndT (fstT (var 1))) (pairT (var 0) (var 1))

def comparison (q d z w v : PTm n) := pairT (pairT q d) (pairT z (pairT w v))

def filter (M : PTm 3) : PTm 2 :=
  let u := fstT (var 1)
  let q := fstT u
  let d := fstT (sndT u)
  let f := sndT (sndT u)
  let z := sndT (var 1)
  allB (testSlot M) f (comparison q d z (code q d f (var 0)) (origin q d f))

ipra_subst comparison

theorem filter_at (M : PTm 3) (q d f z g : PTm n) :
    Γ ⊢[PRAAx] inst2 (filter M) g (params q d f z) ≐
      allB (testSlot M) f (comparison q d z (code q d f g) (origin q d f)) := by
  ipra_eval [filter,params,args,allB,subst_comparison,subst_code,subst_origin]

theorem slot_at (M : PTm 3) (q d z w v l : PTm n) :
    let x := comparison q d z w v
    Γ ⊢[PRAAx] inst2 (testSlot M) l x ≐ allB (testRow M) d (pairT l x) := by
  dsimp only
  ipra_eval [testSlot,allB,comparison]

theorem row_at (M : PTm 3) (q d z w v l i : PTm n) :
    let y := pairT l (comparison q d z w v)
    Γ ⊢[PRAAx] inst2 (testRow M) i y ≐ allB (testEntry M) d (pairT i y) := by
  dsimp only
  ipra_eval [testRow,allB,comparison]

theorem entry_at (M : PTm 3) (q d z w v l i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (testEntry M) j (pairT i (pairT l (comparison q d z w v))) ≐
      eqb (field M q d z w l i j) (field M q d z v l i j) := by
  ipra_eval [testEntry,comparison,subst_eqb,subst_field]

private theorem transfer {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) (h : Γ ⊢[PRAAx] neg (x ≐ zero)) :
    Γ ⊢[PRAAx] neg (y ≐ zero) := .impI (h.wk.impE (e.wk.eqTrans .hyp0))

theorem fixed_at (h : Γ ⊢[PRAAx] neg (inst2 (filter M) g (params q d f z) ≐ zero))
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] field M q d z (code q d f g) l i j ≐ field M q d z (origin q d f) l i j := by
  have a := one_of_ne (all_cases _ _ _) (transfer (filter_at _ _ _ _ _ _) h)
  have b := one_of_ne (all_cases _ _ _) (transfer (slot_at _ _ _ _ _ _ _) (all_elim _ a hl))
  have c := one_of_ne (all_cases _ _ _) (transfer (row_at _ _ _ _ _ _ _ _) (all_elim _ b hi))
  exact read_eqb (transfer (entry_at _ _ _ _ _ _ _ _ _) (all_elim _ c hj))

private theorem nonzero_of_one {x : PTm n} (e : Γ ⊢[PRAAx] x ≐ one) :
    Γ ⊢[PRAAx] neg (x ≐ zero) := .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

def row (M : PTm 3) (q d z w v l i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    field M (Syn.shift q) (Syn.shift d) (Syn.shift z) (Syn.shift w)
      (Syn.shift l) (Syn.shift i) (var 0) ≐
    field M (Syn.shift q) (Syn.shift d) (Syn.shift z) (Syn.shift v)
      (Syn.shift l) (Syn.shift i) (var 0))

def slot (M : PTm 3) (q d z w v l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ row M (Syn.shift q) (Syn.shift d)
    (Syn.shift z) (Syn.shift w) (Syn.shift v) (Syn.shift l) (var 0))

def agrees (M : PTm 3) (q d f z w v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ slot M (Syn.shift q) (Syn.shift d)
    (Syn.shift z) (Syn.shift w) (Syn.shift v) (var 0))

ipra_subst row [Syn.shift_subst,Syn.subst_shift,subst_field]
ipra_subst slot [Syn.shift_subst,Syn.subst_shift,subst_row]
ipra_subst agrees [Syn.shift_subst,Syn.subst_shift,subst_slot]

theorem agrees_at {v : PTm n} (h : Γ ⊢[PRAAx] agrees M q d f z w v) (hl : Γ ⊢[PRAAx] lt l f) :
    Γ ⊢[PRAAx] slot M q d z w v l := by
  ipra_elim h at l with [hl] using [agrees,subst_slot]

theorem slot_entry {v : PTm n} (h : Γ ⊢[PRAAx] slot M q d z w v l) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] row M q d z w v l i := by
  ipra_elim h at i with [hi] using [slot,subst_row]

theorem row_entry {v : PTm n} (h : Γ ⊢[PRAAx] row M q d z w v l i) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] field M q d z w l i j ≐ field M q d z v l i j := by
  ipra_elim h at j with [hj] using [row,subst_field]

theorem filter_of_agrees
    (h : Γ ⊢[PRAAx] agrees M q d f z (code q d f g) (origin q d f)) :
    Γ ⊢[PRAAx] neg (inst2 (filter M) g (params q d f z) ≐ zero) := by
  refine nonzero_of_one ((filter_at _ _ _ _ _ _).eqTrans (all_intro _ ?_))
  ipra_enter [hl] with [h] using [subst_comparison,subst_agrees,subst_code,subst_origin]
  have b := agrees_at h hl
  refine nonzero_of_one ((slot_at _ _ _ _ _ _ _).eqTrans (all_intro _ ?_))
  ipra_enter [hi] with [b] using [subst_comparison,subst_slot,subst_code,subst_origin]
  have b := slot_entry b hi
  refine nonzero_of_one ((row_at _ _ _ _ _ _ _ _).eqTrans (all_intro _ ?_))
  ipra_enter [hj] with [b] using [subst_comparison,subst_row,subst_code,subst_origin]
  have b := row_entry b hj
  exact nonzero_of_one ((entry_at _ _ _ _ _ _ _ _ _).eqTrans (eqb_of_eq b))

theorem filter_zero (M : PTm 3) (d f z : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] neg (inst2 (filter M) zero (params q d f z) ≐ zero) := by
  apply filter_of_agrees
  ipra_rw [code_zero d f hq] using [subst_agrees]
  unfold agrees slot row
  ipra_enter [_hl,_hi,_hj] using [subst_field,subst_origin]
  exact .eqRefl _

#print axioms fixed_at
#print axioms filter_zero

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple.Fixed
