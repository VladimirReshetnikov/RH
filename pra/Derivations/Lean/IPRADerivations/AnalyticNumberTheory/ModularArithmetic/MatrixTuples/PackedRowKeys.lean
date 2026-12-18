import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStack
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCyclicChart

/-! # First-row coordinates for a stack of square blocks

The code has r digits in radix p^d. Reading the l-th digit returns
the first row of the l-th block. Decoding uses the supplied cyclic
chart separately at each digit. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.ResidueWords (code subst_code code_lt code_digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d r B z l : PTm n} {T : PTm 2}

private def keyBody : PTm 2 :=
  let p := fstT (fstT (var 1))
  let d := sndT (fstT (var 1))
  let r := fstT (sndT (var 1))
  let A := sndT (sndT (var 1))
  row p d d (rowBlock p d r d A (var 0)) zero

def rowKeys (p d r A : PTm n) :=
  code keyBody r (pairT (pairT p d) (pairT r A)) (pw p d)

private def chooseBlock (T : PTm 2) : PTm 2 :=
  let p := fstT (fstT (var 1))
  let d := sndT (fstT (var 1))
  let i := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  inst2 T (column p d i (var 0)) z

def fromKeys (T : PTm 2) (p d r i z : PTm n) :=
  stack (chooseBlock T) p d r d (pairT (pairT p d) (pairT i z))

ipra_subst rowKeys [subst_code]
ipra_subst fromKeys [subst_stack]

theorem rowKeys_lt (d r A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (rowKeys p d r A) (pw (pw p d) r) :=
  code_lt _ _ _ (pw_one_le hp _)

theorem rowKeys_at (A : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] column p d (rowKeys p d r A) l ≐ row p d d (rowBlock p d r d A l) zero := by
  have e : Γ ⊢[PRAAx] inst2 keyBody l (pairT (pairT p d) (pairT r A)) ≐
      row p d d (rowBlock p d r d A l) zero := by
    ipra_eval [keyBody,subst_row,subst_rowBlock]
  have h := pw_one_le hp d
  exact (code_digit _ _ h hl).eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans
    (rem_of_lt (Common.pos_of_one_le h) (row_lt _ _ _ _ hp)))

theorem fromKeys_lt (T : PTm 2) (d r i z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (fromKeys T p d r i z) (size p (d*r) d) :=
  stack_lt _ _ _ _ _ hp

private theorem chooseBlock_at (T : PTm 2) (p d i z l : PTm n) :
    Γ ⊢[PRAAx] inst2 (chooseBlock T) l (pairT (pairT p d) (pairT i z)) ≐ inst2 T (column p d i l) z := by
  change Γ ⊢[PRAAx] Syn.subst ![l,pairT (pairT p d) (pairT i z)] (chooseBlock T) ≐ _
  simp only [chooseBlock,subst_inst2,subst_column,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair] using [subst_inst2,subst_column]

theorem fromKeys_at (i : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] rowBlock p d r d (fromKeys T p d r i z) l ≐ inst2 T (column p d i l) z := by
  have e := chooseBlock_at (Γ := Γ) T p d i z l
  have a := (rowChart_at h (column_lt d i l hp)).andE₁
  exact (rowBlock_stack hp hd hl (lt_congr e.eqSymm (.eqRefl _) a)).eqTrans e

#print axioms rowKeys_at
#print axioms fromKeys_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
