import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorCell
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleMotion
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePowerAction

/-! # Two-sided translation of entries in tensor order

A tuple motion acts in the same way on each digit of the tensor
index. Stability of the one-place matrix therefore gives equality
of the corresponding entries of every tensor power. -/

set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total args subst_args motion subst_motion motion_lt
   move_lt move_congr total_pos toPower toPower_lt toPower_move)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalMatrixAlgebra (cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X p d f i j a b k : PTm n}

def stableAt (α : PTm 2) (X p d f x i j a : PTm n) :=
  let t := fun z => motion (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift z) (Syn.shift a) (var 0)
  Fm.all (lt (var 0) (total (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    rationalEq (cell (Syn.shift X) (t i) (inst2 α (t j) (Syn.shift x)))
      (cell (Syn.shift X) (Syn.shift i) (inst2 α (Syn.shift j) (Syn.shift x))))

def stablePair (α : PTm 2) (X p d f x i j : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    stableAt α (Syn.shift X) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift x) (Syn.shift i) (Syn.shift j) (var 0))

def stableRow (α : PTm 2) (X p d f x i : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    stablePair α (Syn.shift X) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift x) (Syn.shift i) (var 0))

/-- Translate both row and column by the same pair of tuples. -/
def stableColumns (α : PTm 2) (X p d f x : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    stableRow α (Syn.shift X) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift x) (var 0))

ipra_subst stableAt [Syn.shift_subst,Syn.subst_shift,subst_total,subst_motion,subst_cell,
  subst_inst2,subst_rationalEq]
ipra_subst stablePair [Syn.shift_subst,Syn.subst_shift,subst_total,subst_stableAt]
ipra_subst stableRow [Syn.shift_subst,Syn.subst_shift,subst_total,subst_stablePair]
ipra_subst stableColumns [Syn.shift_subst,Syn.subst_shift,subst_total,subst_stableRow]

theorem stableColumns_at {α : PTm 2} {x : PTm n} (h : Γ ⊢[PRAAx] stableColumns α X p d f x)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f))
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    Γ ⊢[PRAAx] rationalEq (cell X (motion p d f i a b) (inst2 α (motion p d f j a b) x))
      (cell X i (inst2 α j x)) := by
  ipra_elim h at i with [hi] using [stableColumns,subst_total,subst_stableRow]
    at j with [hj] using [stableRow,subst_total,subst_stablePair]
    at a with [ha] using [stablePair,subst_total,subst_stableAt]
    at b with [hb] using [stableAt,subst_total,subst_motion,subst_cell,subst_inst2,subst_rationalEq]

/-- Use the same numbering for rows and columns. -/
def stable (X p d f : PTm n) := stableColumns (var 0) X p d f zero

ipra_subst stable [subst_stableColumns]

theorem stable_at (h : Γ ⊢[PRAAx] stable X p d f)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f))
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    Γ ⊢[PRAAx] rationalEq (cell X (motion p d f i a b) (motion p d f j a b)) (cell X i j) := by
  have e := stableColumns_at (α := var 0) (x := zero) (X := X) (p := p) (d := d) (f := f) h hi hj ha hb
  simpa only [SumTactics.inst2_var0] using e

private theorem motion_digit (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (ha : Γ ⊢[PRAAx] lt a (total p d f))
    (hb : Γ ⊢[PRAAx] lt b (total p d f)) (hk : Γ ⊢[PRAAx] lt k f) :
    let e := fun z => digit (total p d one) (inst2 toPower z (args p d f)) k
    Γ ⊢[PRAAx] e (motion p d f i a b) ≐ motion p d one (e i) (e a) (e b) := by
  dsimp only
  exact (toPower_move true hp (move_lt true hp hi ha) hb hk).eqTrans
    (move_congr true p d one (toPower_move true hp hi ha hk) (.eqRefl _))

private theorem stable_digit (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] stable X p d one)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f))
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f))
    (hk : Γ ⊢[PRAAx] lt k f) :
    let e := fun z => digit (total p d one) (inst2 toPower z (args p d f)) k
    Γ ⊢[PRAAx] rationalEq (cell X (e (motion p d f i a b)) (e (motion p d f j a b)))
      (cell X (e i) (e j)) := by
  intro e
  have bound (z : PTm n) : Γ ⊢[PRAAx] lt (e z) (total p d one) :=
    (div_mod_at (x := quo (inst2 toPower z (args p d f)) (pw (total p d one) k))
      (Common.pos_of_one_le (total_pos d one hp))).andE₂
  have eq := cell_congr (.eqRefl X) (motion_digit hp hi ha hb hk) (motion_digit hp hj ha hb hk)
  exact rationalEq_congr eq.eqSymm (.eqRefl _)
    (stable_at h (bound i) (bound j) (bound a) (bound b))

theorem power_stable_at (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] stable X p d one)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f))
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    let T := power X (total p d one) f
    let e := fun z => inst2 toPower z (args p d f)
    Γ ⊢[PRAAx] rationalEq (cell T (e (motion p d f i a b)) (e (motion p d f j a b)))
      (cell T (e i) (e j)) := by
  dsimp only
  refine power_cell_congr (total_pos d one hp)
    (toPower_lt hp (motion_lt hp hi ha hb)) (toPower_lt hp (motion_lt hp hj ha hb))
    (toPower_lt hp hi) (toPower_lt hp hj) ?_
  unfold sameFactors
  ipra_enter [hk] with [hp,h,hi,hj,ha,hb] using
    [subst_digit,subst_inst2,subst_args,subst_total,subst_motion,subst_cell,subst_rationalEq,subst_stable]
  exact stable_digit hp h hi hj ha hb hk

#print axioms stable_at
#print axioms power_stable_at

end LeanProofs.IPRA.Analysis.RationalTensorPower
