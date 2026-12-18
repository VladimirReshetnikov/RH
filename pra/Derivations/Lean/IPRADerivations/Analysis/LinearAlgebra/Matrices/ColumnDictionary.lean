import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Foundations.RuntimePermutationPrefix
import IPRADerivations.Core.SpecializeTactic

/-! # Tables whose final columns are taken from a dictionary

Indices may repeat and need no preliminary validation. A single
index selects a whole column across all rows. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.ColumnDictionary

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (flag long short)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalArithmetic (select select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Z c v r w j t i : PTm n}

def equalColumn (P Z c j t : PTm n) := Fm.all (lt (var 0) (Syn.shift c) ⟶
  cell (Syn.shift P) (var 0) (Syn.shift j) ≐ cell (Syn.shift Z) (var 0) (Syn.shift t))

def member (P Z c w j : PTm n) := Fm.ex (lt (var 0) (Syn.shift w) ⋏
  equalColumn (Syn.shift P) (Syn.shift Z) (Syn.shift c) (Syn.shift j) (var 0))

def suffix (P Z c v r w : PTm n) := Fm.all (lt (var 0) (Syn.shift v) ⟶ le (Syn.shift r) (var 0) ⟶
  member (Syn.shift P) (Syn.shift Z) (Syn.shift c) (Syn.shift w) (var 0))

ipra_subst equalColumn [Syn.shift_subst,Syn.subst_shift,subst_cell]
ipra_subst member [Syn.shift_subst,Syn.subst_shift,subst_equalColumn]
ipra_subst suffix [Syn.shift_subst,Syn.subst_shift,subst_member]

theorem read (h : Γ ⊢[PRAAx] equalColumn P Z c j t) (hi : Γ ⊢[PRAAx] lt i c) :
    Γ ⊢[PRAAx] cell P i j ≐ cell Z i t := by
  ipra_elim h at i with [hi] using [equalColumn,subst_cell]

theorem member_of_column (ht : Γ ⊢[PRAAx] lt t w) (h : Γ ⊢[PRAAx] equalColumn P Z c j t) :
    Γ ⊢[PRAAx] member P Z c w j := by
  refine .exI t ?_
  simp [subst_equalColumn,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact .andI ht h

theorem at_suffix (h : Γ ⊢[PRAAx] suffix P Z c v r w)
    (hj : Γ ⊢[PRAAx] lt j v) (late : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] member P Z c w j := by
  ipra_elim h at j with [hj,late] using [suffix,subst_member]

private def body : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  select (flag (fstT b) (var 1))
    (cell (fstT a) (var 0) (rem (entry (sndT a) (var 1)) (fstT (sndT b))))
    (entry (sndT (sndT b)) (var 0))

/-- Repeat the template T before r, then select dictionary columns by I. -/
def assemble (T I Z c v r w : PTm n) :=
  table body c v (pairT (pairT Z I) (pairT r (pairT w T)))

ipra_subst assemble

theorem lookup (T I Z r w : PTm n) (hi : Γ ⊢[PRAAx] lt i c) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] cell (assemble T I Z c v r w) i j ≐
      select (flag r j) (cell Z i (rem (entry I j) w)) (entry T i) := by
  refine (table_lookup body _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [body]

theorem template (T I Z w : PTm n) (hi : Γ ⊢[PRAAx] lt i c)
    (hj : Γ ⊢[PRAAx] lt j v) (early : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (assemble T I Z c v r w) i j ≐ entry T i :=
  (lookup T I Z r w hi hj).eqTrans (select_one _ _ _ (short _ _ early))

theorem selected (T I Z w : PTm n) (hj : Γ ⊢[PRAAx] lt j v) (late : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] equalColumn (assemble T I Z c v r w) Z c j (rem (entry I j) w) := by
  unfold equalColumn
  ipra_enter [hi] with [hj,late] using [subst_cell,subst_assemble,subst_entry]
  ipra_scope i sh Δ shifting [T,I,Z,r,w]
  exact (lookup T' I' Z' r' w' hi hj).eqTrans (select_zero _ _ _ (long _ _ late))

theorem assemble_suffix (T I Z c v r : PTm n) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] suffix (assemble T I Z c v r w) Z c v r w := by
  unfold suffix
  ipra_enter [hj,late] with [hw] using [subst_member,subst_assemble]
  ipra_scope j sh Δ shifting [T,I,Z,w]
  exact member_of_column (div_mod_at (x := entry I' j) (Common.pos_of_one_le hw)).andE₂
    (selected T' I' Z' w' hj late)

#print axioms read
#print axioms member_of_column
#print axioms at_suffix
#print axioms template
#print axioms selected
#print axioms assemble_suffix

end LeanProofs.IPRA.Analysis.ColumnDictionary
