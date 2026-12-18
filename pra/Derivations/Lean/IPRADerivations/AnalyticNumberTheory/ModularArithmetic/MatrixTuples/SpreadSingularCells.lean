import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularLevel
import IPRADerivations.Foundations.RadixUniqueness

/-! Read the ambient matrix space as words. A tuple program
M returns one word per index. The place digit in this word
contains the matrix entries in row order. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cell (p N w l i j : PTm n) :=
  digit p (digit (base p N) w l) (N*i+j)

def table (M : PTm 2) : PTm 3 :=
  let q := sndT (var 2)
  let z := sndT q
  cell (fstT (fstT z)) (sndT (fstT z)) (inst2 M (fstT q) z) (fstT (var 2)) (var 0) (var 1)

ipra_subst cell

theorem table_at (M : PTm 2) (p N s t x l i j : PTm n) :
    let z := args p N s t
    Γ ⊢[PRAAx] inst3 (table M) i j (pairT l (pairT x z)) ≐ cell p N (inst2 M x z) l i j := by
  intro z
  unfold z args
  ipra_eval [table,subst_cell]
  change Γ ⊢[PRAAx] cell p N (inst2 M (fstT (sndT (pairT l (pairT x z))))
    (sndT (sndT (pairT l (pairT x z))))) l i j ≐ cell p N (inst2 M x z) l i j
  ipra_rw [snd_pair l (pairT x z),fst_pair x z,snd_pair x z] using [subst_cell,subst_inst2]

theorem at_digit (M : PTm 2) (p N s t x l d : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N) :
    let z := args p N s t
    Γ ⊢[PRAAx] rem (inst3 (table M) (quo d N) (rem d N) (pairT l (pairT x z))) p ≐
      digit p (digit (base p N) (inst2 M x z) l) d := by
  intro z
  have addr := (div_mod_at (x := d) (Common.pos_of_one_le hn)).andE₁
  ipra_rw [table_at] using [subst_inst3,subst_cell]
  unfold cell
  ipra_rw [← addr] using [subst_digit]
  exact (Division.div_mod_of_lt (Common.pos_of_two_le hp)
    (div_mod_at (Common.pos_of_two_le hp)).andE₂).andE₂

theorem matrix_entry (A : PTm 3) (p N x y i j : PTm n)
    (h : Γ ⊢[PRAAx] sameMatrix A p N x y) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (inst3 A i j x) p ≐ rem (inst3 A i j y) p := by
  have r : Γ ⊢[PRAAx] equalMod (rowB A) p N (pairT i x) (pairT i y) := by
    ipra_elim h at i with [hi] using [sameMatrix,subst_equalMod]
  have e := read_mod _ _ _ _ _ _ r hj
  ipra_rw [row_at,row_at] at e using [subst_inst3]
  exact e

#print axioms table_at
#print axioms at_digit
#print axioms matrix_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
