import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularFilter

/-! Find the first nonzero digit of a vector word by bounded
search. Its prefix vanishes even if the search reaches the end. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nz_of_one {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ one) :
    Γ ⊢[PRAAx] neg (a ≐ zero) :=
  .impI (one_ne_zero _ (h.wk.eqSymm.eqTrans .hyp0))

theorem found (f : PTm 2) {N z : PTm n}
    (h : Γ ⊢[PRAAx] neg (exB f N z ≐ zero)) :
    Γ ⊢[PRAAx] lt (wit f N z) N ⋏ neg (inst2 f (wit f N z) z ≐ zero) := by
  refine ex_elim f ?_
  ipra_cases (ex_cases f N z) as [miss,hit] with [h]
  · exact .botE _ (h.impE miss)
  · exact hit

def vectorDigit : PTm 2 := digit (fstT (var 1)) (sndT (var 1)) (var 0)

def pivot (p N u : PTm n) := wit vectorDigit N (pairT p u)

ipra_subst pivot [wit]

theorem coordinates_at (p u j : PTm n) :
    Γ ⊢[PRAAx] inst2 vectorDigit j (pairT p u) ≐ digit p u j := by
  ipra_eval [vectorDigit,subst_digit]

theorem digit_before (p N u i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pivot p N u)) :
    Γ ⊢[PRAAx] digit p u i ≐ zero :=
  (coordinates_at _ _ _).eqSymm.eqTrans (ex_least vectorDigit hi)

theorem first_nonzero (p N u i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] neg (digit p u i ≐ zero)) :
    Γ ⊢[PRAAx] lt (pivot p N u) N ⋏ neg (digit p u (pivot p N u) ≐ zero) := by
  have a : Γ ⊢[PRAAx] neg (inst2 vectorDigit i (pairT p u) ≐ zero) :=
    .impI (h.wk.impE ((coordinates_at _ _ _).eqSymm.eqTrans .hyp0))
  have w := ex_elim vectorDigit (ex_intro vectorDigit a hi)
  exact .andI w.andE₁ (.impI (w.andE₂.wk.impE ((coordinates_at _ _ _).eqTrans .hyp0)))

/-! Check the row equations on a tuple word and a vector
word. The inner sum is over ordinary products of digits.
Only its residue has to vanish. -/

def rowData (p N w l u : PTm n) := pairT (args p N w l) u

def factorBody : PTm 2 :=
  let i := fstT (var 1)
  let a := fstT (sndT (var 1))
  let p := fstT (fstT a)
  cell p (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) i (var 0) *
    digit p (sndT (sndT (var 1))) (var 0)

def rowValue (p N w l u i : PTm n) :=
  ap2 (sumF factorBody) N (pairT i (rowData p N w l u))

def rowTest : PTm 2 :=
  let a := fstT (var 1)
  eqb (rem (ap2 (sumF factorBody) (sndT (fstT a)) (pairT (var 0) (var 1)))
    (fstT (fstT a))) zero

def vanishes (p N w l u : PTm n) := allB rowTest N (rowData p N w l u)

ipra_subst rowData
ipra_subst rowValue
ipra_subst vanishes [allB,subst_ap2]

theorem factor_at (p N w l u i j : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody j (pairT i (rowData p N w l u)) ≐
      cell p N w l i j * digit p u j := by
  unfold rowData args
  ipra_eval [factorBody,subst_cell,subst_digit]

theorem row_test_at (p N w l u i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowTest i (rowData p N w l u) ≐ eqb (rem (rowValue p N w l u i) p) zero := by
  unfold rowValue rowData args
  ipra_eval [rowTest]

theorem read_row (p N w l u i : PTm n) (h : Γ ⊢[PRAAx] vanishes p N w l u ≐ one)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] rem (rowValue p N w l u i) p ≐ zero := by
  have test := Foundations.BoundedReflection.all_elim rowTest h hi
  exact eq_of_eqb_ne (.impI (test.wk.impE ((row_test_at _ _ _ _ _ _).eqTrans .hyp0)))

theorem all_rows (p N w l u : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (rowValue (Syn.shift p) (Syn.shift N) (Syn.shift w) (Syn.shift l) (Syn.shift u) (var 0))
        (Syn.shift p) ≐ zero)) :
    Γ ⊢[PRAAx] vanishes p N w l u ≐ one := by
  refine Foundations.BoundedReflection.all_intro rowTest ?_
  ipra_enter [hi] using [subst_rowData]
  exact nz_of_one ((row_test_at _ _ _ _ _ _).eqTrans (eqb_of_eq (h.allOpen.wk.impE hi)))

#print axioms found
#print axioms digit_before
#print axioms first_nonzero
#print axioms factor_at
#print axioms read_row
#print axioms all_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
