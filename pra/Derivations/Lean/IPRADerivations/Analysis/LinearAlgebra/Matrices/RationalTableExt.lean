import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.GaussianPolynomialMonicRemainderSpecialization
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.RewriteTactics

/-! # Entrywise equality of rectangular table codes

Both the generating programs and the input codes may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.Analysis.RationalTableExt

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_entry)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianRationalFiberVandermonde (table table_row subst_table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameList (X Y k : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0))

def sameCells (X Y h k : PTm n) := Fm.all (lt (var 0) (Syn.shift h) ⟶
  sameList (entry (Syn.shift X) (var 0)) (entry (Syn.shift Y) (var 0)) (Syn.shift k))

ipra_subst sameList [Syn.subst_shift,Syn.shift_subst]
ipra_subst sameCells [Syn.subst_shift,Syn.shift_subst]

theorem list_ext (f g : PTm 2) (k x y : PTm n)
    (h : Γ ⊢[PRAAx] sameList (sequence f k x) (sequence g k y) k) :
    Γ ⊢[PRAAx] sequence f k x ≐ sequence g k y :=
  sequences_equal_of_entries f g k x y h

theorem row_ext (f g : PTm 3) (a b x y i : PTm n)
    (h : Γ ⊢[PRAAx] sameCells (table f a b x) (table g a b y) a b)
    (hi : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] entry (table f a b x) i ≐ entry (table g a b y) i := by
  ipra_specialize h at i as e with [hi] using [sameCells]
  have u := table_row f a b x i hi
  have v := table_row g a b y i hi
  ipra_rw [u,v] at e
  exact u.eqTrans ((list_ext _ _ _ _ _ e).eqTrans v.eqSymm)

theorem table_ext (f g : PTm 3) (a b x y : PTm n)
    (h : Γ ⊢[PRAAx] sameCells (table f a b x) (table g a b y) a b) :
    Γ ⊢[PRAAx] table f a b x ≐ table g a b y := by
  refine list_ext _ _ _ _ _ ?_
  unfold sameList
  ipra_enter [hi] with [h] using [subst_sameCells,subst_table]
  exact row_ext f g _ _ _ _ _ h hi

/-- Reduce equality of two generated tables of the same dimensions to equality of their
entry codes at an arbitrary in-range row and column. Use `with` to carry derivations
and `using` for substitution lemmas as in `ipra_enter`. -/
syntax "ipra_table_ext" " [" ident ", " ident "]" (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_table_ext [$hi, $hj] $[with [$cs,*]]? $[using [$ls,*]]?) =>
    `(tactic| (
      refine table_ext _ _ _ _ _ _ ?_
      unfold sameCells sameList
      ipra_enter [$hi, $hj] $[with [$cs,*]]? $[using [$ls,*]]?))

#print axioms list_ext
#print axioms row_ext
#print axioms table_ext

end LeanProofs.IPRA.Analysis.RationalTableExt
