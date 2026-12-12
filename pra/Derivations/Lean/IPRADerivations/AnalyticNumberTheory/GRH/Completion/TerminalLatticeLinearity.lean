import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePrimes

/-! A power orbit starting at B is the orbit starting at the unit
matrix followed by right multiplication by B. The statement is
uniform in the exponent, including m itself. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianRationalSyntheticDivision (qone)
open TerminalIndexedCompanion (unit identity subst_unit)
open TerminalIndexedLattice (walk start subst_walk)
open TerminalIndexedMatrix (lift same sameRow mul compose refl trans symm assoc subst_lift subst_mul subst_same)
open TerminalLatticeMap (cells unit_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem left_unit (B m : PTm n) :
    Γ ⊢[PRAAx] same (lift B m) (mul (lift (unit m) m) (lift B m) m) m := by
  have t := unit_matrix (Γ := Γ) m
  have a := compose t (refl (lift B m) m)
  have b := TerminalIndexedScale.commute (Γ := Γ) qone (lift B m) m
  have c := compose (refl (lift B m) m) (symm t)
  have d : Γ ⊢[PRAAx] same (mul (lift B m) (lift (unit m) m) m) (lift B m) m := by
    unfold same sameRow
    ipra_enter [hi,hj] using [subst_unit,subst_lift,subst_mul]
    exact identity _ _ _ _ hi hj
  have e := trans a b
  have f := trans c d
  exact symm (trans e f)

def linear (X B m j : PTm n) :=
  same (lift (walk X B m j) m) (mul (lift (walk X (unit m) m j) m) (lift B m) m) m

ipra_subst linear [subst_same,subst_lift,subst_walk,subst_unit,subst_mul]

private theorem step_linear (X B m j : PTm n) (h : Γ ⊢[PRAAx] linear X B m j) :
    Γ ⊢[PRAAx] linear X B m (succ j) := by
  unfold linear at h ⊢
  have a := symm (next (Γ := Γ) X B m j)
  have b := compose (refl (lift X m) m) h
  have c := symm (assoc (Γ := Γ) (lift X m) (lift (walk X (unit m) m j) m) (lift B m) m)
  have d := compose (next (Γ := Γ) X (unit m) m j) (refl (lift B m) m)
  exact trans (trans a b) (trans c d)

private def syntaxLinear (X B m j : PTm n) : BFm n :=
  cells (lift (walk X B m j) m) (mul (lift (walk X (unit m) m j) m) (lift B m) m) m

private theorem syntax_linear (X B m j : PTm n) :
    formula (syntaxLinear X B m j) = linear X B m j := rfl

theorem linearity (X B m j : PTm n) : Γ ⊢[PRAAx] linear X B m j := by
  let S := syntaxLinear (Syn.shift X) (Syn.shift B) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,syntax_linear,subst_linear,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold linear
      ipra_rw [start X B m,start X (unit m) m] using [subst_lift,subst_mul,subst_same]
      exact left_unit B m
    · simp only [S,syntax_linear,subst_linear,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih]
      exact step_linear _ _ _ _ ih
  simp only [S,syntax_linear] at all
  ipra_elim all at j using [subst_linear]

#print axioms linearity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
