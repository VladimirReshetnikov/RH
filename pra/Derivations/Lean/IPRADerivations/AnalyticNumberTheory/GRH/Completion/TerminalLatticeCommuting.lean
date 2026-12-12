import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeTransport

/-! Extending along X preserves every previously certified integral
action Y commuting with X. Use bounded induction to carry the fixed
matrix N through every power, then collect along the other axis. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalIndexedLattice (walk start advance subst_walk)
open TerminalIndexedMatrix (lift same mul trans compose refl symm assoc lift_product subst_lift subst_mul subst_same)
open TerminalLatticeMap (carries cells)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commutes (X Y m : PTm n) := same (mul Y (lift X m) m) (mul (lift X m) Y m) m
def acts (Y D m N : PTm n) := same (mul Y (lift D m) m) (mul (lift D m) (lift N m) m) m

ipra_subst commutes [subst_same,subst_mul,subst_lift]
ipra_subst acts [subst_same,subst_mul,subst_lift]

private theorem action_step (X Y D m N : PTm n) (c : Γ ⊢[PRAAx] commutes X Y m)
    (h : Γ ⊢[PRAAx] acts Y D m N) :
    Γ ⊢[PRAAx] acts Y (RationalMatrixProductDeterminant.product X D m) m N := by
  unfold commutes at c
  unfold acts at h ⊢
  have l := lift_product (Γ := Γ) X D m
  have a := trans (compose (refl Y m) l) (symm (assoc Y (lift X m) (lift D m) m))
  have b := trans (compose c (refl (lift D m) m)) (assoc (lift X m) Y (lift D m) m)
  have d := trans (compose (refl (lift X m) m) h)
    (symm (assoc (lift X m) (lift D m) (lift N m) m))
  have e := compose (symm l) (refl (lift N m) m)
  have t := trans a b
  have u := trans d e
  exact trans t u

private def check (X B m Y N j : PTm n) : BFm n :=
  let D := lift (walk X B m j) m
  cells (mul Y D m) (mul D (lift N m) m) m

private theorem check_eq (X B m Y N j : PTm n) :
    formula (check X B m Y N j) = acts Y (walk X B m j) m N := rfl

theorem powers (X B m Y N : PTm n) (c : Γ ⊢[PRAAx] commutes X Y m)
    (h : Γ ⊢[PRAAx] acts Y B m N) :
    Γ ⊢[PRAAx] preserved false X B m Y N := by
  let S := check (Syn.shift X) (Syn.shift B) (Syn.shift m) (Syn.shift Y) (Syn.shift N) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,check_eq,subst_acts,subst_walk,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      ipra_rw [start X B m] using [subst_acts]
      exact h
    · simp only [S,check_eq,subst_acts,subst_walk,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [c] using [subst_commutes]
      ipra_rw [advance (Syn.shift X) (Syn.shift B) (Syn.shift m) (var 0)] using [subst_acts]
      exact action_step _ _ _ _ _ c ih
  simp only [S,check_eq] at all
  exact .allI (.impI all.allOpen.wk)

def inherited (p X B m N : PTm n) := collect false X B m (index p X B m) N

ipra_subst inherited [subst_collect,subst_index]

theorem inherit_map (p X B m Y N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (determinant B m))
    (c : Γ ⊢[PRAAx] commutes X Y m) (h : Γ ⊢[PRAAx] carries p Y B B N m) :
    Γ ⊢[PRAAx] carries p Y (basis p X B m) (basis p X B m) (inherited p X B m N) m :=
  transport false p X B m Y N hp hn h.andE₁ (powers _ _ _ _ _ c h.andE₂)

#print axioms powers
#print axioms inherit_map

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
