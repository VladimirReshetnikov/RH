import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeMap

/-! A finite chain of changing lattices for a rational action.
Entry j of U carries B[j+1] into B[j]. Multiplying the integral
transition matrices in this order supplies explicit coordinates
for the powered action on B[P]. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePath

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixProductDeterminant (product subst_product)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedMatrix (lift lift_product subst_lift)
open TerminalLatticeMap (carries check check_eq subst_carries then_map change_action)
open TerminalLocalConjugation (subst_operator)
open TerminalLocalProfile (operator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def base : PTm 1 := unit (sndT (var 0))
private def next : PTm 3 := product (var 1) (entry (fstT (var 2)) (var 0)) (sndT (var 2))
def walk (U m j : PTm n) := ap2 (rec2 base next) j (pairT U m)

ipra_subst walk

theorem start (U m : PTm n) : Γ ⊢[PRAAx] walk U m zero ≐ unit m := by
  refine (rec2_zero base next (pairT U m)).eqTrans ?_
  ipra_eval [base,subst_unit]

theorem advance (U m j : PTm n) :
    Γ ⊢[PRAAx] walk U m (succ j) ≐ product (walk U m j) (entry U j) m := by
  refine (rec2_succ base next j (pairT U m)).eqTrans ?_
  ipra_eval [next,walk,subst_product,subst_entry]

def steps (p X B U m P : PTm n) := Fm.all (lt (var 0) (Syn.shift P) ⟶
  carries (Syn.shift p) (Syn.shift X) (entry (Syn.shift B) (succ (var 0)))
    (entry (Syn.shift B) (var 0)) (entry (Syn.shift U) (var 0)) (Syn.shift m))

ipra_subst steps [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_carries]

theorem at_index {p X B U m P j : PTm n}
    (h : Γ ⊢[PRAAx] steps p X B U m P) (hj : Γ ⊢[PRAAx] lt j P) :
    Γ ⊢[PRAAx] carries p X (entry B (succ j)) (entry B j) (entry U j) m := by
  ipra_elim h at j with [hj] using [steps,subst_carries,subst_entry]

def law (p A B U m P j : PTm n) :=
  le j P ⟶ carries p (lift (operator A m j) m) (entry B j) (entry B zero) (walk U m j) m

private def schema (p A B U m P j : PTm n) : BFm n :=
  .imp (.le j P) (check p (lift (operator A m j) m) (entry B j) (entry B zero) (walk U m j) m)

private theorem schema_eq (p A B U m P j : PTm n) :
    formula (schema p A B U m P j) = law p A B U m P j := rfl

ipra_subst law [subst_carries,subst_lift,subst_operator,subst_entry,subst_walk]

theorem power (p A B U m P : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] steps p (lift A m) B U m P) :
    Γ ⊢[PRAAx] carries p (lift (operator A m P) m) (entry B P) (entry B zero) (walk U m P) m := by
  let S := schema (Syn.shift p) (Syn.shift A) (Syn.shift B) (Syn.shift U)
    (Syn.shift m) (Syn.shift P) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,schema_eq,subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold law operator
      ipra_rw [TerminalLocalPower.start A m scalarOne,start U m] using [subst_carries,subst_lift,subst_entry]
      exact .impI (TerminalLatticeMap.identity _ _ _ hp.wk)
    · simp only [S,schema_eq,subst_law,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,h] using [Fermat.subst_prime,subst_steps,subst_lift]
      unfold law
      ipra_enter [hj] with [hp,h,ih]
      ipra_scope j sh Δ shifting [A,U,m]
      unfold operator
      ipra_rw [TerminalLocalPower.advance A' m' scalarOne j,advance U' m' j] using
        [subst_carries,subst_lift,subst_entry]
      exact change_action (lift_product _ _ _) (then_map hp (at_index h hj) (ih.impE (le_of_lt hj)))
  ipra_elim all at P with [le_refl P] using [S,schema_eq,law]

#print axioms advance
#print axioms power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePath
