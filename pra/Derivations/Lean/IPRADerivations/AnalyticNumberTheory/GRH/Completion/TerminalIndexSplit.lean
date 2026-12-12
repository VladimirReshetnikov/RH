import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedChoice

/-! Split the full power of a commuting product. The two determinant
indices will only need to be cleared after taking this power. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixProductDeterminant (product subst_product)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (same mul lift symm trans refl assoc compose lift_product
  subst_same subst_mul subst_lift)
open TerminalLatticeMap (cells)
open TerminalLocalConjugation (subst_operator)
open TerminalLocalProfile (operator)
open TerminalWeightedOrbit (maps subst_maps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (X U Y m : PTm n) :=
  same (lift X m) (mul (lift U m) (lift Y m) m) m

ipra_subst factor [subst_same,subst_mul,subst_lift]

private theorem shuffle (A B C D m : PTm n)
    (comm : Γ ⊢[PRAAx] same (mul B C m) (mul C B m) m) :
    Γ ⊢[PRAAx] same (mul (mul A B m) (mul C D m) m)
      (mul (mul A C m) (mul B D m) m) m := by
  have mid := trans (symm (assoc B C D m)) (trans (compose comm (refl D m)) (assoc C B D m))
  exact trans (assoc A B (mul C D m) m) (trans (compose (refl A m) mid) (symm (assoc A C (mul B D m) m)))

theorem step {X U Y A B C m : PTm n}
    (e : Γ ⊢[PRAAx] factor X U Y m) (prior : Γ ⊢[PRAAx] factor A B C m)
    (comm : Γ ⊢[PRAAx] maps C U C m) :
    Γ ⊢[PRAAx] factor (product A X m) (product B U m) (product C Y m) m := by
  unfold factor at *
  unfold maps at comm
  have a := trans (lift_product A X m) (compose prior e)
  have b := compose (lift_product (Γ := Γ) B U m) (lift_product C Y m)
  exact trans a (trans (shuffle (lift B m) (lift C m) (lift U m) (lift Y m) m comm) (symm b))

private def schema (X U Y m i : PTm n) :=
  cells (lift (operator X m i) m)
    (mul (lift (operator U m i) m) (lift (operator Y m i) m) m) m

private theorem schema_eq (X U Y m i : PTm n) :
    formula (schema X U Y m i) =
      factor (operator X m i) (operator U m i) (operator Y m i) m := rfl

theorem powers (p X U Y m P : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] factor X U Y m) (comm : Γ ⊢[PRAAx] maps Y U Y m) :
    Γ ⊢[PRAAx] factor (operator X m P) (operator U m P) (operator Y m P) m := by
  let S := schema (Syn.shift X) (Syn.shift U) (Syn.shift Y) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,schema_eq,subst_factor,subst_operator,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold operator
      ipra_rw [TerminalLocalPower.start X m scalarOne,TerminalLocalPower.start U m scalarOne,
        TerminalLocalPower.start Y m scalarOne] using [subst_factor]
      exact symm (TerminalLatticeNeutral.right (unit m) m)
    · simp only [S,schema_eq,subst_factor,subst_operator,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,e,comm] using [Fermat.subst_prime,subst_factor,subst_maps]
      unfold operator
      ipra_rw [TerminalLocalPower.advance (Syn.shift X) (Syn.shift m) scalarOne (var 0),
        TerminalLocalPower.advance (Syn.shift U) (Syn.shift m) scalarOne (var 0),
        TerminalLocalPower.advance (Syn.shift Y) (Syn.shift m) scalarOne (var 0)] using [subst_factor]
      exact step e ih (TerminalWeightedOrbit.powers _ (Syn.shift Y) (Syn.shift U) (Syn.shift Y) (Syn.shift m) (var 0) hp comm)
  ipra_elim all at P using [S,schema_eq,subst_factor,subst_operator]

#print axioms powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
