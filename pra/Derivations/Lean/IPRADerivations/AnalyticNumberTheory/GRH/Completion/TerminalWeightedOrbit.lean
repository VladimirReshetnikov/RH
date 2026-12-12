import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeMap

/-! One intertwining matrix identity suffices for all powers. The
coordinate matrix need only be integral after the local scalar
multiplier is applied. This realizes a chain without listing an
intermediate lattice or a transition for each exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixProductDeterminant (product subst_product)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (same lift mul trans symm assoc compose refl lift_product
  subst_same subst_lift subst_mul)
open TerminalLatticeMap (cells identity unit_matrix)
open TerminalLocalConjugation (subst_operator)
open TerminalLocalProfile (operator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def maps (A B Y m : PTm n) :=
  same (mul (lift A m) (lift B m) m) (mul (lift B m) (lift Y m) m) m

ipra_subst maps [subst_same,subst_lift,subst_mul]

private def schema (A B Y m i : PTm n) :=
  cells (mul (lift (operator A m i) m) (lift B m) m)
    (mul (lift B m) (lift (operator Y m i) m) m) m

private theorem schema_eq (A B Y m i : PTm n) :
    formula (schema A B Y m i) = maps (operator A m i) B (operator Y m i) m := rfl

theorem step {A B Y X Z m : PTm n}
    (h : Γ ⊢[PRAAx] maps A B Y m) (ih : Γ ⊢[PRAAx] maps X B Z m) :
    Γ ⊢[PRAAx] maps (product X A m) B (product Z Y m) m := by
  unfold maps at *
  have a := compose (lift_product X A m (Γ := Γ)) (refl (lift B m) m)
  have b := trans (assoc (lift X m) (lift A m) (lift B m) m) (compose (refl (lift X m) m) h)
  have c := trans (symm (assoc (lift X m) (lift B m) (lift Y m) m)) (compose ih (refl (lift Y m) m))
  have d := trans (assoc (lift B m) (lift Z m) (lift Y m) m)
    (compose (refl (lift B m) m) (symm (lift_product Z Y m (Γ := Γ))))
  exact trans (trans a b) (trans c d)

theorem powers (p A B Y m P : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] maps A B Y m) :
    Γ ⊢[PRAAx] maps (operator A m P) B (operator Y m P) m := by
  let S := schema (Syn.shift A) (Syn.shift B) (Syn.shift Y) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,schema_eq,subst_maps,subst_operator,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold operator
      ipra_rw [TerminalLocalPower.start A m scalarOne,TerminalLocalPower.start Y m scalarOne]
        using [subst_maps]
      exact (identity p B m hp).andE₂
    · simp only [S,schema_eq,subst_maps,subst_operator,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [h] using [subst_maps]
      unfold operator
      ipra_rw [TerminalLocalPower.advance (Syn.shift A) (Syn.shift m) scalarOne (var 0),
        TerminalLocalPower.advance (Syn.shift Y) (Syn.shift m) scalarOne (var 0)] using [subst_maps]
      exact step h ih
  ipra_elim all at P using [S,schema_eq,subst_maps,subst_operator]

theorem read {A B Y m : PTm n} (h : Γ ⊢[PRAAx] maps A B Y m) :
    Γ ⊢[PRAAx] same (lift (product A B m) m) (lift (product B Y m) m) m := by
  unfold maps at h
  have a := trans (lift_product A B m) h
  exact trans a (symm (lift_product B Y m))

#print axioms powers
#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedOrbit
