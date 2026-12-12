import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedElement

/-! Rational multiplication matrices recover the action of a powered
element in the monic quotient at every exponent. This lets a local
chain for the original gamma act on every auxiliary column. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeAction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalGaussianEmbedding (scalarOne embed_one subst_scalarOne)
open RationalMonicScalarNorm (multiplicationMatrix)
open TerminalIndexedAction (action power subst_action subst_power)
open TerminalIndexedMatrix (same mul lift lift_product compose trans symm subst_lift subst_same)
open TerminalInverseColumn (represented)
open TerminalLatticeMap (cells unit_matrix)
open TerminalLocalConjugation (subst_operator)
open TerminalLocalProfile (operator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def law (F G A m j : PTm n) :=
  same (power F G m scalarOne j) (lift (operator A m j) m) m
ipra_subst law [subst_same,subst_power,subst_scalarOne,subst_lift,subst_operator]

private def check (F G A m j : PTm n) :=
  cells (power F G m scalarOne j) (lift (operator A m j) m) m

private theorem check_eq (F G A m j : PTm n) : formula (check F G A m j) = law F G A m j := rfl

private theorem initial (F G A m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] law F G A m zero := by
  have e := TerminalIndexedAction.start F G m scalarOne hm
  ipra_rw [embed_one] at e using [subst_same,subst_power,GaussianScalarDiagonalDeterminant.subst_diagonal]
  unfold law operator
  ipra_rw [TerminalLocalPower.start A m scalarOne] using [subst_same,subst_lift,subst_power]
  exact trans e (symm (unit_matrix m))

private theorem step (F G A m j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (a : Γ ⊢[PRAAx] same (action F G m) (lift A m) m)
    (ih : Γ ⊢[PRAAx] law F G A m j) :
    Γ ⊢[PRAAx] law F G A m (succ j) := by
  have e := TerminalIndexedAction.advance F G m scalarOne j hm len hf
  unfold law at ih ⊢
  have b := trans e (compose ih a)
  have c := lift_product (Γ := Γ) (operator A m j) A m
  unfold operator
  ipra_rw [TerminalLocalPower.advance A m scalarOne j] using [subst_same,subst_lift,subst_power]
  exact trans b (symm c)

theorem powered (F G m u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] law F G (multiplicationMatrix F G m) m u := by
  let A := multiplicationMatrix F G m
  have a : Γ ⊢[PRAAx] same (action F G m) (lift A m) m := symm (represented F G m hm hf hg)
  let S := check (Syn.shift F) (Syn.shift G) (Syn.shift A) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,check_eq,subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact initial _ _ _ _ hm
    · simp only [S,check_eq,subst_law,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hm,len,hf,a] using [subst_length,subst_rowShape,subst_same,subst_action,subst_lift]
      exact step _ _ _ _ _ hm len hf a ih
  ipra_elim all at u using [S,check_eq]

#print axioms powered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeAction
