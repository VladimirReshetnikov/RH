import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeGenerator

/-! Identify all matrix powers with the charged polynomial remainders
used by the first-dependence solver. The scale p^(a−b) occurs once
per step, including when either valuation is negative. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianScalarDiagonalDeterminant (subst_diagonal)
open Primes (prime)
open RationalGaussianEmbedding (embed_one scalarOne)
open RationalPrimeValuation (ratio)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedLattice (walk start subst_walk)
open TerminalIndexedMatrix (same lift mul compose trans symm subst_same subst_lift subst_mul)
open TerminalIndexedRelation (factor subst_factor term subst_term)
open TerminalLatticeMap (cells unit_matrix)
open TerminalLocalDirections (ratio_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generated (p F G X m a b : PTm n) := same (lift X m) (factor p F G m one a b) m
def agrees (p F G X m a b j : PTm n) :=
  same (lift (walk X (unit m) m j) m) (term p F G m one a b zero j) m

ipra_subst generated [subst_same,subst_lift,subst_factor]
ipra_subst agrees [subst_same,subst_lift,subst_walk,subst_unit,subst_term]

private def syntaxAgrees (p F G X m a b j : PTm n) :=
  cells (lift (walk X (unit m) m j) m) (term p F G m one a b zero j) m

private theorem syntax_agrees (p F G X m a b j : PTm n) :
    formula (syntaxAgrees p F G X m a b j) = agrees p F G X m a b j := rfl

private theorem start_at (p F G X m a b : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] agrees p F G X m a b zero := by
  have e := TerminalIndexedAction.start F G m scalarOne hm
  ipra_rw [embed_one] at e using [subst_same,subst_diagonal]
  unfold agrees term
  ipra_rw [start X (unit m) m,TerminalIndexedRatio.start p a b zero,ratio_one p,zero_mul one]
    using [subst_same,subst_lift,TerminalIndexedAction.subst_power]
  exact trans (unit_matrix _) (symm e)

private theorem step_at (p F G X m a b j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (h : Γ ⊢[PRAAx] agrees p F G X m a b j) :
    Γ ⊢[PRAAx] agrees p F G X m a b (succ j) := by
  have u := TerminalIndexedPowers.add F G m _ _ _ one (j*one) hm len hf
    (TerminalIndexedRatio.step p a b zero j hp)
  have e : Γ ⊢[PRAAx] one+j*one ≐ succ j*one := by ipra_ring
  unfold TerminalIndexedPowers.split at u
  ipra_rw [e] at u
  have t := trans (symm (next X (unit m) m j)) (compose hx h)
  exact trans t u

theorem all_agree (p F G X m a b j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] generated p F G X m a b) :
    Γ ⊢[PRAAx] agrees p F G X m a b j := by
  let S := syntaxAgrees (Syn.shift p) (Syn.shift F) (Syn.shift G) (Syn.shift X)
    (Syn.shift m) (Syn.shift a) (Syn.shift b) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,syntax_agrees,subst_agrees,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact start_at _ _ _ _ _ _ _ hm
    · simp only [S,syntax_agrees,subst_agrees,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,hm,len,hf,hx] using [Fermat.subst_prime,subst_length,subst_rowShape,subst_generated]
      exact step_at _ _ _ _ _ _ _ _ hp hm len hf hx ih
  simp only [S,syntax_agrees] at all
  ipra_elim all at j using [subst_agrees]

#print axioms all_agree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
