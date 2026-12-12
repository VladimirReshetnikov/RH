import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexScalarImage

/-! The left and right auxiliary blocks can contribute different
scalars. Their powers multiply to the power of the paired gamma
in the same quotient, including when there are no auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open TerminalIndexedAction (action power subst_action subst_power advance)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (same mul lift trans symm refl compose subst_same subst_mul)
open TerminalLatticeMap (cells)
open TerminalLocalRemainder (iterate)
open private shuffle from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSplit

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paired (F G U V m : PTm n) :=
  same (action F G m) (mul (action F U m) (action F V m) m) m

ipra_subst paired [subst_same,subst_mul,subst_action]

private def powersCheck (F G U V m j : PTm n) :=
  cells (power F G m scalarOne j) (mul (power F U m scalarOne j) (power F V m scalarOne j) m) m

private theorem powers_eq (F G U V m j : PTm n) :
    formula (powersCheck F G U V m j) = same (power F G m scalarOne j)
      (mul (power F U m scalarOne j) (power F V m scalarOne j) m) m := rfl

private theorem initial_power (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (power F G m scalarOne zero) (lift (unit m) m) m := by
  unfold power
  ipra_rw [TerminalLocalRemainder.start F G m scalarOne] using [subst_same,subst_action]
  exact TerminalLatticeNeutral.constant_one F m hm

private theorem paired_step (F G U V m j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] paired F G U V m)
    (ih : Γ ⊢[PRAAx] same (power F G m scalarOne j)
      (mul (power F U m scalarOne j) (power F V m scalarOne j) m) m) :
    Γ ⊢[PRAAx] same (power F G m scalarOne (succ j))
      (mul (power F U m scalarOne (succ j)) (power F V m scalarOne (succ j)) m) m := by
  unfold paired at hg
  have e := trans (advance F G m scalarOne j hm len hf) (compose ih hg)
  have s := shuffle (power F U m scalarOne j) (power F V m scalarOne j) (action F U m) (action F V m) m
    (commute (Γ := Γ) F (iterate F V m scalarOne j) U m)
  have t := compose (advance F U m scalarOne j hm len hf) (advance F V m scalarOne j hm len hf)
  exact trans (trans e s) (symm t)

theorem auxiliary (F G U V m u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] paired F G U V m) :
    Γ ⊢[PRAAx] same (power F G m scalarOne u)
      (mul (power F U m scalarOne u) (power F V m scalarOne u) m) m := by
  let S := powersCheck (Syn.shift F) (Syn.shift G) (Syn.shift U) (Syn.shift V) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,powers_eq,subst_same,subst_mul,subst_power,subst_scalarOne,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      have e := compose (initial_power F U m hm) (initial_power F V m hm)
      exact trans (initial_power F G m hm) (symm (trans e (TerminalLatticeNeutral.right (unit m) m)))
    · simp only [S,powers_eq,subst_same,subst_mul,subst_power,subst_scalarOne,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hm,len,hf,hg] using [subst_length,subst_rowShape,subst_paired]
      exact paired_step _ _ _ _ _ _ hm len hf hg ih
  ipra_elim all at u using [S,powers_eq,subst_same,subst_mul,subst_power,subst_scalarOne]

#print axioms auxiliary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
