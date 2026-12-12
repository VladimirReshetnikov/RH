import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexStackIdentity

/-! Fold the leading principal determinants, starting at the selected
minor. Only a single auxiliary scalar is charged at each extension.
The induction formula tests the entries of the field actions. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open TerminalCrossScalar (rows shaped ready subst_rows)
open TerminalIndexedAction (action power)
open TerminalIndexedMatrix (same mul trans symm refl compose assoc)
open TerminalLatticeMap (cells)
open TerminalLocalRemainder (iterate subst_iterate)
open private initial_power from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexAuxiliary

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leading (F m A k d j : PTm n) := TerminalCrossScalar.scalar F m A (k+j) d
ipra_subst leading [TerminalLocalPair.subst_scalar]

def chain (F m A k d U u : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift u) ⟶
  paired (rows (Syn.shift F) (Syn.shift m))
    (leading (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift k) (Syn.shift d) (succ (var 0)))
    (leading (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift k) (Syn.shift d) (var 0))
    (Syn.shift U) (Syn.shift m))

ipra_subst chain [subst_paired,subst_leading,subst_rows,Syn.subst_shift,Syn.shift_subst]

private def progress (F m A k d U u j : PTm n) :=
  le j u ⟶ paired (rows F m) (leading F m A k d j) (TerminalCrossScalar.scalar F m A k d)
    (iterate (rows F m) U m scalarOne j) m

ipra_subst progress [subst_paired,subst_leading,subst_rows,TerminalLocalPair.subst_scalar,
  subst_iterate,subst_scalarOne]

private def check (F m A k d U u j : PTm n) : BFm n :=
  let P := rows F m
  .imp (.le j u) (cells (action P (leading F m A k d j) m)
    (mul (action P (TerminalCrossScalar.scalar F m A k d) m) (power P U m scalarOne j) m) m)

private theorem check_eq (F m A k d U u j : PTm n) :
    formula (check F m A k d U u j) = progress F m A k d U u j := rfl

private theorem initial (F m A k d U u : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] progress F m A k d U u zero := by
  let D := TerminalCrossScalar.scalar F m A k d
  have h := TerminalInverseColumn.represented (rows F m) D m hm (shaped F m) (ready F m A k d hm).andE₂.andE₂
  have e := compose (symm h) (initial_power (rows F m) U m hm)
  have f := trans e (TerminalLatticeNeutral.right _ m)
  have t := symm (trans f h)
  unfold progress leading
  ipra_rw [add_zero k] using [subst_paired,TerminalLocalPair.subst_scalar]
  exact .impI t.wk

private theorem extend (F m X Y D U j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (ih : Γ ⊢[PRAAx] paired (rows F m) X D (iterate (rows F m) U m scalarOne j) m)
    (e : Γ ⊢[PRAAx] paired (rows F m) Y X U m) :
    Γ ⊢[PRAAx] paired (rows F m) Y D (iterate (rows F m) U m scalarOne (succ j)) m := by
  let P := rows F m
  unfold paired at ih e ⊢
  have a := trans e (compose ih (refl (action P U m) m))
  have b := trans a (assoc (action P D m) (power P U m scalarOne j) (action P U m) m)
  have c := TerminalIndexedAction.advance P U m scalarOne j hm (sequence_length _ _ _) (shaped _ _)
  have t := compose (refl (Γ := Γ) (action P D m) m) (symm c)
  exact trans b t

private theorem chain_step (F m A k d U u j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] chain F m A k d U u)
    (ih : Γ ⊢[PRAAx] progress F m A k d U u j) :
    Γ ⊢[PRAAx] progress F m A k d U u (succ j) := by
  unfold progress
  ipra_enter [hj] with [hm,h,ih]
  have p := ih.impE (le_trans (le_succ_self _) hj)
  ipra_specialize h at j as e with [hj] using [chain,subst_paired,subst_leading,subst_rows]
  exact extend _ _ _ _ _ _ _ hm p e

theorem extend_chain (F m A k d U u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] chain F m A k d U u) :
    Γ ⊢[PRAAx] paired (rows F m) (leading F m A k d u) (TerminalCrossScalar.scalar F m A k d)
      (iterate (rows F m) U m scalarOne u) m := by
  let S := check (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift k) (Syn.shift d)
    (Syn.shift U) (Syn.shift u) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,check_eq,subst_progress,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact initial _ _ _ _ _ _ _ hm
    · simp only [S,check_eq,subst_progress,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hm,h] using [subst_chain,subst_progress]
      exact chain_step _ _ _ _ _ _ _ _ hm h ih
  have out : Γ ⊢[PRAAx] progress F m A k d U u u := by ipra_elim all at u using [S,check_eq,subst_progress]
  exact out.impE (le_refl _)

#print axioms extend_chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
