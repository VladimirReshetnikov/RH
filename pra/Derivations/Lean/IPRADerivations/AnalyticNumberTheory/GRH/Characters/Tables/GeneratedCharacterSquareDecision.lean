import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedCharacterSquare
import IPRADerivations.Foundations.BoundedReflection

/-! Decide the two squared-character branches by scanning the actual q
source digits. When the square is nonprincipal, the same scan returns
a residue witnessing a digit above one. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedCharacterSquareDecision

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_cases ex_none ex_elim)
open GeneratedCharacterSquare (squareSourceDigit subst_squareSourceDigit)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def row : PTm 2 := monus (squareSourceDigit (fstT (var 1)) (sndT (var 1)) (var 0)) one
def witness (q o : PTm n) := wit row q (pairT q o)

/-- The square-source digits encode the principal character on every residue. -/
abbrev principalSquare (q o : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶ le (squareSourceDigit (Syn.shift q) (Syn.shift o) (var 0)) one)

private theorem row_at (q o i : PTm n) :
    Γ ⊢[PRAAx] inst2 row i (pairT q o) ≐ monus (squareSourceDigit q o i) one := by
  have read : inst2 row i (pairT q o) =
      monus (squareSourceDigit (fstT (pairT q o)) (sndT (pairT q o)) i) one := by
    simp [row,inst2,subst_squareSourceDigit]
  rw [read]
  have digit : Γ ⊢[PRAAx] squareSourceDigit (fstT (pairT q o)) (sndT (pairT q o)) i ≐ squareSourceDigit q o i := by
    ipra_congr (squareSourceDigit (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair q o,snd_pair q o,.eqRefl i] using [subst_squareSourceDigit]
  exact congrMonus digit (.eqRefl _)

/-- Every source square is either principal on all rows, or the
computed witness is an in-range residue with a nontrivial digit. -/
theorem square_cases (q o : PTm n) :
    Γ ⊢[PRAAx] principalSquare q o ⋎
      (lt (witness q o) q ⋏ lt one (squareSourceDigit q o (witness q o))) := by
  refine (ex_cases row q (pairT q o)).orE (.orI₁ ?_) (.orI₂ ?_)
  · let Δ := (exB row q (pairT q o) ≐ zero) :: Γ
    have no : Δ ⊢[PRAAx] exB row q (pairT q o) ≐ zero := Prf.hyp0
    have shift : Δ.map Fm.shift ⊢[PRAAx] exB row (Syn.shift q) (pairT (Syn.shift q) (Syn.shift o)) ≐ zero := by
      simpa [Fm.shift,Syn.shift] using no.shift
    refine .allI (.impI ?_)
    have bit := ex_none row (shift.wk (ψ := lt (var 0) (Syn.shift q))) Prf.hyp0
    exact (row_at (Syn.shift q) (Syn.shift o) (var 0)).eqSymm.eqTrans bit
  · let Δ := (exB row q (pairT q o) ≐ one) :: Γ
    let w := witness q o
    have found := ex_elim row (Prf.hyp0 : Δ ⊢[PRAAx] exB row q (pairT q o) ≐ one)
    refine .andI found.andE₁ ?_
    refine (lt_or_le one (squareSourceDigit q o w)).orE Prf.hyp0 ?_
    exact .botE _ (.impE found.andE₂.wk ((row_at q o w).eqTrans Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedCharacterSquareDecision
