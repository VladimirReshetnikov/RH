import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexProjection

/-! # Local lifts on the span of a regular kernel

The selected basis is a rectangular matrix, independent of the
prime. Its local row basis determines the coordinates of the lift.
The two tests left here concern the source lists and the lift. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDivision (reciprocal)
open RationalLocalInversion (scaleMat)
open RationalProjectedEnergy.Regular (Span)
open SpreadColumnBasis (listInputs scalarMoves scalarTest)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure LocalLift (n : ℕ) where
  C : PTm n
  Q : PTm n
  level : LevelMap n
  aug : Augmentation n

namespace LocalLift

variable (a : LocalLift (n+1)) (e : Span n)

def frame : LocalFrame (n+1) := ⟨e.readout, a.C, a.Q, a.level, a.aug⟩

def tests (I : Index n) (S q c Y X k f J z B b Z s : PTm n) :=
  let p := var 0
  let T := scalarMoves (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift z) (Syn.shift f) (Syn.shift B)
  let F := scalarTest p (Syn.shift S) (Syn.shift q) (Syn.shift c) a.C a.Q
    (Syn.shift k) (Syn.shift f) (Syn.shift z) (Syn.shift B)
  let V := scaleMat (reciprocal (Syn.shift b)) (Syn.shift Z) (Syn.shift e.target) (Syn.shift s)
  Fm.all (prime p ⟶
    listInputs p (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift Y) (Syn.shift X)
      a.C a.Q (Syn.shift k) (Syn.shift f) (Syn.shift J) (Syn.shift B) ⋏
    checks I.shift a.level a.aug p e.readout.F V F T (Syn.shift e.target) (Syn.shift s)
      (succ (Syn.shift z)) (Syn.shift f))

theorem uniform {I : Index n} {S q c Y X k f J z B b Z s : PTm n}
    (hq : Γ ⊢[PRAAx] le two e.q) (hp : Γ ⊢[PRAAx] le two e.p)
    (h : Γ ⊢[PRAAx] a.tests e I S q c Y X k f J z B b Z s) :
    Γ ⊢[PRAAx] (a.frame e).uniform I Span.actions S q c Y X k f J z B e.basis e.rows e.target
      e.N e.actionCode b Z s := by
  have read := e.every_prime hq hp
  unfold LocalFrame.uniform
  ipra_enter [hℓ]
  have lift := h.allOpen.wk.impE hℓ
  exact .andI lift.andE₁ (.andI (read.allOpen.wk.impE hℓ) lift.andE₂)

#print axioms uniform

end LocalLift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
