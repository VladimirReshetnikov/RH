import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedPrograms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedWitness

/-! Use the two computed orbit budgets as programs for the indexed
determinant tests. A prime may still use the column branch instead
of the two-factor relation. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexedPrograms (Input programs tests early late)
open TerminalLocalDenominator (total)
open TerminalLocalPair (element)
open TerminalLocalSource (exponent)
open TerminalWeightedWitness (read)

namespace TerminalIndexedChecks

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (z : Input) (a : ZB) (c F m S N : PTm 1) (p r P Q h k d x : PTm n) :=
  let f := scalarAt F x
  let j := scalarAt m x
  let t := scalarAt S x
  let T := scalarAt N x
  let X := element f j P Q h k d
  TerminalWeightedSource.row z.columns a c p r f j P Q h k d T t x ⋎
    (lt p T ⋏ tests z p f j X t x (exponent a c p x)) ⋎
    (le T p ⋏ tests z p f j X t x (ZT.ofNat zero))

theorem checked (z : Input) (a : ZB) (c F m S N : PTm 1) (p r P Q h k d x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt m x))
    (test : Γ ⊢[PRAAx] row z a c F m S N p r P Q h k d x) :
    Γ ⊢[PRAAx] TerminalIndexedSource.row (programs z a c F m S N) a c p r (scalarAt F x)
      (scalarAt m x) P Q h k d (scalarAt N x) (scalarAt S x) x := by
  ipra_cases test as [columns,pair] with [hp,hm]
  · exact .orI₁ columns
  ipra_cases pair as [inside,outside] with [hp,hm]
  · exact .orI₂ (.orI₁ (.andI inside.andE₁
      (early z a c F m S N p _ x hp hm inside.andE₁ inside.andE₂)))
  · exact .orI₂ (.orI₂ (.andI outside.andE₁
      (late z a c F m S N p _ x hp hm outside.andE₁ outside.andE₂)))

end TerminalIndexedChecks

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def indexedPrograms (r : PTm 1) (z : Input) :=
  programs z a.weights.rounded (two*r) a.F a.degree a.power (TerminalSourceCredit.count a.weights)

def indexRecurrences (r : PTm 1) (z : Input) : Fm PTm 1 :=
  let N := TerminalSourceCredit.count a.weights
  .all (lt (var 0) (Syn.shift N+succ (total (Syn.shift a.F) (Syn.shift a.degree)
      (Syn.shift a.P) (Syn.shift a.Q) (Syn.shift a.h) (Syn.shift a.k) (Syn.shift a.d))) ⟶
    prime (var 0) ⟶ TerminalIndexedChecks.row z a.weights.rounded (two*r) a.F a.degree a.power N
      (var 0) (Syn.shift r) (Syn.shift a.P) (Syn.shift a.Q) (Syn.shift a.h) (Syn.shift a.k)
      (Syn.shift a.d) (Syn.shift (var 0)))

private theorem degree_at {Δ : List (Fm PTm 2)} (m : PTm 1)
    (h : Δ ⊢[PRAAx] le one (Syn.shift m)) :
    Δ ⊢[PRAAx] le one (scalarAt m (Syn.shift (var 0 : PTm 1))) := by
  rw [read]
  exact h

theorem indexed_of_recurrences (r : PTm 1) (z : Input)
    (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] a.indexRecurrences r z) :
    Γ ⊢[PRAAx] a.indexedChecks r (a.indexedPrograms r z) := by
  unfold indexedChecks TerminalIndexedSource.checks
  ipra_enter [hi,hp] with [hm]
  have row := (h.allOpen.wk.wk.impE hi).impE hp
  have result := TerminalIndexedChecks.checked z a.weights.rounded (two*r) a.F a.degree a.power
    (TerminalSourceCredit.count a.weights) (var 0) _ _ _ _ _ _ (Syn.shift (var 0 : PTm 1))
    hp (degree_at a.degree hm) row
  simp only [read] at result
  exact result

#print axioms indexed_of_recurrences

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
