import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedDefault

/-! A coefficient-only version of the local obligations at outer
power one. The scalar Z and its clearing factor C are fixed across
the primes. Only the changed columns, their determinant D and the
quotient U may depend on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLocalDenominator (total)
open TerminalLocalPair (element)
open TerminalWeightedClearing (identities)
open TerminalWeightedDefault (programs inputs direct changed)
open TerminalWeightedSource (row)

namespace TerminalWeightedWitness

structure Tables where
  Z : PTm 1
  C : PTm 1
  L : PTm 2
  R : PTm 2
  D : PTm 2
  U : PTm 2

variable {n : ℕ} {Γ : List (Fm PTm n)}

def active (w : Tables) (a : ZB) (r F m : PTm 1) (p P Q h k d x : PTm n) :=
  let f := scalarAt F x
  let j := scalarAt m x
  let t := scalarAt r x
  let L := inst2 w.L p x
  let R := inst2 w.R p x
  inputs a p t f j P Q h k d x ⋎
    (inputs a p t f j L R h k d x ⋏
     identities p f j (element f j P Q h k d) (element f j L R h k d)
       (scalarAt w.Z x) (scalarAt w.C x) (inst2 w.D p x) (inst2 w.U p x))

def test (w : Tables) (a : ZB) (r F m : PTm 1) (p P Q h k d N x : PTm n) :=
  (lt p N ⟶ active w a r F m p P Q h k d x) ⋏
  (le N p ⟶ neg (dvd p (total (scalarAt F x) (scalarAt m x) P Q h k d)))

theorem at_prime (w : Tables) (a : ZB) (r F m : PTm 1) (p P Q h k d N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt m x))
    (a₀ : Γ ⊢[PRAAx] test w a r F m p P Q h k d N x) :
    Γ ⊢[PRAAx] row (programs a F m w.L w.R w.U zero) a (two*r) p (scalarAt r x)
      (scalarAt F x) (scalarAt m x) P Q h k d N one x := by
  ipra_cases (lt_or_le p N) as [early,late] with [hp,hm,a₀]
  · refine .orI₂ (.andI ?_ (.impI (le_lt_absurd _ Prf.hyp0 early.wk)))
    ipra_cases (a₀.andE₁.impE early) as [first,second] with [hp,hm]
    · exact .impI (direct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp.wk first.wk)
    · exact .impI (changed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp.wk hm.wk
        second.andE₁.wk second.andE₂.wk)
  · exact .orI₁ (.andI (.impI (le_lt_absurd _ late.wk Prf.hyp0)) (.impI
      (TerminalLocalPrime.automatic _ _ _ _ _ _ _ _ _ _ _ (a₀.andE₂.impE late).wk (le_refl _))))

theorem read (F : PTm 1) : scalarAt F (Syn.shift (var 0 : PTm 1)) = Syn.shift F := by
  unfold scalarAt Syn.shift
  congr 1
  funext i
  fin_cases i
  rfl

end TerminalWeightedWitness

namespace TerminalCrossPair.Data

open TerminalWeightedWitness (Tables test at_prime read)

variable {Γ : List (Fm PTm 1)} (a : Data)

def witnesses (r : PTm 1) (w : Tables) : Fm PTm 1 :=
  let N := TerminalSourceCredit.count a.weights
  .all (lt (var 0) (Syn.shift N+succ (Syn.shift a.badDenominator)) ⟶ prime (var 0) ⟶
    test w a.weights.rounded r a.F a.degree (var 0) (Syn.shift a.P) (Syn.shift a.Q)
      (Syn.shift a.h) (Syn.shift a.k) (Syn.shift a.d) (Syn.shift N) (Syn.shift (var 0)))

private theorem degree_at {Δ : List (Fm PTm 2)} (m : PTm 1)
    (h : Δ ⊢[PRAAx] le one (Syn.shift m)) :
    Δ ⊢[PRAAx] le one (scalarAt m (Syn.shift (var 0 : PTm 1))) := by
  rw [read]
  exact h

theorem columns_of_witnesses (r : PTm 1) (w : Tables) (power : a.power = one)
    (hm : Γ ⊢[PRAAx] le one a.degree) (a₀ : Γ ⊢[PRAAx] a.witnesses r w) :
    Γ ⊢[PRAAx] a.columnChecks r (programs a.weights.rounded a.F a.degree w.L w.R w.U zero) := by
  unfold columnChecks
  rw [power]
  unfold TerminalWeightedSource.checks
  ipra_enter [hi,hp] with [hm]
  have gate := a₀.allOpen
  simp only [badDenominator,Syn.shift,TerminalLocalDenominator.subst_total] at gate hi
  have hit := (gate.wk.wk.impE hi).impE hp
  have result := at_prime w a.weights.rounded r a.F a.degree (var 0)
    _ _ _ _ _ _ (Syn.shift (var 0 : PTm 1)) hp (degree_at a.degree hm) hit
  simp only [read] at result
  exact result

#print axioms columns_of_witnesses

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
