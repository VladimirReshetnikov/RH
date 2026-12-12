import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalConjugateBounds

/-! Specialize the finite conjugate test to the selected determinant.
The splitting data may vary with the prime. The polynomial being
split is fixed before the prime binder. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open Primes (prime)
open TerminalConjugateBounds (test price)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalDenominator (total)
open TerminalLocalPair (exception)
open TerminalLocalSource (exponent)

namespace TerminalConjugateSource

variable {n : ℕ} {Γ : List (Fm PTm n)}

def active (p F m P Q h k d C T K : PTm n) (e : ZT n) :=
  exception p F m P Q h k d e ⟶ coefficients p F m ⋏ test p e.pos e.neg C m T (succ K)

def row (a : ZB) (c : PTm 1) (p F m P Q h k d N C T K x : PTm n) :=
  (lt p N ⟶ active p F m P Q h k d C T K (exponent a c p x)) ⋏
  (le N p ⟶ active p F m P Q h k d C T K (ZT.ofNat zero))

theorem charge (p F m P Q h k d C T K : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (ok : Γ ⊢[PRAAx] active p F m P Q h k d C T K e) :
    Γ ⊢[PRAAx] TerminalIndexedFixed.active p F m P Q h k d C e := by
  unfold TerminalIndexedFixed.active
  ipra_enter [bad] with [hp,ok]
  have hit := ok.impE bad
  exact .andI hit.andE₁ (price _ _ _ _ _ _ _ hp (Common.one_le_succ _) hit.andE₂)

theorem at_prime (a : ZB) (c : PTm 1) (p F m P Q h k d N C T K x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ok : Γ ⊢[PRAAx] row a c p F m P Q h k d N C T K x) :
    Γ ⊢[PRAAx] TerminalIndexedFixed.row a c p F m P Q h k d N C x :=
  .andI (.impI (charge _ _ _ _ _ _ _ _ _ _ _ _ hp.wk (ok.andE₁.wk.impE Prf.hyp0)))
    (.impI (charge _ _ _ _ _ _ _ _ _ _ _ _ hp.wk (ok.andE₂.wk.impE Prf.hyp0)))

end TerminalConjugateSource

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

/-- T returns the list of m matrices of the charged conjugates
including any zero roots. K returns their common dimension minus one. -/
def conjugateChecks (r : PTm 1) (T K : PTm 2) : Fm PTm 1 :=
  let N := TerminalSourceCredit.count a.weights
  let x := Syn.shift (var 0 : PTm 1)
  .all (lt (var 0) (Syn.shift N+succ (total (Syn.shift a.F) (Syn.shift a.degree)
      (Syn.shift a.P) (Syn.shift a.Q) (Syn.shift a.h) (Syn.shift a.k) (Syn.shift a.d))) ⟶
    prime (var 0) ⟶ TerminalConjugateSource.row a.weights.rounded (two*r) (var 0)
      (Syn.shift a.F) (Syn.shift a.degree) (Syn.shift a.P) (Syn.shift a.Q) (Syn.shift a.h)
      (Syn.shift a.k) (Syn.shift a.d) (Syn.shift N) (Syn.shift a.localPolynomial)
      (inst2 T (var 0) x) (inst2 K (var 0) x) x)

theorem valuations_of_conjugates (r : PTm 1) (T K : PTm 2)
    (h : Γ ⊢[PRAAx] a.conjugateChecks r T K) : Γ ⊢[PRAAx] a.valuationChecks r := by
  unfold valuationChecks
  ipra_enter [hi,hp]
  exact TerminalConjugateSource.at_prime _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hp ((h.allOpen.wk.wk.impE hi).impE hp)

theorem indexed_of_conjugates (r : PTm 1) (T K : PTm 2)
    (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] a.conjugateChecks r T K) :
    Γ ⊢[PRAAx] a.indexedChecks r (a.singlePrograms r) :=
  a.indexed_of_valuations r hm (a.valuations_of_conjugates r T K h)

#print axioms indexed_of_conjugates

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
