import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedChange

/-! Supply finite places for the selected determinant by per-column
tests. Each prime may instead use changed columns and a cleared norm
identity, or either of the original power-basis certificates. The
inspection horizon depends only on the source and input tables. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalPrimeProductHeight (signedCap signedBounds)
open RationalPrimeValuation (nonzero subst_nonzero value)
open TerminalGainCopies (copies local_gain)
open TerminalGainTable (table padding subst_table)
open TerminalLocalDenominator (total)
open TerminalLocalPrime (rational subst_rational)
open TerminalLocalSource (exponent)

namespace TerminalWeightedSource

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each program reads a prime and the common input. -/
structure Programs where
  shift : ZB
  index : ZB
  left : PTm 2
  right : PTm 2
  quotient : PTm 2
  digits : PTm 2

def columns (z : Programs) (p r F m P Q h k d S x : PTm n) (e : ZT n) :=
  TerminalWeightedPrice.test p r F m P Q h k d S (z.shift.val p x) e ⋎
  TerminalWeightedChange.test p r F m (inst2 z.left p x) (inst2 z.right p x) h k d S
    (rational F m P Q h k d) (inst2 z.quotient p x) (z.shift.val p x) (z.index.val p x) e

def row (z : Programs) (a : ZB) (c : PTm 1) (p r F m P Q h k d N S x : PTm n) :=
  TerminalLocalSource.row a c p F m P Q h k d N S (inst2 z.digits p x) x ⋎
  ((lt p N ⟶ columns z p r F m P Q h k d S x (exponent a c p x)) ⋏
   (le N p ⟶ columns z p r F m P Q h k d S x (ZT.ofNat zero)))

def checks (z : Programs) (a : ZB) (c : PTm 1) (r F m P Q h k d N S x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N+succ (total (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d))) ⟶ prime (var 0) ⟶
    row z a c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q)
      (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift N) (Syn.shift S) (Syn.shift x))

theorem bound (z : Programs) (p r F m P Q h k d S x : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (cert : Γ ⊢[PRAAx] columns z p r F m P Q h k d S x e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (rational F m P Q h k d))) (ZT.ofNat m*e) := by
  ipra_cases cert as [direct,changed] with [hp,hm,hr,hn]
  · exact TerminalWeightedPrice.bound _ _ _ _ _ _ _ _ _ _ _ _ hp hm hr hn direct
  · exact TerminalWeightedChange.bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm hr hn changed

private theorem padding_eq (a : ZB) (c : PTm 1) (N C p x : PTm n)
    (hi : Γ ⊢[PRAAx] lt p C) (late : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] ZT.eq (signedCap (table (copies a c) N C x) p) (ZT.ofNat zero) := by
  have pad := padding (copies a c) N C p x hi late
  apply ZT.derive
  unfold ZT.toZ
  rw [natEq pad.andE₁,natEq pad.andE₂]
  rfl

theorem at_prime (z : Programs) (a : ZB) (c : PTm 1) (p r F m P Q h k d N C S x : PTm n)
    (hi : Γ ⊢[PRAAx] lt p C) (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le N C)
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (tests : Γ ⊢[PRAAx] lt p (N+succ (total F m P Q h k d)) ⟶ prime p ⟶
      row z a c p r F m P Q h k d N S x) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (rational F m P Q h k d)))
      (ZT.ofNat m*signedCap (table (copies a c) N C x) p) := by
  ipra_by_cases hs : lt p (N+succ (total F m P Q h k d)) with *
  · ipra_cases ((tests.impE hs).impE hp) as [basis,weighted] with [hi,hp,hN,hm,hr,hn]
    · exact TerminalLocalSource.at_prime a c _ _ _ _ _ _ _ _ _ _ _ (inst2 z.digits p x) _
        hi hp hN hm hn (.impI (.impI basis.wk.wk))
    ipra_cases (lt_or_le p N) as [early,late] with [hi,hp,hN,hm,hr,hn,weighted]
    · have amount := local_gain a c N C p x early hN
      exact zle_congr rfl (by rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq amount,exponent])
        (bound z _ _ _ _ _ _ _ _ _ _ _ _ hp hm hr hn (weighted.andE₁.impE early))
    · have same := padding_eq a c N C p x hi late
      exact zle_congr rfl (by rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq same])
        (bound z _ _ _ _ _ _ _ _ _ _ _ _ hp hm hr hn (weighted.andE₂.impE late))
  · exact TerminalLocalSource.at_prime a c p F m P Q h k d N C S zero x hi hp hN hm hn
      (.impI (.botE _ (hs.wk.impE Prf.hyp0)))

theorem signed (z : Programs) (a : ZB) (c : PTm 1) (r F m P Q h k d N C S x : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (tests : Γ ⊢[PRAAx] checks z a c r F m P Q h k d N S x) :
    Γ ⊢[PRAAx] signedBounds (table (copies a c) N C x) C (rational F m P Q h k d) S m := by
  unfold signedBounds
  ipra_enter [hi,hp] with [hN,hm,hr,hn] using [subst_nonzero,subst_rational,subst_table]
  exact at_prime z a c _ _ _ _ _ _ _ _ _ _ _ _ _ hi hp hN hm hr hn tests.allOpen.wk.wk

#print axioms signed

end TerminalWeightedSource

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def columnChecks (r : PTm 1) (z : TerminalWeightedSource.Programs) :=
  TerminalWeightedSource.checks z a.weights.rounded (two*r) r a.F a.degree a.P a.Q a.h a.k a.d
    (TerminalSourceCredit.count a.weights) a.power (var 0)

theorem places_of_columns (r : PTm 1) (b : ZT 1) (z : TerminalWeightedSource.Programs)
    (guards : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).guards)
    (hr : Γ ⊢[PRAAx] le r a.k)
    (nz : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).nonzero)
    (checks : Γ ⊢[PRAAx] a.columnChecks r z) :
    Γ ⊢[PRAAx] (a.model.norm.ceiling r b).places :=
  TerminalWeightedSource.signed z a.weights.rounded (two*r) r a.F a.degree a.P a.Q a.h a.k a.d
    (TerminalSourceCredit.count a.weights) (a.model.norm.ceiling r b).cutoff a.power (var 0)
    (le_add_left _ _) guards.andE₁ hr nz checks

#print axioms places_of_columns

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
