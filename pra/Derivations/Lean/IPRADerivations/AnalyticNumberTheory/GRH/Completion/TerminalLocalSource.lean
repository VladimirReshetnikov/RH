import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalPrime

/-! Read the local conditions against the original rounded source
gain. Only primes in the source range and prime divisors of the
coefficient denominator need inspection. The support bound does
not use the determinant or the norm. -/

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
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainCopies (copies local_gain)
open TerminalGainTable (table padding subst_table)
open TerminalLocalDenominator (total subst_total)
open TerminalLocalPrime (rational subst_rational probe bound automatic divisor)

namespace TerminalLocalSource

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponent (a : ZB) (c : PTm 1) (p x : PTm n) :=
  -(ZT.ofNat (scalarAt c x)*a.val p x)

def row (a : ZB) (c : PTm 1) (p F m P Q h k d N S v x : PTm n) :=
  (lt p N ⟶ probe p F m P Q h k d S v (exponent a c p x)) ⋏
  (le N p ⟶ probe p F m P Q h k d S v (ZT.ofNat zero))

def checks (a : ZB) (c : PTm 1) (V : PTm 2) (F m P Q h k d N S x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N+succ (total (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d))) ⟶ prime (var 0) ⟶
    row a c (var 0) (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q) (Syn.shift h)
      (Syn.shift k) (Syn.shift d) (Syn.shift N) (Syn.shift S) (inst2 V (var 0) (Syn.shift x)) (Syn.shift x))

theorem outside_source (a : ZB) (c : PTm 1) (p F m P Q h k d N C S v x : PTm n)
    (hi : Γ ⊢[PRAAx] lt p C) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (outside : Γ ⊢[PRAAx] le N p)
    (tests : Γ ⊢[PRAAx] lt p (N+succ (total F m P Q h k d)) ⟶ prime p ⟶
      row a c p F m P Q h k d N S v x) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (rational F m P Q h k d)))
      (ZT.ofNat m*signedCap (table (copies a c) N C x) p) := by
  let e := signedCap (table (copies a c) N C x) p
  have pad := padding (copies a c) N C p x hi outside
  have same : Γ ⊢[PRAAx] ZT.eq e (ZT.ofNat zero) := by
    apply ZT.derive
    unfold e ZT.toZ
    rw [natEq pad.andE₁,natEq pad.andE₂]
    rfl
  have localTest : Γ ⊢[PRAAx] probe p F m P Q h k d S v (ZT.ofNat zero) := by
    ipra_by_cases hd : dvd p (total F m P Q h k d) with *
    · have small := divisor _ _ _ _ _ _ _ _ hp hd
      have short := le_trans ((succ_monus_succ _ _).eqTrans small) (le_add_left _ N)
      exact ((tests.impE short).impE hp).andE₂.impE outside
    · exact automatic _ _ _ _ _ _ _ _ _ _ _ hd (le_refl _)
  exact zle_congr rfl (by rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq same])
    (bound _ _ _ _ _ _ _ _ _ _ _ hp hm hn localTest)

theorem at_prime (a : ZB) (c : PTm 1) (p F m P Q h k d N C S v x : PTm n)
    (hi : Γ ⊢[PRAAx] lt p C) (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le N C)
    (hm : Γ ⊢[PRAAx] le one m) (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (tests : Γ ⊢[PRAAx] lt p (N+succ (total F m P Q h k d)) ⟶ prime p ⟶
      row a c p F m P Q h k d N S v x) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (rational F m P Q h k d)))
      (ZT.ofNat m*signedCap (table (copies a c) N C x) p) := by
  ipra_cases (lt_or_le p N) as [early,late] with [hi,hp,hN,hm,hn,tests]
  · have amount := local_gain a c N C p x early hN
    have test := ((tests.impE (le_trans early (le_add_right _ _))).impE hp).andE₁.impE early
    exact zle_congr rfl (by rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq amount,exponent])
      (bound _ _ _ _ _ _ _ _ _ _ _ hp hm hn test)
  · exact outside_source a c _ _ _ _ _ _ _ _ _ _ _ _ _ hi hp hm hn late tests

theorem signed (a : ZB) (c : PTm 1) (V : PTm 2) (F m P Q h k d N C S x : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (tests : Γ ⊢[PRAAx] checks a c V F m P Q h k d N S x) :
    Γ ⊢[PRAAx] signedBounds (table (copies a c) N C x) C (rational F m P Q h k d) S m := by
  unfold signedBounds
  ipra_enter [hi,hp] with [hN,hm,hn] using [subst_nonzero,subst_rational,subst_table]
  exact at_prime a c _ _ _ _ _ _ _ _ _ _ _ _ _ hi hp hN hm hn tests.allOpen.wk.wk

#print axioms signed

end TerminalLocalSource

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def sourceChecks (r : PTm 1) (V : PTm 2) :=
  TerminalLocalSource.checks a.weights.rounded (two*r) V a.F a.degree a.P a.Q a.h a.k a.d
    (TerminalSourceCredit.count a.weights) a.power (var 0)

theorem places_of_source (r : PTm 1) (b : ZT 1) (V : PTm 2)
    (guards : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).guards)
    (nz : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).nonzero)
    (checks : Γ ⊢[PRAAx] a.sourceChecks r V) :
    Γ ⊢[PRAAx] (a.model.norm.ceiling r b).places :=
  TerminalLocalSource.signed a.weights.rounded (two*r) V a.F a.degree a.P a.Q a.h a.k a.d
    (TerminalSourceCredit.count a.weights) (a.model.norm.ceiling r b).cutoff a.power (var 0)
    (le_add_left _ _) guards.andE₁ nz checks

#print axioms places_of_source

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
