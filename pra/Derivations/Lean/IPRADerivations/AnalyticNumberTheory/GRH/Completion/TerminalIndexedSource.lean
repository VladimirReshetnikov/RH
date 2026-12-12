import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedPrice

/-! At each prime either use the column certificates or test two
local factors independently. Their signed allowances sum to the
same original source charge, also on the zero-padded range. -/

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
open TerminalLocalDenominator (total)
open TerminalLocalPair (element)
open TerminalLocalPrime (rational subst_rational)
open TerminalLocalSource (exponent)

namespace TerminalIndexedSource

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Z and C are fixed globally. Y, U, D, the two digit losses and
the signed portion assigned to U are programs of the prime and input. -/
structure Programs where
  columns : TerminalWeightedSource.Programs
  Z : PTm 1
  C : PTm 1
  Y : PTm 2
  U : PTm 2
  D : PTm 2
  leftDigits : PTm 2
  rightDigits : PTm 2
  share : ZB

def factors (z : Programs) (p F m X S x : PTm n) (e : ZT n) :=
  let b := z.share.val p x
  TerminalLocalCoefficient.coefficients p F m ⋏
  TerminalIndexedPrice.relations F m X (inst2 z.Y p x) (inst2 z.U p x)
    (scalarAt z.Z x) (scalarAt z.C x) (inst2 z.D p x) ⋏
  TerminalIndexedPrice.digits p F m (inst2 z.Y p x) S (inst2 z.leftDigits p x) (e-b) ⋏
  TerminalIndexedPrice.digits p F m (inst2 z.U p x) S (inst2 z.rightDigits p x) b

def row (z : Programs) (a : ZB) (c : PTm 1) (p r F m P Q h k d N S x : PTm n) :=
  let X := element F m P Q h k d
  TerminalWeightedSource.row z.columns a c p r F m P Q h k d N S x ⋎
  (lt p N ⋏ factors z p F m X S x (exponent a c p x)) ⋎
  (le N p ⋏ factors z p F m X S x (ZT.ofNat zero))

def checks (z : Programs) (a : ZB) (c : PTm 1) (r F m P Q h k d N S x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N+succ (total (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d))) ⟶ prime (var 0) ⟶
    row z a c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q)
      (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift N) (Syn.shift S) (Syn.shift x))

theorem price (z : Programs) (p F m X S x : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (RationalMonicScalarNorm.norm (TerminalCrossScalar.rows F m) X m))
    (h : Γ ⊢[PRAAx] factors z p F m X S x e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (RationalMonicScalarNorm.norm (TerminalCrossScalar.rows F m) X m)))
      (ZT.ofNat m*e) := by
  unfold factors at h
  ipra_rcases h as ⟨f,rel,left,right⟩
  exact TerminalIndexedPrice.bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm hn
    (.andI f (.andI rel (.andI left (.andI right (by ipra_zle sl (le_refl p))))))

theorem at_prime (z : Programs) (a : ZB) (c : PTm 1) (p r F m P Q h k d N C S x : PTm n)
    (hi : Γ ⊢[PRAAx] lt p C) (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le N C)
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (tests : Γ ⊢[PRAAx] lt p (N+succ (total F m P Q h k d)) ⟶ prime p ⟶
      row z a c p r F m P Q h k d N S x) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (rational F m P Q h k d)))
      (ZT.ofNat m*signedCap (table (copies a c) N C x) p) := by
  ipra_by_cases hs : lt p (N+succ (total F m P Q h k d)) with *
  · ipra_cases ((tests.impE hs).impE hp) as [columns,pair] with [hi,hp,hN,hm,hr,hn]
    · exact TerminalWeightedSource.at_prime z.columns a c p r F m P Q h k d N C S x
        hi hp hN hm hr hn (.impI (.impI columns.wk.wk))
    ipra_cases pair as [early,late] with [hi,hp,hN,hm,hn]
    · have gain := local_gain a c N C p x early.andE₁ hN
      exact zle_congr rfl (by rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq gain,exponent])
        (price z _ _ _ _ _ _ _ hp hm hn early.andE₂)
    · have pad := padding (copies a c) N C p x hi late.andE₁
      refine zle_congr rfl ?_ (price z _ _ _ _ _ _ _ hp hm hn late.andE₂)
      rw [ZT.toZ_mul,ZT.toZ_mul]
      unfold ZT.toZ
      rw [natEq pad.andE₁,natEq pad.andE₂]
      rfl
  · exact TerminalWeightedSource.at_prime z.columns a c p r F m P Q h k d N C S x
      hi hp hN hm hr hn (.impI (.botE _ (hs.wk.impE Prf.hyp0)))

theorem signed (z : Programs) (a : ZB) (c : PTm 1) (r F m P Q h k d N C S x : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (tests : Γ ⊢[PRAAx] checks z a c r F m P Q h k d N S x) :
    Γ ⊢[PRAAx] signedBounds (table (copies a c) N C x) C (rational F m P Q h k d) S m := by
  unfold signedBounds
  ipra_enter [hi,hp] with [hN,hm,hr,hn] using [subst_nonzero,subst_rational,subst_table]
  exact at_prime z a c _ _ _ _ _ _ _ _ _ _ _ _ _ hi hp hN hm hr hn tests.allOpen.wk.wk

#print axioms signed

end TerminalIndexedSource

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def indexedChecks (r : PTm 1) (z : TerminalIndexedSource.Programs) :=
  TerminalIndexedSource.checks z a.weights.rounded (two*r) r a.F a.degree a.P a.Q a.h a.k a.d
    (TerminalSourceCredit.count a.weights) a.power (var 0)

theorem places_of_indexed (r : PTm 1) (b : ZT 1) (z : TerminalIndexedSource.Programs)
    (guards : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).guards)
    (hr : Γ ⊢[PRAAx] le r a.k)
    (nz : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).nonzero)
    (checks : Γ ⊢[PRAAx] a.indexedChecks r z) :
    Γ ⊢[PRAAx] (a.model.norm.ceiling r b).places :=
  TerminalIndexedSource.signed z a.weights.rounded (two*r) r a.F a.degree a.P a.Q a.h a.k a.d
    (TerminalSourceCredit.count a.weights) (a.model.norm.ceiling r b).cutoff a.power (var 0)
    (le_add_left _ _) guards.andE₁ hr nz checks

#print axioms places_of_indexed

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
