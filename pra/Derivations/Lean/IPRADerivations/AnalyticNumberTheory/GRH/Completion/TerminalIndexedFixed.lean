import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedUniform
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedDirect

/-! All finite places use one list of unscaled coefficients.
At an active p only the original field equation and the prices
v_p(c_j) + (m−j)e ≥ 0 for c_j ≠ 0 are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_one select_zero)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexedDirect (programs read_digits)
open TerminalIndexedHomogeneous (prices)
open TerminalIndexedSingle (loss)
open TerminalIndexedUniform (polynomial computed)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalDenominator (total)
open TerminalLocalPair (element exception)
open TerminalLocalSource (exponent)
open TerminalWeightedWitness (read)
open Totatives (sg_lt sg_le)

namespace TerminalIndexedFixed

variable {n : ℕ} {Γ : List (Fm PTm n)}

def active (p F m P Q h k d C : PTm n) (e : ZT n) :=
  exception p F m P Q h k d e ⟶ coefficients p F m ⋏ prices p e.pos e.neg C m

def row (a : ZB) (c : PTm 1) (p F m P Q h k d N C x : PTm n) :=
  (lt p N ⟶ active p F m P Q h k d C (exponent a c p x)) ⋏
  (le N p ⟶ active p F m P Q h k d C (ZT.ofNat zero))

theorem probe (p F m P Q h k d S v : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (ok : Γ ⊢[PRAAx] active p F m P Q h k d (polynomial F m (element F m P Q h k d) S) e)
    (eq : Γ ⊢[PRAAx] v ≐ loss p F m (element F m P Q h k d) S e) :
    Γ ⊢[PRAAx] TerminalLocalPrime.probe p F m P Q h k d S v e := by
  unfold TerminalLocalPrime.probe
  ipra_enter [bad] with [hp,hm,ok,eq]
  have h₁ := ok.impE bad
  have h₂ := computed p F m (element F m P Q h k d) S e hp h₁.andE₁ h₁.andE₂
  exact .orI₂ (TerminalIndexedSingle.index _ _ _ _ _ _ _ _ hp hm h₂ eq)

theorem at_prime (a : ZB) (c F m P Q h k d N S : PTm 1) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt m x))
    (ok : Γ ⊢[PRAAx] row a c p (scalarAt F x) (scalarAt m x) (scalarAt P x) (scalarAt Q x)
      (scalarAt h x) (scalarAt k x) (scalarAt d x) (scalarAt N x)
      (polynomial (scalarAt F x) (scalarAt m x) (element (scalarAt F x) (scalarAt m x)
        (scalarAt P x) (scalarAt Q x) (scalarAt h x) (scalarAt k x) (scalarAt d x)) (scalarAt S x)) x) :
    Γ ⊢[PRAAx] TerminalLocalSource.row a c p (scalarAt F x) (scalarAt m x) (scalarAt P x)
      (scalarAt Q x) (scalarAt h x) (scalarAt k x) (scalarAt d x) (scalarAt N x) (scalarAt S x)
      (inst2 (programs a c F m P Q h k d N S).columns.digits p x) x := by
  rw [read_digits]
  unfold TerminalLocalSource.row
  refine .andI ?_ ?_
  · ipra_enter [early] with [hp,hm,ok]
    exact probe _ _ _ _ _ _ _ _ _ _ _ hp hm (ok.andE₁.impE early) (select_one _ _ _ (sg_lt early))
  · ipra_enter [late] with [hp,hm,ok]
    exact probe _ _ _ _ _ _ _ _ _ _ _ hp hm (ok.andE₂.impE late) (select_zero _ _ _ (sg_le late))

end TerminalIndexedFixed

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def localPolynomial :=
  polynomial a.F a.degree (element a.F a.degree a.P a.Q a.h a.k a.d) a.power

def valuationChecks (r : PTm 1) : Fm PTm 1 :=
  let N := TerminalSourceCredit.count a.weights
  .all (lt (var 0) (Syn.shift N+succ (total (Syn.shift a.F) (Syn.shift a.degree)
      (Syn.shift a.P) (Syn.shift a.Q) (Syn.shift a.h) (Syn.shift a.k) (Syn.shift a.d))) ⟶
    prime (var 0) ⟶ TerminalIndexedFixed.row a.weights.rounded (two*r) (var 0)
      (Syn.shift a.F) (Syn.shift a.degree) (Syn.shift a.P) (Syn.shift a.Q) (Syn.shift a.h)
      (Syn.shift a.k) (Syn.shift a.d) (Syn.shift N) (Syn.shift a.localPolynomial) (Syn.shift (var 0)))

theorem columns_of_valuations (r : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] a.valuationChecks r) :
    Γ ⊢[PRAAx] a.columnChecks r (a.singlePrograms r).columns := by
  unfold columnChecks TerminalWeightedSource.checks
  ipra_enter [hi,hp] with [hm]
  have hit := (h.allOpen.wk.wk.impE hi).impE hp
  refine .orI₁ ?_
  have convert := TerminalIndexedFixed.at_prime a.weights.rounded (two*r) a.F a.degree a.P a.Q
    a.h a.k a.d (TerminalSourceCredit.count a.weights) a.power (var 0) (Syn.shift (var 0 : PTm 1)) hp
  simp only [read] at convert
  simp only [localPolynomial,Syn.shift,TerminalIndexedUniform.subst_polynomial,TerminalLocalPair.subst_element] at hit
  exact convert hm hit

theorem indexed_of_valuations (r : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] a.valuationChecks r) :
    Γ ⊢[PRAAx] a.indexedChecks r (a.singlePrograms r) := by
  have cols := a.columns_of_valuations r hm h
  unfold indexedChecks TerminalIndexedSource.checks
  ipra_enter [hi,hp]
  exact .orI₁ ((cols.allOpen.wk.wk.impE hi).impE hp)

#print axioms columns_of_valuations
#print axioms indexed_of_valuations

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
