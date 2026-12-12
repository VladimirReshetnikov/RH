import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedSolver
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedDirect

/-! Reduce the local tests to divisibility of two denominator products.
No relation, digit budget or local change of variables is an input.
Only the original monic algebra and charged determinant are used. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedComputed

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_one select_zero)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (rows shaped)
open TerminalIndexedDirect (programs read_digits)
open TerminalIndexedSingle (loss)
open TerminalIndexedSolver (solution solve)
open TerminalLocalDenominator (vector clean)
open TerminalLocalPair (element exception)
open TerminalLocalSource (exponent)
open Totatives (sg_lt sg_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The denominator of the field equation times the denominator of
the computed relation for the charged determinant. -/
def denominator (p F m X S : PTm n) (e : ZT n) :=
  vector F m * vector (solution p (rows F m) X m S e.pos e.neg) m

def active (p F m P Q h k d S : PTm n) (e : ZT n) :=
  exception p F m P Q h k d e ⟶ neg (dvd p (denominator p F m (element F m P Q h k d) S e))

def row (a : ZB) (c : PTm 1) (p F m P Q h k d N S x : PTm n) :=
  (lt p N ⟶ active p F m P Q h k d S (exponent a c p x)) ⋏
  (le N p ⟶ active p F m P Q h k d S (ZT.ofNat zero))

theorem test (p F m X S : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] neg (dvd p (denominator p F m X S e))) :
    Γ ⊢[PRAAx] TerminalIndexedSingle.test p F m X S (solution p (rows F m) X m S e.pos e.neg) e := by
  have den := TerminalLocalDenominator.split _ _ _ hp h
  exact .andI (clean _ _ _ hp den.andE₁) (.andI (clean _ _ _ hp den.andE₂)
    (solve _ _ _ _ _ _ _ hp (Foundations.MasterCertificate.sequence_length _ _ _) (shaped _ _)))

theorem probe (p F m P Q h k d S v : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (ok : Γ ⊢[PRAAx] active p F m P Q h k d S e)
    (eq : Γ ⊢[PRAAx] v ≐ loss p F m (element F m P Q h k d) S e) :
    Γ ⊢[PRAAx] TerminalLocalPrime.probe p F m P Q h k d S v e := by
  unfold TerminalLocalPrime.probe
  ipra_enter [bad] with [hp,hm,ok,eq]
  have solved := test p F m (element F m P Q h k d) S e hp (ok.impE bad)
  exact .orI₂ (TerminalIndexedSingle.index _ _ _ _ _ _ _ _ hp hm solved eq)

theorem at_prime (a : ZB) (c F m P Q h k d N S : PTm 1) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt m x))
    (ok : Γ ⊢[PRAAx] row a c p (scalarAt F x) (scalarAt m x) (scalarAt P x) (scalarAt Q x)
      (scalarAt h x) (scalarAt k x) (scalarAt d x) (scalarAt N x) (scalarAt S x) x) :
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

#print axioms test
#print axioms at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedComputed

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair.Data

open_ipra
open Primes (prime)
open TerminalLocalDenominator (total)
open TerminalWeightedWitness (read)

variable {Γ : List (Fm PTm 1)} (a : Data)

def denominatorChecks (r : PTm 1) : Fm PTm 1 :=
  let N := TerminalSourceCredit.count a.weights
  .all (lt (var 0) (Syn.shift N+succ (total (Syn.shift a.F) (Syn.shift a.degree)
      (Syn.shift a.P) (Syn.shift a.Q) (Syn.shift a.h) (Syn.shift a.k) (Syn.shift a.d))) ⟶
    prime (var 0) ⟶ TerminalIndexedComputed.row a.weights.rounded (two*r) (var 0)
      (Syn.shift a.F) (Syn.shift a.degree) (Syn.shift a.P) (Syn.shift a.Q) (Syn.shift a.h)
      (Syn.shift a.k) (Syn.shift a.d) (Syn.shift N) (Syn.shift a.power) (Syn.shift (var 0)))

theorem indexed_of_denominators (r : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] a.denominatorChecks r) :
    Γ ⊢[PRAAx] a.indexedChecks r (a.singlePrograms r) := by
  unfold indexedChecks TerminalIndexedSource.checks
  ipra_enter [hi,hp] with [hm]
  have hit := (h.allOpen.wk.wk.impE hi).impE hp
  refine .orI₁ (.orI₁ ?_)
  have convert := TerminalIndexedComputed.at_prime a.weights.rounded (two*r) a.F a.degree a.P a.Q
    a.h a.k a.d (TerminalSourceCredit.count a.weights) a.power (var 0) (Syn.shift (var 0 : PTm 1)) hp
  simp only [read] at convert
  exact convert hm hit

#print axioms indexed_of_denominators

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair.Data
