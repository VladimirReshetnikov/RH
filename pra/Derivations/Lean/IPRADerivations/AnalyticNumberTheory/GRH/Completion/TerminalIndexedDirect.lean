import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedSingle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedWitness

/-! The entire local program for a single determinant. One coefficient
list per active prime suffices. The digit loss is computed from the
original determinant and the signed charge, including its zero padding. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select subst_select select_one select_zero)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexedSingle (loss subst_loss test index)
open TerminalLocalDenominator (total)
open TerminalLocalPair (element exception)
open TerminalLocalSource (exponent)
open TerminalWeightedWitness (read)
open Totatives (sg_lt sg_le)

namespace TerminalIndexedDirect

variable {n : ℕ} {Γ : List (Fm PTm n)}

def choice (a : ZB) (c F m P Q h k d N S : PTm 1) (p x : PTm n) :=
  let f := scalarAt F x
  let j := scalarAt m x
  let X := element f j (scalarAt P x) (scalarAt Q x) (scalarAt h x) (scalarAt k x) (scalarAt d x)
  select (sg (monus (scalarAt N x) p)) (loss p f j X (scalarAt S x) (ZT.ofNat zero))
    (loss p f j X (scalarAt S x) (exponent a c p x))

def programs (a : ZB) (c F m P Q h k d N S : PTm 1) : TerminalIndexedSource.Programs :=
  ⟨⟨0,0,zero,zero,zero,choice a c F m P Q h k d N S (var 0) (var 1)⟩,
    zero,zero,zero,zero,zero,zero,zero,0⟩

private theorem subst_val {k : ℕ} (σ : Fin n → PTm k) (b : ZB) (p x : PTm n) :
    ZT.subst σ (b.val p x) = b.val (Syn.subst σ p) (Syn.subst σ x) := by
  simp only [ZB.val,ZT.subst,subst_inst2]

theorem read_digits (a : ZB) (c F m P Q h k d N S : PTm 1) (p x : PTm n) :
    inst2 (programs a c F m P Q h k d N S).columns.digits p x = choice a c F m P Q h k d N S p x := by
  change Syn.subst ![p,x] (choice a c F m P Q h k d N S (var 0) (var 1)) = _
  simp only [choice,exponent,subst_select,sg,PTm.subst_succ,PTm.subst_monus,subst_scalarAt,subst_loss,
    TerminalLocalPair.subst_element,ZT.subst_mul,ZT.subst_neg,ZT.subst_ofNat,subst_val,
    PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def active (p F m P Q h k d S C : PTm n) (e : ZT n) :=
  exception p F m P Q h k d e ⟶ test p F m (element F m P Q h k d) S C e

def row (a : ZB) (c : PTm 1) (C : PTm 2) (p F m P Q h k d N S x : PTm n) :=
  (lt p N ⟶ active p F m P Q h k d S (inst2 C p x) (exponent a c p x)) ⋏
  (le N p ⟶ active p F m P Q h k d S (inst2 C p x) (ZT.ofNat zero))

theorem at_prime (a : ZB) (c F m P Q h k d N S : PTm 1) (C : PTm 2) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt m x))
    (t : Γ ⊢[PRAAx] row a c C p (scalarAt F x) (scalarAt m x) (scalarAt P x) (scalarAt Q x)
      (scalarAt h x) (scalarAt k x) (scalarAt d x) (scalarAt N x) (scalarAt S x) x) :
    Γ ⊢[PRAAx] TerminalLocalSource.row a c p (scalarAt F x) (scalarAt m x) (scalarAt P x)
      (scalarAt Q x) (scalarAt h x) (scalarAt k x) (scalarAt d x) (scalarAt N x) (scalarAt S x)
      (inst2 (programs a c F m P Q h k d N S).columns.digits p x) x := by
  rw [read_digits]
  unfold TerminalLocalSource.row TerminalLocalPrime.probe
  refine .andI ?_ ?_
  · ipra_enter [early,bad] with [hp,hm,t]
    exact .orI₂ (index _ _ _ _ _ _ _ _ hp hm ((t.andE₁.impE early).impE bad)
      (select_one _ _ _ (sg_lt early)))
  · ipra_enter [late,bad] with [hp,hm,t]
    exact .orI₂ (index _ _ _ _ _ _ _ _ hp hm ((t.andE₂.impE late).impE bad)
      (select_zero _ _ _ (sg_le late)))

end TerminalIndexedDirect

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def singlePrograms (r : PTm 1) :=
  TerminalIndexedDirect.programs a.weights.rounded (two*r) a.F a.degree a.P a.Q a.h a.k a.d
    (TerminalSourceCredit.count a.weights) a.power

def singleRecurrences (r : PTm 1) (C : PTm 2) : Fm PTm 1 :=
  let N := TerminalSourceCredit.count a.weights
  .all (lt (var 0) (Syn.shift N+succ (total (Syn.shift a.F) (Syn.shift a.degree)
      (Syn.shift a.P) (Syn.shift a.Q) (Syn.shift a.h) (Syn.shift a.k) (Syn.shift a.d))) ⟶
    prime (var 0) ⟶ TerminalIndexedDirect.row a.weights.rounded (two*r) C (var 0)
      (Syn.shift a.F) (Syn.shift a.degree) (Syn.shift a.P) (Syn.shift a.Q) (Syn.shift a.h)
      (Syn.shift a.k) (Syn.shift a.d) (Syn.shift N) (Syn.shift a.power) (Syn.shift (var 0)))

theorem indexed_of_single (r : PTm 1) (C : PTm 2)
    (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] a.singleRecurrences r C) :
    Γ ⊢[PRAAx] a.indexedChecks r (a.singlePrograms r) := by
  unfold indexedChecks TerminalIndexedSource.checks
  ipra_enter [hi,hp] with [hm]
  have hit := (h.allOpen.wk.wk.impE hi).impE hp
  refine .orI₁ (.orI₁ ?_)
  have convert := TerminalIndexedDirect.at_prime (Γ := _) a.weights.rounded (two*r) a.F a.degree
    a.P a.Q a.h a.k a.d (TerminalSourceCredit.count a.weights) a.power C
    (var 0) (Syn.shift (var 0 : PTm 1)) hp
  simp only [read] at convert
  exact convert hm hit

#print axioms indexed_of_single

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
