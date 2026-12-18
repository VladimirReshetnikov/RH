import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainCharges
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDifference
import IPRADerivations.Foundations.SignedWeightedColumns

/-! # Signed prime tables for the quotient of two chains

The two volume factorizations and the parameters selecting their entries
can vary with the prime. The compensating multiplier is fixed before the
prime is introduced. Every factor is compared at its own row of the
table, and the scalar comparison is counted once per dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalDeterminantProduct (localBounds)
open GRH.TerminalEmbeddingSource (fees fees_at)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_variable)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalChainVolume (volume multiplier subst_multiplier signed_cap)
open RationalDivision (divide)
open RationalPrimeValuation (nonzero value subst_nonzero)
open RationalProductValues (regular subst_regular charges)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct

structure Chain where
  A : PTm 2
  D : PTm 2
  key : PTm 2
  c : PTm 2
  Z : PTm 2

structure Correction where
  h : PTm 2
  base : PTm 1
  u : PTm 1

def Correction.q (d : Correction) (v m : PTm 1) := multiplier d.h d.base v m d.u

def Chain.reads (X : Chain) (v m : PTm 2) :=
  regular X.A m X.key ⋏ regular X.D m X.key ⋏ nonzero X.c ⋏
    rationalEq X.Z (volume X.A X.D X.c v m X.key)

def chainTests (X Y : Chain) (d : Correction) (a R b : ZB) (v m S N : PTm 1) :=
  let p : PTm 2 := var 0
  let x : PTm 2 := var 1
  let k := Syn.shift v
  let n := Syn.shift m
  let s := Syn.shift S
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    (X.reads k n ⋏ Y.reads k n ⋏
      rationalEq (scalarProduct X.A n X.key) (scalarProduct Y.A n Y.key) ⋏
      zle (a.val p x) (-(ZT.ofNat s*value p (divide X.Z Y.Z))) ⋏
      zle (-(ZT.ofNat s*value p (multiply (divide X.c Y.c) (Syn.shift d.base)))) (b.val p x) ⋏
      charges X.D Y.D d.h (weighted R one) p n s X.key Y.key (Syn.shift d.u) (pairT p x)))

private theorem at_shift (f : PTm 1) : scalarAt f (var 1 : PTm 2) = Syn.shift f := by
  have h := congrArg Syn.shift (at_variable f)
  simp only [Syn.shift,subst_scalarAt,Syn.subst_var] at h
  exact h

theorem local_of_chains {Γ : List (Fm PTm 1)} {X Y : Chain} {d : Correction}
    {a R b : ZB} {v m S N : PTm 1}
    (base : Γ ⊢[PRAAx] nonzero d.base) (factors : Γ ⊢[PRAAx] regular d.h m d.u)
    (h : Γ ⊢[PRAAx] chainTests X Y d a R b v m S N) :
    Γ ⊢[PRAAx] localBounds a (combine (fees R one m) b v) (d.q v m) S N (var 0) := by
  unfold localBounds
  ipra_enter [hi,hp] with [base,factors] using [subst_nonzero,subst_regular]
  ipra_scope p sh Δ
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨left,right,same,read,scalar,costs⟩
  unfold Chain.reads at left right
  ipra_rcases left as ⟨ha,hd,hc,e⟩
  ipra_rcases right as ⟨ha',hd',hc',e'⟩
  have cap := (signed_cap hp ha hd hc ha' hd' hc' same e e' base factors scalar costs).andE₂
  have price := combine_at (Δ := Δ) (fees R one m) b v p (var 1)
  rw [fees_at,at_shift,at_shift] at price
  unfold GRH.TerminalEmbeddingMean.total at price
  simp only [Correction.q,subst_multiplier]
  ipra_zle [Syn.shift,p,Δ] zsl read + zsl cap with ZT.toZ_eq price

#print axioms local_of_chains

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
