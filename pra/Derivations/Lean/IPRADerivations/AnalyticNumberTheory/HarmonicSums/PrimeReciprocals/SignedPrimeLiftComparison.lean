import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftFamilyTail
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeChainNorm

/-! # Compare two restricted lift diagrams using one reference compression

At a prime the diagrams supply the two determinants, the starting
metrics and the coefficient comparison. A single reference family
provides all the real bounds and the correction factors outside the
prime binder. The coefficient test can use either squares of norms
or the individual entries of the exchange triangle. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalGainFold (weighted)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalDivision (divide)
open RationalLiftCompression (Lift Partner)
open RationalLogarithmRate (scalarFactors regular_of_scalarFactors)
open RationalPrimeValuation (value)
open RationalProductValues (regular subst_regular)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct

structure LiftComparison where
  X : Fiber
  Y : Fiber
  L : Lift 2
  P : Partner 2
  r : PTm 2
  u : PTm 1
  ratios : ChainRatios

namespace LiftComparison

variable {Γ : List (Fm PTm 1)} {v m k S K N b : PTm 1}
  {A : Family} {a R : ZB} {test : Fm PTm 2} (W : LiftComparison)

def correction (k : PTm 1) : Correction := ⟨W.L.factor,W.ratios.base k,W.u⟩

def matrices (a R : ZB) (v m S N : PTm 1) (test : Fm PTm 2) :=
  let p : PTm 2 := var 0
  let x : PTm 2 := var 1
  let n := Syn.shift m
  let s := Syn.shift S
  let X := W.X.chain m
  let Y := W.Y.chain m
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    (W.X.tests v m ⋏ W.Y.tests v m ⋏
      rationalEq (scalarProduct X.A n X.key) (scalarProduct Y.A n Y.key) ⋏
      zle (a.val p x) (-(ZT.ofNat s*value p (divide X.Z Y.Z))) ⋏ test ⋏
      W.L.images W.P X.D Y.D W.X.diagram.initial W.Y.diagram.initial (weighted R one)
        p n s X.key Y.key (Syn.shift W.u) W.r (pairT p x)))

theorem chain (cost : Γ ⊢[PRAAx] scalarFactors W.ratios.h A.arch k W.ratios.u K (var 0))
    (h : Γ ⊢[PRAAx] W.matrices a R v m S N test)
    (pay : ∀ {Δ : List (Fm PTm 2)}, (Δ ⊢[PRAAx] prime (var 0)) →
      (Δ ⊢[PRAAx] W.X.tests v m) → (Δ ⊢[PRAAx] W.Y.tests v m) →
      (Δ ⊢[PRAAx] regular W.ratios.h (Syn.shift k) (Syn.shift W.ratios.u)) →
      (Δ ⊢[PRAAx] test) → (Δ ⊢[PRAAx] W.ratios.price W.X W.Y A m k S)) :
    Γ ⊢[PRAAx] chainTests (W.X.chain m) (W.Y.chain m) (W.correction k) a R
      (A.feeSum k) v m S N := by
  have nz := regular_of_scalarFactors cost
  apply chains_of_images (P := W.P) (r := W.r)
  dsimp only [imageTests]
  ipra_enter [hi,hp] with [nz] using [subst_regular]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨left,right,same,read,check,images⟩
  exact .andI left (.andI right (.andI same (.andI read
    (.andI (pay hp left right nz check) images))))

theorem chain_of_norms {C Q : PTm 2} {l : ZT 2}
    (cost : Γ ⊢[PRAAx] scalarFactors W.ratios.h A.arch k W.ratios.u K (var 0))
    (h : Γ ⊢[PRAAx] W.matrices a R v m S N (W.ratios.norms W.X W.Y A C Q l m k S)) :
    Γ ⊢[PRAAx] chainTests (W.X.chain m) (W.Y.chain m) (W.correction k) a R
      (A.feeSum k) v m S N :=
  W.chain cost h (fun hp left right nz check => W.ratios.price_of_norms hp left right nz check)

theorem chain_of_blocks
    (cost : Γ ⊢[PRAAx] scalarFactors W.ratios.h A.arch (m*m*b) W.ratios.u K (var 0))
    (h : Γ ⊢[PRAAx] W.matrices a R v m S N (W.ratios.blocks W.X W.Y A m b S)) :
    Γ ⊢[PRAAx] chainTests (W.X.chain m) (W.Y.chain m) (W.correction (m*m*b)) a R
      (A.feeSum (m*m*b)) v m S N :=
  W.chain cost h (fun hp left right nz check => W.ratios.price_of_blocks hp left right nz check)

#print axioms chain_of_norms
#print axioms chain_of_blocks

end LiftComparison
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
