import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainDiagram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftFamilyImage
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeChain

/-! # Prime comparison for two restricted lift diagrams

The columns of each diagram determine its own initial and final Gram
determinants. Use their actual quotients in the image tests, and the
same reference compression for every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalGainFold (weighted)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalChainVolume (Diagram scalar)
open RationalDivision (divide)
open RationalLiftCompression (Lift Partner)
open RationalPrimeValuation (value)
open RationalProductValues (regular)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct

structure Fiber where
  diagram : Diagram
  E : PTm 2
  q : PTm 2
  key : PTm 2

def Fiber.chain (X : Fiber) (m : PTm 1) : Chain :=
  ⟨X.diagram.A, X.diagram.D, X.key, scalar X.diagram.C X.q (Syn.shift m) X.key,
    X.diagram.ratio X.E (Syn.shift m) X.key⟩

def Fiber.tests (X : Fiber) (v m : PTm 1) :=
  X.diagram.tests (Syn.shift v) X.E X.q (Syn.shift m) X.key

theorem Fiber.reads {Δ : List (Fm PTm 2)} {X : Fiber} {v m : PTm 1}
    (tests : Δ ⊢[PRAAx] X.tests v m)
    (nz : Δ ⊢[PRAAx] regular X.diagram.D (Syn.shift m) X.key) :
    Δ ⊢[PRAAx] (X.chain m).reads (Syn.shift v) (Syn.shift m) := by
  have h := X.diagram.factorization tests
  exact .andI h.andE₁ (.andI nz h.andE₂)

def imageTests (X Y : Fiber) (L : Lift 2) (P : Partner 2) (r : PTm 2)
    (u h₀ : PTm 1) (a R b : ZB) (v m S N : PTm 1) :=
  let p : PTm 2 := var 0
  let x : PTm 2 := var 1
  let n := Syn.shift m
  let s := Syn.shift S
  let A := X.chain m
  let B := Y.chain m
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    (X.tests v m ⋏ Y.tests v m ⋏
      rationalEq (scalarProduct A.A n X.key) (scalarProduct B.A n Y.key) ⋏
      zle (a.val p x) (-(ZT.ofNat s*value p (divide A.Z B.Z))) ⋏
      zle (-(ZT.ofNat s*value p (multiply (divide A.c B.c) (Syn.shift h₀)))) (b.val p x) ⋏
      L.images P A.D B.D X.diagram.initial Y.diagram.initial (weighted R one)
        p n s X.key Y.key (Syn.shift u) r (pairT p x)))

theorem chains_of_images {Γ : List (Fm PTm 1)} {X Y : Fiber} {L : Lift 2} {P : Partner 2}
    {r : PTm 2} {u h₀ v m S N : PTm 1} {a R b : ZB}
    (h : Γ ⊢[PRAAx] imageTests X Y L P r u h₀ a R b v m S N) :
    Γ ⊢[PRAAx] chainTests (X.chain m) (Y.chain m) ⟨L.factor,h₀,u⟩ a R b v m S N := by
  dsimp only [chainTests]
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨left,right,same,read,cap,entries⟩
  have e := Lift.charges_of_image hp entries
  exact .andI (Fiber.reads left e.andE₁) (.andI (Fiber.reads right e.andE₂.andE₁)
    (.andI same (.andI read (.andI cap e.andE₂.andE₂))))

#print axioms Fiber.reads
#print axioms chains_of_images

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
