import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainSquares

/-! # A restricted chain with prescribed starting Gram matrices

Compute the factors from one lift triangle on an invariant space.
For each lift, the initial and final Gram matrices determine the
individual relative volume. The full relative volume uses the
restriction of the triangle to that same space. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalLiftChainExchange (LiftTriangle LiftTriangleValid triangleRegular detBody)
open RationalLiftChainExchange renaming inst1 → dimAt
open RationalPrimeValuation (nonzero)
open RationalProductValues (regular)

structure Diagram where
  T : LiftTriangle
  C : PTm 3
  d : PTm 1
  A : PTm 2
  R : PTm 2
  G : PTm 2
  B : PTm 2

namespace Diagram

variable {n : ℕ} {Γ : List (Fm PTm n)} {k E q m x : PTm n} (X : Diagram)

def D := relativeBody X.G X.B X.d

def initial := detBody X.B X.d

def ratio (E m x : PTm n) := restricted X.T E (dimAt X.d x) m x

def tests (k E q m x : PTm n) :=
  dimAt X.d x ≐ k ⋏ LiftTriangleValid X.T m x ⋏ invariant X.T X.R X.d E m x ⋏
    nonzero (start X.T E (dimAt X.d x) x) ⋏
    regular X.A m x ⋏ regular X.initial m x ⋏
    normalizedEntries X.A X.R X.G X.B X.d q m x ⋏
    squares X.T X.C m x ⋏ triangleRegular X.C m x ⋏ nonzero q

theorem factorization (h : Γ ⊢[PRAAx] X.tests k E q m x) :
    Γ ⊢[PRAAx] regular X.A m x ⋏ nonzero (scalar X.C q m x) ⋏
      rationalEq (X.ratio E m x) (volume X.A X.D (scalar X.C q m x) k m x) := by
  unfold tests at h
  ipra_rcases h as ⟨dim,ht,inv,hb,ha,init,entries,sq,reg,nz⟩
  have scales := scalar_of_squares sq reg nz
  have hd := individual_of_normalized init entries
  refine .andI ha (.andI scales.andE₁ ?_)
  ipra_rw [← dim] using [subst_rationalEq,subst_volume]
  exact restricted_triangle ht ha scales.andE₂ hb inv hd

#print axioms factorization

end Diagram
end LeanProofs.IPRA.Analysis.RationalChainVolume
