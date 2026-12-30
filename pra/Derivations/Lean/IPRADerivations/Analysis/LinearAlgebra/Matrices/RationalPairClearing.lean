import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoefficientCost
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeparateIndices
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedMixedColumns

/-! # Clearing the two short polynomial tables independently

Use the least local index for the coefficient rows on each side.
The paired norm loses their sum times the degree. Neither table has
to factor through a specified lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalIntegralColumns (auxiliary)
open RationalMixedColumns (mixed mixed_columns)
open RationalMonicGram (element)
open RationalMonicRepresentation (twoChanges separate_floor)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero ratio)
open RationalScalarRows (rows)
open RationalWeightedGramPrice (pair)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m h l d D F X : PTm n}

def pairCost (P Q h k d : PTm n) (w : ZT n) (p : PTm n) :=
  coefficientCost P h k d w p + coefficientCost Q h k d w p

theorem pair_cost_floor (P Q A B : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] le k l) (hw : Γ ⊢[PRAAx] D ≐ d+d)
    (shape : Γ ⊢[PRAAx] rowShape X m zero) (nz : Γ ⊢[PRAAx] nonzero (norm (rows F m) X m))
    (field : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (left : Γ ⊢[PRAAx] auxiliary p P A h k l d)
    (right : Γ ⊢[PRAAx] auxiliary p Q B h k l d) :
    let U := coefficientBasis P h k d w p
    let V := coefficientBasis Q h k d w p
    let Y := element F m (mixed P U A h k l d) (mixed Q V B h k l d) h l D
    (Γ ⊢[PRAAx] twoChanges F m U V k d X Y) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat m * (ZT.ofNat (two*k)*w - ZT.ofNat (pairCost P Q h k d w p)))
      (RationalPrimeValuation.value p (norm (rows F m) X m))) := by
  intro U V Y eq
  have a := (coefficient_basis P h k d w hp).andE₂
  have b := (coefficient_basis Q h k d w hp).andE₂
  have cols : Γ ⊢[PRAAx] pair p (ratio p w.neg w.pos) k F m
      (mixed P U A h k l d) (mixed Q V B h k l d) h l D := by
    refine .andI field ?_
    ipra_rw [hw] using [RationalWeightedGram.subst_columns]
    exact .andI (mixed_columns hp hk a.andE₁ left) (mixed_columns hp hk b.andE₁ right)
  exact separate_floor (d := d) w hp hm hk shape nz a.andE₂ b.andE₂ cols eq

#print axioms pair_cost_floor

end LeanProofs.IPRA.Analysis.RationalGraphColumns
