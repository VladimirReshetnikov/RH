import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmDyadic
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPair
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicProductBound

/-! # Logarithmic cost of cyclic differences after a scalar normalization -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalCyclicAction (bound)
open RationalGaussianEmbedding (embed_multiply exact_bound)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalRepresentations (represents_self)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c x y D : PTm n} {a b : ZT n}

theorem under_multiply (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a)
    (hy : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D b) :
    let q := multiply x y
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (a+b) := by
  have nz := (nonzero_multiply_iff (Γ := Γ) x y).iffMpr (.andI hx.andE₁.andE₁ hy.andE₁.andE₁)
  refine rational_under _ _ _ _ _ nz ?_ (product hd hx hy)
  ipra_rw [embed_multiply] using [subst_bounded]
  have dx := hx.andE₁.andE₂
  have dy := hy.andE₁.andE₂
  exact bounded_product _ _ _ _ _ _ dx dy (exact_bound dx (represents_self x))
    (exact_bound dy (represents_self y))

theorem under_cyclic_cap (f : PTm n)
    (h : Γ ⊢[PRAAx] under (zabs (numeratorOf c)) (denominatorOf c) one a) :
    let q := multiply (multiply c c) (bound (natCode one) f)
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) one
      (ZT.ofNat two*a+ZT.ofNat (two*f)) := by
  have u := under_normalize (under_one (Γ := Γ) one (le_refl one))
  have v := under_normalize (under_four_power (Γ := Γ) f)
  have h₁ := under_multiply (le_refl one) h h
  have h₂ := under_multiply (le_refl one) u v
  refine under_congr (le_refl one) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
    (under_multiply (le_refl one) h₁ h₂)
  apply ZT.derive
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

#print axioms under_multiply
#print axioms under_cyclic_cap

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
