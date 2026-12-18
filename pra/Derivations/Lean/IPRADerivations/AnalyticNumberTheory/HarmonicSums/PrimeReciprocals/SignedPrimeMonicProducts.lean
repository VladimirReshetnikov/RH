import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCommonPower
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyIntegral

/-! # Prime comparisons from integral residues in a monic quotient

The scalar reference can be a rational number in a larger ring, or the
norm of a polynomial in the same ring as the individual factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.NormList

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_symm rationalEq_recode multiply_one_left)
open RationalMonicLattice (lattice)
open RationalMonicConstant (constant)
open RationalMonicFamilyProduct (arg comparison comparison_in_lattice norms shapes)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding (power subst_power power_succ power_zero)

variable {Γ : List (Fm PTm 2)} {n : PTm 1} {f F A G m x d h t : PTm 2}

def monic (f F m x d : PTm 2) : NormList := ⟨norms f,arg F m x,d⟩

theorem monic_test (hp : Γ ⊢[PRAAx] prime (var 0))
    (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hs : Γ ⊢[PRAAx] shapes f m (Syn.shift n) x)
    (base : Γ ⊢[PRAAx] rationalEq (norm F A m) (power G (d*h)))
    (reduced : Γ ⊢[PRAAx] lattice (var 0) F (comparison f F A m (Syn.shift n) x t) m)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (comparison f F A m (Syn.shift n) x t) m)) :
    Γ ⊢[PRAAx] (monic f F m x d).productTest n G h t :=
  .andI hd (.andI ht (comparison_in_lattice hp hm len hf ha hs base reduced hn))

theorem scalar_test (hp : Γ ⊢[PRAAx] prime (var 0))
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h) (ht : Γ ⊢[PRAAx] le one t)
    (len : Γ ⊢[PRAAx] length F ≐ d*h)
    (hf : Γ ⊢[PRAAx] rowShape F (d*h) zero)
    (hs : Γ ⊢[PRAAx] shapes f (d*h) (Syn.shift n) x)
    (reduced : Γ ⊢[PRAAx] lattice (var 0) F
      (comparison f F (constant G (d*h)) (d*h) (Syn.shift n) x t) (d*h))
    (hn : Γ ⊢[PRAAx] nonzero
      (norm F (comparison f F (constant G (d*h)) (d*h) (Syn.shift n) x t) (d*h))) :
    Γ ⊢[PRAAx] (monic f F (d*h) x d).productTest n G h t := by
  have hm := Common.one_le_mul _ _ hd hh
  exact monic_test hp hd ht hm len hf (RationalMonicConstant.shape _ _) hs
    (RationalMonicConstant.scalar _ _ _ hm hf) reduced hn

theorem same_field_test (hp : Γ ⊢[PRAAx] prime (var 0)) (ht : Γ ⊢[PRAAx] le one t)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hs : Γ ⊢[PRAAx] shapes f m (Syn.shift n) x)
    (base : Γ ⊢[PRAAx] rationalEq (norm F A m) G)
    (reduced : Γ ⊢[PRAAx] lattice (var 0) F (comparison f F A m (Syn.shift n) x t) m)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (comparison f F A m (Syn.shift n) x t) m)) :
    Γ ⊢[PRAAx] (monic f F m x one).productTest n G one t := by
  refine monic_test hp (le_refl _) ht hm len hf ha hs ?_ reduced hn
  ipra_rw [one_mul one] using [subst_rationalEq,subst_power]
  unfold one
  ipra_rw [power_succ G zero,power_zero G,multiply_one_left G]
    using [subst_rationalEq,RationalArithmetic.subst_multiply]
  exact RationalDivision.rationalEq_trans base (rationalEq_symm (rationalEq_recode _))

#print axioms monic_test
#print axioms scalar_test
#print axioms same_field_test

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.NormList
