import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaleShift
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.AbsoluteComparison

/-! # The global clearing scale under a change of units

Changing a nonzero matrix by a nonzero scalar divides its global
clearing scale by the same absolute factor. When two products use
this scale they cancel the square of the change. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalPrimeValuation (value nonzero value_multiply congr_value absCross absCross_eq subst_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c A m k i j a b : PTm n}

theorem globalScale_scaled (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (hn : Γ ⊢[PRAAx] nonzero (cell A i j)) :
    Γ ⊢[PRAAx] ZT.eq (value p (globalScale (scaleMat c A m k) m k))
      (value p (globalScale A m k) - value p c) := by
  have live := (congr_value p _ _ hp (value_multiply p _ _ hp hc hn).andE₁
    (rationalEq_of_eq (scaleMat_at c A m k i j hi hj))).andE₁
  apply ZT.derive
  rw [ZT.toZ_eq (globalScale_exact _ _ _ hp hi hj live),ZT.toZ_eq (optimalScale_scaled hp hc hi hj hn),
    ZT.toZ_sub,ZT.toZ_sub,ZT.toZ_eq (globalScale_exact _ _ _ hp hi hj hn)]

theorem globalScale_cancel (hc : Γ ⊢[PRAAx] nonzero c)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (hn : Γ ⊢[PRAAx] nonzero (cell A i j)) :
    let X := multiply c (globalScale (scaleMat c A m k) m k)
    let Y := globalScale A m k
    Γ ⊢[PRAAx] absCross X Y ≐ absCross Y X := by
  intro X Y
  apply absCross_eq (value_multiply two _ _ prime_two hc (globalScale_nonzero _ _ _)).andE₁
    (globalScale_nonzero _ _ _)
  ipra_enter [hp] with [hc,hi,hj,hn] using
    [subst_multiply,subst_globalScale,subst_scaleMat,subst_cell,subst_nonzero]
  apply ZT.derive
  rw [ZT.toZ_eq (value_multiply _ _ _ hp hc (globalScale_nonzero _ _ _)).andE₂,ZT.toZ_add,
    ZT.toZ_eq (globalScale_scaled hp hc hi hj hn),ZT.toZ_sub]
  ring

def pairedProduct (A m k a b : PTm n) :=
  multiply (multiply (globalScale A m k) a) (multiply (globalScale A m k) b)

ipra_subst pairedProduct [subst_multiply,subst_globalScale]

theorem pairedProduct_value (A m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b) :
    let g := value p (globalScale A m k)
    Γ ⊢[PRAAx] nonzero (pairedProduct A m k a b) ⋏
      ZT.eq (value p (pairedProduct A m k a b)) ((g + value p a) + (g + value p b)) := by
  intro g
  have x := value_multiply _ _ _ hp (globalScale_nonzero A m k) ha
  have y := value_multiply _ _ _ hp (globalScale_nonzero A m k) hb
  have z := value_multiply _ _ _ hp x.andE₁ y.andE₁
  refine .andI z.andE₁ (ZT.derive ?_)
  unfold pairedProduct
  simp only [g,ZT.toZ_eq z.andE₂,ZT.toZ_add,ZT.toZ_eq x.andE₂,ZT.toZ_eq y.andE₂]

theorem pairedProduct_cancel (hc : Γ ⊢[PRAAx] nonzero c)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (hn : Γ ⊢[PRAAx] nonzero (cell A i j))
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b) :
    let X := multiply (multiply c c) (pairedProduct (scaleMat c A m k) m k a b)
    let Y := pairedProduct A m k a b
    Γ ⊢[PRAAx] absCross X Y ≐ absCross Y X := by
  intro X Y
  have t := (value_multiply _ _ _ prime_two hc hc).andE₁
  apply absCross_eq (value_multiply _ _ _ prime_two t (pairedProduct_value _ _ _ prime_two ha hb).andE₁).andE₁
    (pairedProduct_value _ _ _ prime_two ha hb).andE₁
  ipra_enter [hp] with [hc,hi,hj,hn,ha,hb] using
    [subst_multiply,subst_pairedProduct,subst_scaleMat,subst_cell,subst_nonzero]
  ipra_scope p sh Δ shifting [c,A,m,k]
  have x := pairedProduct_value (scaleMat c' A' m' k') m' k' hp ha hb
  have y := pairedProduct_value A' m' k' hp ha hb
  simp only [c',A',m',k',Syn.shift] at x y
  have z := value_multiply _ _ _ hp hc hc
  apply ZT.derive
  rw [ZT.toZ_eq (value_multiply _ _ _ hp z.andE₁ x.andE₁).andE₂,ZT.toZ_add,ZT.toZ_eq x.andE₂,
    ZT.toZ_eq z.andE₂, ZT.toZ_eq y.andE₂]
  simp only [ZT.toZ_add,ZT.toZ_eq (globalScale_scaled hp hc hi hj hn),ZT.toZ_sub]
  ring

#print axioms globalScale_scaled
#print axioms globalScale_cancel
#print axioms pairedProduct_cancel

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
