import IPRADerivations.Algebra.QuadraticResidueLift

/-! # Principal divisibility after clearing a denominator

For a generator π of norm D, test y/H ∈ (π) by dividing both coordinates
of π̄ y by H D. The denominator H can share factors with D. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open HermitianForms (norm)
open LeanProofs.IPRA.DiophantineNumberTheory
open SignedEuclidean (remainder zero_of_multiple multiple_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integral (y : QT n) (H : PTm n) : Fm PTm n :=
  remainder y.re H ≐ zero ⋏ remainder y.im H ≐ zero

def divide (y : QT n) (H : PTm n) : QT n :=
  ⟨SignedEuclidean.quotient y.re H, SignedEuclidean.quotient y.im H⟩

theorem scale_divide (y : QT n) (H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (h : Γ ⊢[PRAAx] integral y H) :
    Γ ⊢[PRAAx] QT.eqFm y (scale (ZT.ofNat H) (divide y H)) :=
  .andI (multiple_of_zero hH h.andE₁) (multiple_of_zero hH h.andE₂)

theorem integral_of_scale (y z : QT n) (H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (h : Γ ⊢[PRAAx] QT.eqFm y (scale (ZT.ofNat H) z)) :
    Γ ⊢[PRAAx] integral y H :=
  .andI (zero_of_multiple z.re hH h.andE₁) (zero_of_multiple z.im hH h.andE₂)

/-- The two exact quotients of π̄ y by H D give the coordinates of y/(Hπ). -/
theorem fraction_quotient (a b : ZT n) (π y : QT n) (D H : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hH : Γ ⊢[PRAAx] le one H)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat D))
    (h : Γ ⊢[PRAAx] test a b π y (H*D)) :
    Γ ⊢[PRAAx] QT.eqFm y (scale (ZT.ofNat H) (QT.mul a b π (quotient a b π y (H*D)))) := by
  have e : Γ ⊢[PRAAx] QT.eqFm (QT.mul a b (QT.conj b π) y)
      (scale (ZT.ofNat (H*D)) (quotient a b π y (H*D))) :=
    scale_divide _ _ (Common.one_le_mul H D hH hD) h
  have pos := Common.pos_of_one_le hD
  refine .andI (ZT.cancel_pos pos ?_) (ZT.cancel_pos pos ?_)
  · ipra_zlc [scale,norm,QT.mul,QT.conj] ZT.toZ Γ π.re * e.andE₁ +
      ZT.toZ Γ (a*π.im) * e.andE₂ - ZT.toZ Γ y.re * hn
  · ipra_zlc [scale,norm,QT.mul,QT.conj] ZT.toZ Γ π.im * e.andE₁ +
      ZT.toZ Γ (QT.conj b π).re * e.andE₂ - ZT.toZ Γ y.im * hn

/-- Clearing a known integral fraction also clears the modulus of the test. -/
theorem test_of_divide (a b : ZT n) (π y : QT n) (D H : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hH : Γ ⊢[PRAAx] le one H)
    (hy : Γ ⊢[PRAAx] integral y H) (h : Γ ⊢[PRAAx] test a b π (divide y H) D) :
    Γ ⊢[PRAAx] test a b π y (H*D) := by
  let z := QT.mul a b (QT.conj b π) (divide y H)
  have e := scale_divide y H hH hy
  have f := scale_divide z D hD h
  refine integral_of_scale (QT.mul a b (QT.conj b π) y) (divide z D) _ (Common.one_le_mul H D hH hD)
    (.andI ?_ ?_)
  · ipra_zlc [scale,z,QT.mul] ZT.toZ Γ (QT.conj b π).re * e.andE₁ +
      ZT.toZ Γ (a*(QT.conj b π).im) * e.andE₂ + 𝔞 H * f.andE₁
  · ipra_zlc [scale,z,QT.mul,QT.conj] ZT.toZ Γ π.re * e.andE₂ -
      ZT.toZ Γ π.im * e.andE₁ + 𝔞 H * f.andE₂

theorem fraction_criterion (a b : ZT n) (π y : QT n) (D H : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hH : Γ ⊢[PRAAx] le one H)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat D)) :
    Γ ⊢[PRAAx] Fm.iff (test a b π y (H*D)) (integral y H ⋏ test a b π (divide y H) D) := by
  refine .iffI ?_ ?_
  · ipra_enter [h] with [hD,hH,hn]
    have m := fraction_quotient a b π y D H hD hH hn h
    have i := integral_of_scale _ _ _ hH m
    have e := scale_divide y H hH i
    have pos := Common.pos_of_one_le hH
    exact .andI i (test_of_mul a b π _ (quotient a b π y (H*D)) D hD hn
      (.andI (ZT.cancel_pos pos (ZT.eq_trans (ZT.eq_symm e.andE₁) m.andE₁))
        (ZT.cancel_pos pos (ZT.eq_trans (ZT.eq_symm e.andE₂) m.andE₂))))
  · ipra_enter [h] with [hD,hH]
    exact test_of_divide a b π y D H hD hH h.andE₁ h.andE₂

#print axioms scale_divide
#print axioms integral_of_scale
#print axioms fraction_quotient
#print axioms test_of_divide
#print axioms fraction_criterion

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
