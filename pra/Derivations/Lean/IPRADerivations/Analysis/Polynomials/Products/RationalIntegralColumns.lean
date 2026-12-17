import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralBuffers

/-! # Prime-integral columns in a polynomial table

Scale all columns from index k onwards by a common polynomial.
The first k columns are unrestricted. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalIntegralBuffers (coefficients subst_coefficients)
open RationalPolynomialPrimeIntegral (integral_product)
open RationalPolynomialProductGaussianEmbedding (product subst_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A X h k l d t i : PTm n}

def tailRow (p A k l d t : PTm n) := Fm.all
  (lt (var 0) (Syn.shift l) ⟶ le (Syn.shift k) (var 0) ⟶
    coefficients (Syn.shift p) (cell (Syn.shift A) (Syn.shift t) (var 0)) (succ (Syn.shift d)))

def tailColumns (p A h k l d : PTm n) := Fm.all
  (lt (var 0) (Syn.shift h) ⟶ tailRow (Syn.shift p) (Syn.shift A) (Syn.shift k)
    (Syn.shift l) (Syn.shift d) (var 0))

def auxiliaryRow (p A X k l d t : PTm n) := Fm.all
  (lt (var 0) (Syn.shift l) ⟶ le (Syn.shift k) (var 0) ⟶
    coefficients (Syn.shift p) (product (cell (Syn.shift A) (Syn.shift t) (var 0))
      (Syn.shift X) (Syn.shift d) (Syn.shift d)) (succ (Syn.shift d + Syn.shift d)))

def auxiliary (p A X h k l d : PTm n) := Fm.all
  (lt (var 0) (Syn.shift h) ⟶ auxiliaryRow (Syn.shift p) (Syn.shift A) (Syn.shift X)
    (Syn.shift k) (Syn.shift l) (Syn.shift d) (var 0))

ipra_subst tailRow [subst_cell,subst_coefficients,Syn.subst_shift,Syn.shift_subst]
ipra_subst tailColumns [subst_tailRow,Syn.subst_shift,Syn.shift_subst]
ipra_subst auxiliaryRow [subst_cell,subst_coefficients,subst_product,Syn.subst_shift,Syn.shift_subst]
ipra_subst auxiliary [subst_auxiliaryRow,Syn.subst_shift,Syn.shift_subst]

theorem tail_at (a : Γ ⊢[PRAAx] tailColumns p A h k l d)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] coefficients p (cell A t i) (succ d) := by
  ipra_specialize a at t as b with [ht] using [tailColumns,subst_tailRow]
  ipra_elim b at i with [hi,hj] using [tailRow,subst_coefficients,subst_cell]

theorem auxiliary_at (a : Γ ⊢[PRAAx] auxiliary p A X h k l d)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] coefficients p (product (cell A t i) X d d) (succ (d+d)) := by
  ipra_specialize a at t as b with [ht] using [auxiliary,subst_auxiliaryRow]
  ipra_elim b at i with [hi,hj] using [auxiliaryRow,subst_coefficients,subst_product,subst_cell]

theorem auxiliary_of_integral (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] tailColumns p A h k l d)
    (hx : Γ ⊢[PRAAx] coefficients p X (succ d)) :
    Γ ⊢[PRAAx] auxiliary p A X h k l d := by
  unfold auxiliary auxiliaryRow
  ipra_enter [ht,hi,hj] with [hp,ha,hx] using
    [Fermat.subst_prime,subst_tailColumns,subst_coefficients,subst_product,subst_cell]
  exact integral_product _ _ _ _ _ hp (tail_at ha ht hi hj) hx

#print axioms auxiliary_at
#print axioms auxiliary_of_integral

end LeanProofs.IPRA.Analysis.RationalIntegralColumns
