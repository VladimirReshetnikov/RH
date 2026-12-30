import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialPolynomialCenter
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation

/-! # A common factor in the central amplitudes

A rowwise factorization at zero separates the sum into a reference
value and a scalar. Conjugating the central value preserves this
factorization, including for an empty family. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum

open_ipra

open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qzero qmul subst_evaluate subst_qzero subst_qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f a : PTm 2} {N x y b : PTm n}

def factored (f a : PTm 2) (N x y b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    evaluate (fstT (inst2 f (var 0) (Syn.shift x))) qzero ≐
      qmul (inst2 a (var 0) (Syn.shift y)) (Syn.shift b))

ipra_subst factored [Syn.shift_subst,Syn.subst_shift,subst_evaluate,subst_fstT,subst_inst2,
  subst_qzero,subst_qmul]

theorem factored_at (i : PTm n) (h : Γ ⊢[PRAAx] factored f a N x y b)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] evaluate (fstT (inst2 f i x)) qzero ≐ qmul (inst2 a i y) b := by
  ipra_elim h at i with [hi] using [factored,subst_evaluate,subst_fstT,subst_inst2,subst_qzero,subst_qmul]

theorem central_product (h : Γ ⊢[PRAAx] factored f a N x y b) :
    Γ ⊢[PRAAx] central f N x ≐ qmul (sum a N y) b := by
  ipra_qsum_congr [hi] using [central]
  simp only [inst2,subst_evaluate,subst_fstT,subst_qzero]
  exact h.allOpen.wk.impE hi

theorem point_central_product (h : Γ ⊢[PRAAx] factored f a N x y b) :
    Γ ⊢[PRAAx] point (central f N x) ≐ qmul (point (sum a N y)) (point b) :=
  (point_congr (central_product h)).eqTrans (point_mul _ _)

#print axioms factored_at
#print axioms central_product
#print axioms point_central_product

end LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum
