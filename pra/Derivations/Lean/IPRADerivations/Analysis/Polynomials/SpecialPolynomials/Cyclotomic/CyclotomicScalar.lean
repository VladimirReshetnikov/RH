import IPRADerivations.Algebra.QuadraticTileIntertwining
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.QuadraticMonicEncoding
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisInput

/-! # Scalar powers determine every column from the first

The matrix of multiplication by Z^l takes the vector for 1 to
the vector for Z^l. A map commuting with this multiplication
on each block therefore has a prescribed l-th column once we
know the first column in that block. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (diagonal diagonalArgs intertwines subst_intertwines recover_column selector
    product_right qt_trans qt_symm)
open CyclotomicPowerMatrix (powerMatrix power_matrix_at coefficient_delta subst_coefficient)
open GaussianSignedScalar (signed_congr)
open QuadraticMonicBlocks (representsScalar)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_encoding (P l : PTm n) (hp : Γ ⊢[PRAAx] le one P) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] representsScalar powerMatrix (phi P) (powerAction P l) (pairT l P) := by
  unfold representsScalar
  ipra_enter [hi,hj] with [hp,hl] using [subst_powerAction,subst_pairT,phi]
  ipra_scope [i,j] sh Δ
  have e := power_matrix_at (Γ := Δ) (sh P) (sh l) i j
  exact .andI ((power_code _ _ _ _ hp hi hl hj).eqTrans (signed_congr (ZT.eq_symm e.andE₁))) e.andE₂

theorem first_column (P l h : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hl : Γ ⊢[PRAAx] lt l (phi P)) (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm (powerMatrix.cell h zero (pairT l P)) (selector (ZT.ofNat one) l h) := by
  have e := power_matrix_at (Γ := Γ) P l h zero
  refine .andI (ZT.eq_trans e.andE₁ ?_) e.andE₂
  ipra_rw [add_zero l] using [ZT.subst_eq,subst_coefficient]
  refine ZT.eq_trans (coefficient_delta P h l hp hh hl) ?_
  change Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (eqb h l)) (ZT.ofNat one * ZT.ofNat (eqb h l))
  apply ZT.derive
  simp [ZT.toZ_mul,ZT.toZ_ofNat]

def respects (A : QBody) (a b : ZT n) (P U V l x : PTm n) :=
  let z := diagonalArgs (phi P) (pairT l P)
  intertwines (diagonal powerMatrix) A (diagonal powerMatrix) a b (U*phi P) (V*phi P) z x z

ipra_subst respects [subst_intertwines,diagonalArgs,subst_pairT,phi]

theorem columns_equal (A B : QBody) (a b : ZT n) (P U V l x y s j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hl : Γ ⊢[PRAAx] lt l (phi P))
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j V)
    (h : Γ ⊢[PRAAx] respects A a b P U V l x) (g : Γ ⊢[PRAAx] respects B a b P U V l y)
    (f : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (U*phi P)) ⟶
      QT.eqFm (A.cell (var 0) (Syn.shift (j*phi P+zero)) (Syn.shift x))
        (B.cell (var 0) (Syn.shift (j*phi P+zero)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] QT.eqFm (A.cell s (j*phi P+l) x) (B.cell s (j*phi P+l) y) := by
  have d : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi P)) ⟶
      QT.eqFm (powerMatrix.cell (var 0) (Syn.shift zero) (Syn.shift (pairT l P)))
        (selector (ZT.ofNat one) (Syn.shift l) (var 0))) := by
    ipra_enter [hk] with [hp,hl] using [phi,subst_pairT]
    exact first_column _ _ _ hp hl hk
  exact qt_trans (qt_symm (recover_column powerMatrix A _ _ _ _ _ _ _ _ _ _ hs hj hl h d))
    (qt_trans (product_right _ _ _ _ _ _ _ _ _ _ _ _ f)
      (recover_column powerMatrix B _ _ _ _ _ _ _ _ _ _ hs hj hl g d))

#print axioms power_encoding
#print axioms first_column
#print axioms columns_equal

end LeanProofs.IPRA.Analysis.CyclotomicFrame
