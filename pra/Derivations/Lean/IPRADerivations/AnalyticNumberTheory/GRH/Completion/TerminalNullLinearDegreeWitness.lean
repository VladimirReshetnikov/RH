import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreePieces

/-! Find a contributing sparse entry by bounded search. Its source
index witnesses a single radix power, including when the radix is one. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNonzeroSummand (firstNonzero first_nonzero_of_sum subst_firstNonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearWitness (M m i b U e : PTm n) :=
  firstNonzero linearPieceBody m (linearPieceData M i b (pw b U) e)
ipra_subst linearWitness [subst_firstNonzero,subst_linearPieceData]

theorem linear_polynomial_exponent (M m i b U e : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] rowInRange M m i U)
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient
      (linearPolynomial M m i b (pw b U)) (pw b U) e ≐ qzero)) :
    let a := linearWitness M m i b U e
    let j := fstT (cell M i a)
    Γ ⊢[PRAAx] lt a m ⋏ lt j U ⋏ e ≐ pw b j := by
  intro a j
  have found := first_nonzero_of_sum (Γ := Γ) linearPieceBody m (linearPieceData M i b (pw b U) e)
    (.impI (live.wk.impE ((linear_polynomial_coefficient _ _ _ _ _ _).eqTrans Prf.hyp0)))
  have hj : Γ ⊢[PRAAx] lt j U := by
    unfold j
    have ha : Γ ⊢[PRAAx] lt a m := found.andE₁
    ipra_elim h at a with [ha] using [rowInRange,subst_cell]
  refine .andI found.andE₁ (.andI hj ?_)
  refine linear_monomial_exponent (sndT (cell M i a)) _ _ _ (pw_le_pw_exp hb (le_of_lt hj)) ?_
  exact .impI (found.andE₂.wk.impE ((linear_piece_coefficient _ _ _ _ _ _).eqTrans Prf.hyp0))

theorem linear_polynomial_word (M m i T U e : PTm n)
    (room : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] rowInRange M m i U)
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient
      (linearPolynomial M m i (succ T) (pw (succ T) U)) (pw (succ T) U) e ≐ qzero)) :
    Γ ⊢[PRAAx] degreeWord T U e one := by
  have found := linear_polynomial_exponent M m i (succ T) U e (Common.one_le_succ _) h live
  ipra_rw [found.andE₂.andE₂] using [subst_degreeWord]
  exact degree_word_power _ _ _ room found.andE₂.andE₁

theorem linear_polynomial_support (M m i T U : PTm n)
    (room : Γ ⊢[PRAAx] le one T) (h : Γ ⊢[PRAAx] rowInRange M m i U) :
    Γ ⊢[PRAAx] degreeSupport (linearPolynomial M m i (succ T) (pw (succ T) U))
      (pw (succ T) U) T U one := by
  unfold degreeSupport
  ipra_enter [_he,live] with [room,h] using [subst_linearPolynomial,subst_rowInRange,
    subst_exponentCoefficient,subst_qzero,subst_degreeWord]
  exact linear_polynomial_word _ _ _ _ _ _ room h live

#print axioms linear_polynomial_exponent
#print axioms linear_polynomial_word
#print axioms linear_polynomial_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
