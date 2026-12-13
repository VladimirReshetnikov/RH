import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageReal

/-! The real coordinate is a rational column of the original source filling matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum)
open RationalGaussianRealPart (realBody real_sum real_product)
open TerminalFillingPolynomialRows (rowPolynomial coefficient)
open TerminalJetChain (first first_at sum_eq)
open GaussianRationalFubini (columnBody column_entry)
open RationalFiniteFubini (column)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem real_column (W : PTm 2) (A d r x : PTm 1) (e N y : PTm n) :
    Γ ⊢[PRAAx] fstT (sum (terms W) N
      (pairT e (data (inst1 A y) (succ (inst1 d y)) (inst1 r y) (inst1 x y)))) ≐
      column (first (scales W x) (fillingMatrix (inputs A) r d)) e N y := by
  refine (real_sum _ _ _).eqTrans ?_
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_data,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at]
  refine Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm
  rw [first_at,scales_at,filling_matrix_at,inputs_at]
  exact real_term _ _ _ _ _ _ _

theorem column_of_sum {Δ : List (Fm PTm 1)} (W : PTm 2) (A d r x e N q : PTm 1)
    (h : Δ ⊢[PRAAx] q ≐ sum (terms W) N (pairT e (data A (succ d) r x))) :
    Δ ⊢[PRAAx] fstT q ≐ column (first (scales W x) (fillingMatrix (inputs A) r d)) e N (var 0) := by
  have read := real_column (Γ := Δ) W A d r x e N (var 0)
  simp only [slot_inst] at read
  exact (congrFst h).eqTrans read

#print axioms real_column
#print axioms column_of_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
