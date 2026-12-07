import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianDeflationTelescoping
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.GaussianApproximateFactorization
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality

/-!
# The stored telescoping residual polynomial

Each actual residual scales the polynomial of the preceding roots. The
scaled terms are padded to the original degree and added coefficientwise.
Evaluation of this stored sum agrees with the residual telescope, and exact
grid reflection identifies its coefficients with the original difference.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianDeflationResidualPolynomial

open_ipra
open GaussianDeflationTelescoping (residuals residualSum residual_sum_zero residual_sum_succ telescoping_evaluation)
open GaussianRationalDeflation (roots)
open GaussianVandermondeNewtonPolynomials (polynomial polynomial_length evaluation_product)
open GaussianRationalHorner (evaluate qzero qadd qmul canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone qzero_canonical)
open GaussianRationalMetric (qsub_canonical)
open GaussianRationalCoefficientScaling (scaled scaled_length scaled_lookup evaluation_linearity)
open GaussianRationalPolynomialBuffers
  (leftPad pad_length pad_leading pad_tail pad_evaluation zeros zeros_length zeros_lookup zeros_evaluation
    added added_length added_lookup added_evaluation)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_recode_equal)
open GaussianRationalFiniteGridIdentity (gridPoint)
open GaussianCoefficientL1 (subCoefficients sub_lookup)
open GaussianRationalMonicCompanion (difference_evaluation sub_length)
open GaussianTranslatedNonconstant (recode_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def contribution (S R N j : PTm n) : PTm n :=
  leftPad (scaled (polynomial S j) (entry R j)) (monus N j)

ipra_subst contribution

theorem contribution_length (S R N j : PTm n) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] length (contribution S R N j) ≐ succ N := by
  unfold contribution
  ipra_rw [pad_length _ _, scaled_length _ _, polynomial_length S j]
  exact (by ipra_ring : Γ ⊢[PRAAx] monus N j + succ j ≐ succ (j + monus N j)).eqTrans
    (congrSucc (eq_add_of_le hj).eqSymm)

theorem contribution_padding (S R N j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (monus N j)) :
    Γ ⊢[PRAAx] entry (contribution S R N j) i ≐ qzero := pad_leading _ _ _ hi

theorem contribution_coefficient (S R N j i : PTm n) (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] entry (contribution S R N j) (monus N j + i) ≐
      qmul (entry R j) (entry (polynomial S j) i) := by
  have bound : Γ ⊢[PRAAx] lt i (length (polynomial S j)) := by
    ipra_rw [polynomial_length S j]; ipra_le! with [hi]
  have bound' : Γ ⊢[PRAAx] lt i (length (scaled (polynomial S j) (entry R j))) := by
    ipra_rw [scaled_length _ _]; exact bound
  unfold contribution
  ipra_rw [pad_tail _ _ _ bound', scaled_lookup _ _ _ bound]

theorem contribution_evaluation (S R N j y : PTm n) :
    Γ ⊢[PRAAx] evaluate (contribution S R N j) y ≐ qmul (entry R j)
      (GaussianVandermondeNewtonPolynomials.differenceProduct S y j) := by
  unfold contribution
  ipra_rw [pad_evaluation _ _ _, evaluation_linearity _ _ _, evaluation_product S j y]

def data (S R N : PTm n) : PTm n := pairT S (pairT R N)
def baseBody : PTm 1 := zeros (succ (sndT (sndT (var 0))))
def update (S R N j old : PTm n) : PTm n := added old (contribution S R N j) (succ N)
def stepBody : PTm 3 := update (fstT (var 2)) (fstT (sndT (var 2)))
  (sndT (sndT (var 2))) (var 0) (var 1)
def foldF : PR 2 := rec2 baseBody stepBody
def fold (S R N j : PTm n) : PTm n := ap2 foldF j (data S R N)

ipra_subst data
ipra_subst update
ipra_subst fold

theorem fold_zero (S R N : PTm n) : Γ ⊢[PRAAx] fold S R N zero ≐ zeros (succ N) := by
  have base := rec2_zero (Γ := Γ) baseBody stepBody (data S R N)
  simp only [baseBody, GaussianRationalPolynomialBuffers.subst_zeros, ConciseIPRA.PTm.subst_succ,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero] at base
  unfold fold foldF data
  unfold data at base
  ipra_rw [base, snd_pair _ _, snd_pair _ _]

theorem fold_succ (S R N j : PTm n) :
    Γ ⊢[PRAAx] fold S R N (succ j) ≐ update S R N j (fold S R N j) := by
  have step := rec2_succ (Γ := Γ) baseBody stepBody j (data S R N)
  simp only [stepBody, subst_update, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at step
  unfold fold foldF data
  unfold data at step
  ipra_rw [step, fst_pair _ _, snd_pair _ _, fst_pair _ _, snd_pair _ _]

theorem fold_length (S R N j : PTm n) : Γ ⊢[PRAAx] length (fold S R N j) ≐ succ N := by
  ipra_cases zero_or_succ j as [h0, hs]
  · ipra_rw [h0, fold_zero S R N, zeros_length _]
  · ipra_rw [hs, fold_succ S R N _]; unfold update; exact added_length _ _ _

theorem fold_coefficient_succ (S R N j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] entry (fold S R N (succ j)) i ≐
      qadd (entry (fold S R N j) i) (entry (contribution S R N j) i) := by
  ipra_rw [fold_succ S R N j]; unfold update; exact added_lookup _ _ _ _ hi

theorem fold_coefficient_canonical (S R N j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] canonical (entry (fold S R N j) i) := by
  ipra_cases zero_or_succ j as [h0, hs] with [hi]
  · ipra_rw [h0, fold_zero S R N, zeros_lookup _ _ hi]; exact qzero_canonical
  · ipra_rw [hs, fold_coefficient_succ S R N _ i hi]; exact qadd_canonical _ _

theorem fold_evaluation_step (S R N j y : PTm n) (hj : Γ ⊢[PRAAx] le j N)
    (ih : Γ ⊢[PRAAx] evaluate (fold S R N j) y ≐ residualSum S R j y) :
    Γ ⊢[PRAAx] evaluate (fold S R N (succ j)) y ≐ residualSum S R (succ j) y := by
  ipra_rw [fold_succ S R N j]; unfold update
  ipra_rw [added_evaluation _ _ _ _ (fold_length S R N j) (contribution_length S R N j hj),
    ih, contribution_evaluation S R N j y, residual_sum_succ S R j y]

theorem fold_evaluation (S R N j y : PTm n) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] evaluate (fold S R N j) y ≐ residualSum S R j y := by
  ipra_induct_upto j using [GaussianRationalHorner.subst_evaluate, subst_fold,
      GaussianDeflationTelescoping.subst_residualSum]
  · ipra_rw [fold_zero S R N, zeros_evaluation _ _, residual_sum_zero S R y]
  · ipra_step [ih, hlt] with [hj]
    exact fold_evaluation_step _ _ _ _ _ (by ipra_le! with [hlt, hj]) ih

def difference (step : PR 3) (C N e f : PTm n) : PTm n :=
  subCoefficients C (polynomial (roots step C N e f N) N) (succ N)
def result (step : PR 3) (C N e f : PTm n) : PTm n :=
  fold (roots step C N e f N) (residuals step C N e f) N N

ipra_subst difference
ipra_subst result

theorem exact_evaluation (step : PR 3) (C N e f y : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hM : Γ ⊢[PRAAx] entry C zero ≐ qone) :
    Γ ⊢[PRAAx] evaluate (difference step C N e f) y ≐ evaluate (result step C N e f) y := by
  unfold difference result
  ipra_rw [difference_evaluation _ _ _ _ hC (polynomial_length _ _),
    telescoping_evaluation step C N e f y hC hM, fold_evaluation _ _ _ _ _ (le_refl N)]

theorem coefficient_identity (step : PR 3) (C N e f i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hM : Γ ⊢[PRAAx] entry C zero ≐ qone) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] entry (difference step C N e f) i ≐ entry (result step C N e f) i := by
  have grid : Γ ⊢[PRAAx] gridEqual (difference step C N e f) (result step C N e f) N := by
    ipra_enter [_hx] with [hC, hM] using [subst_difference, subst_result]
    exact exact_evaluation step _ _ _ _ (gridPoint (var 0)) hC hM
  have bound : Γ ⊢[PRAAx] lt i (succ N) := by ipra_le! with [hi]
  have left : Γ ⊢[PRAAx] canonical (entry (difference step C N e f) i) :=
    GaussianRationalHorner.canonical_congr (sub_lookup _ _ _ _ bound) (qsub_canonical _ _)
  have same := coefficient_recode_equal _ _ _ _ (sub_length _ _ _) (fold_length _ _ _ _) grid hi
  ipra_rw [← recode_eq _ left, same, recode_eq _ (fold_coefficient_canonical _ _ _ _ _ bound)]

theorem actual_residual_polynomial_identity_closed (step : PR 3) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (length (var 0) ≐ succ (var 1) ⟶ entry (var 0) zero ≐ qone ⟶ le (var 4) (var 1) ⟶
        entry (difference step (var 0) (var 1) (var 2) (var 3)) (var 4) ≐
        entry (result step (var 0) (var 1) (var 2) (var 3)) (var 4)) :=
  closeUniv 5 (.impI (.impI (.impI (coefficient_identity step _ _ _ _ _
    Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

theorem actual_factorization_telescoping_closed (step : PR 3) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (length (var 0) ≐ succ (var 1) ⟶ entry (var 0) zero ≐ qone ⟶ le (var 4) (var 1) ⟶
        entry (subCoefficients (var 0)
          (GaussianApproximateFactorization.productPolynomial step (var 0) (var 1) (var 2) (var 3))
          (succ (var 1))) (var 4) ≐
        entry (result step (var 0) (var 1) (var 2)
          (GaussianFactorParameters.toleranceDenominator (var 0) (var 1) (var 3))) (var 4)) :=
  closeUniv 5 (.impI (.impI (.impI (coefficient_identity step _ _ _ _ _
    Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianDeflationResidualPolynomial
