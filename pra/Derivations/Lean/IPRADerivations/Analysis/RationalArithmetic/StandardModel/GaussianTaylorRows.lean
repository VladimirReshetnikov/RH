import IPRADerivations.Foundations.RealizerComposition
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticDivision
import IPRADerivations.Analysis.RationalArithmetic.StandardModel.StandardGaussianFiniteFolds
import IPRADerivations.Analysis.Complex.GaussianGridRootBudget

/-!
# Descending Gaussian rows for a scheduled coefficient evaluator

The fold uses the evaluator as a compile-time PR function. The ordinary
reading assigns each returned index its original polynomial degree.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.RealizerComposition (ap4 subst_ap4)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open GaussianRationalHorner (canonical canonical_congr evaluate)
open GaussianRationalSyntheticDivision (canonicalCoefficients)
open StandardArithmetic (eval_eq_single holds_lt eval_monus eval_succ)
open StandardGaussian (readGaussian readGaussian_subst)
open StandardGaussianFiniteFolds (bufferPolynomial prefix_coefficient_inside prefix_coefficient_outside
  read_eq_of_value_eq eval_numeral read_evaluate)
open GaussianGridRootBudget (coeff_shifted_zero eval_shifted_eq_eval_centered)
open FiniteCauchyApproximation (shifted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Fixed parameters shared by all rows of a descending coefficient sequence. -/
def data (N q J s : PTm n) : PTm n := pairT (pairT N q) (pairT J s)

ipra_subst data

/-- The row of degree (N-1-i), evaluated by the supplied PR code. -/
def row (F : PR 4) (N q J s i : PTm n) : PTm n :=
  ap4 F q J s (monus N (succ i))

def body (F : PR 4) : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  row F (fstT x) (sndT x) (fstT y) (sndT y) (var 0)

def table (F : PR 4) (N q J s : PTm n) : PTm n := sequence (body F) N (data N q J s)

ipra_subst row [subst_ap4, PTm.subst_monus, ConciseIPRA.PTm.subst_succ]
ipra_subst table

theorem body_at (F : PR 4) (N q J s i : PTm n) : Γ ⊢[PRAAx]
    inst2 (body F) i (data N q J s) ≐ row F N q J s i := by
  have hx : Γ ⊢[PRAAx] fstT (data N q J s) ≐ pairT N q := fst_pair _ _
  have hy : Γ ⊢[PRAAx] sndT (data N q J s) ≐ pairT J s := snd_pair _ _
  simp only [inst2,body,subst_row,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (row F (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst hx).eqTrans (fst_pair N q), (congrSnd hx).eqTrans (snd_pair N q),
      (congrFst hy).eqTrans (fst_pair J s), (congrSnd hy).eqTrans (snd_pair J s), .eqRefl _]

theorem table_length (F : PR 4) (N q J s : PTm n) : Γ ⊢[PRAAx] length (table F N q J s) ≐ N :=
  sequence_length _ _ _

theorem lookup (F : PR 4) (N q J s i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (table F N q J s) i ≐ row F N q J s i :=
  (sequence_decode (body F) hi).eqTrans (body_at F N q J s i)

/-- Reversing a stored degree recovers the coefficient requested from the evaluator. -/
theorem lookup_degree (F : PR 4) (N q J s j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (table F N q J s) (monus N (succ j)) ≐ ap4 F q J s j := by
  let i := monus N (succ j)
  have hs : Γ ⊢[PRAAx] succ i+j ≐ N :=
    (AnalyticNumberTheory.Totatives.split_lt hj).eqSymm
  have hi : Γ ⊢[PRAAx] lt i N :=
    le_congr (.eqRefl _) hs (le_add_right (succ i) j)
  have he : Γ ⊢[PRAAx] monus N (succ i) ≐ j :=
    (congrMonus hs.eqSymm (.eqRefl _)).eqTrans (add_monus' _ _)
  refine (lookup F N q J s i hi).eqTrans ?_
  unfold row
  ipra_congr (ap4 F (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl _, .eqRefl _, .eqRefl _, he]

/-- The encoder supplies canonical entries for every application of its PR function. -/
def canonicalEvaluator (F : PR 4) : Prop :=
  ∀ {d : ℕ} {Δ : List (Fm PTm d)} (q J s j : PTm d),
    Δ ⊢[PRAAx] canonical (ConciseIPRA.PTm.app F ![q,J,s,j])

theorem entry_canonical (F : PR 4) (hF : canonicalEvaluator F) (N q J s i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] canonical (entry (table F N q J s) i) :=
  canonical_congr (lookup F N q J s i hi) (hF q J s (monus N (succ i)))

theorem table_canonical (F : PR 4) (hF : canonicalEvaluator F) (N q J s : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (table F N q J s) := by
  unfold canonicalCoefficients
  ipra_enter [hi] using [subst_table]
  exact entry_canonical F hF _ _ _ _ (var 0)
    (lt_congr (.eqRefl _) (table_length F _ _ _ _) hi)

theorem table_canonical_of_at (F : PR 4) (f : ∀ {d : ℕ}, PTm d → PTm d → PTm d → PTm d → PTm d)
    (hat : ∀ {d : ℕ} {Δ : List (Fm PTm d)} (q J s j : PTm d),
      Δ ⊢[PRAAx] ConciseIPRA.PTm.app F ![q,J,s,j] ≐ f q J s j)
    (hcan : ∀ {d : ℕ} {Δ : List (Fm PTm d)} (q J s j : PTm d),
      Δ ⊢[PRAAx] canonical (f q J s j))
    (N q J s : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (table F N q J s) :=
  table_canonical F (fun q' J' s' j' => canonical_congr (hat q' J' s' j') (hcan q' J' s' j')) N q J s

/-- Ordinary complex value of a scheduled coefficient code. -/
noncomputable def readCoefficient (F : PR 4) (q J s j : ℕ) : ℂ :=
  readGaussian (ConciseIPRA.PTm.app F ![var 0,var 1,var 2,var 3]) ![q,J,s,j]

/-- Read a coefficient applied to arbitrary terms in the current environment. -/
theorem read_app (F : PR 4) (q J s j : PTm n) (e : Fin n → ℕ) :
    readGaussian (ConciseIPRA.PTm.app F ![q,J,s,j]) e =
      readCoefficient F (termValue q e) (termValue J e) (termValue s e) (termValue j e) := by
  let σ : Fin 4 → PTm n := ![q,J,s,j]
  have h := readGaussian_subst (ap4 F (var 0) (var 1) (var 2) (var 3)) σ e
  have he : (fun i => termValue (σ i) e) =
      ![termValue q e,termValue J e,termValue s e,termValue j e] := by
    funext i
    fin_cases i <;> rfl
  rw [subst_ap4,he] at h
  exact h

theorem read_row (F : PR 4) (N q J s i : PTm n) (e : Fin n → ℕ) :
    readGaussian (row F N q J s i) e =
      readCoefficient F (termValue q e) (termValue J e) (termValue s e)
        (termValue N e-(termValue i e+1)) := by
  rw [row,ap4,read_app,eval_monus,eval_succ]

theorem read_entry (F : PR 4) (N q J s i : PTm n) (e : Fin n → ℕ) (hi : termValue i e < termValue N e) :
    readGaussian (entry (table F N q J s) i) e =
      readCoefficient F (termValue q e) (termValue J e) (termValue s e)
        (termValue N e-(termValue i e+1)) := by
  have h := eval_eq_single e ((holds_lt _ _ e).2 hi) (lookup F N q J s i Prf.hyp0)
  rw [read_eq_of_value_eq e h,read_row]

/-- Polynomial represented by the actual descending buffer. -/
theorem bufferPolynomial_eq (F : PR 4) (N q J s : PTm n) (e : Fin n → ℕ) :
    bufferPolynomial (table F N q J s) e =
      shifted (readCoefficient F (termValue q e) (termValue J e) (termValue s e))
        0 (termValue N e) := by
  ext j
  unfold bufferPolynomial
  rw [StandardArithmetic.eval_eq e (table_length F N q J s),coeff_shifted_zero]
  by_cases hj : j < termValue N e
  · rw [ite_eq_left hj,prefix_coefficient_inside _ _ _ _ hj]
    have hindex : termValue (num (termValue N e-1-j)) e < termValue N e := by
      rw [eval_numeral]
      omega
    rw [read_entry _ _ _ _ _ _ e hindex,eval_numeral]
    congr 1
    omega
  · rw [ite_eq_right hj,prefix_coefficient_outside _ _ _ _ (Nat.le_of_not_gt hj)]

/-- Reading the Horner result at a centered argument agrees with evaluating
the shifted polynomial in the original coordinate. -/
theorem read_evaluation (c : ℂ) (F : PR 4) (N q J s x : PTm n) (e : Fin n → ℕ) :
    readGaussian (evaluate (table F N q J s) x) e =
      (shifted (readCoefficient F (termValue q e) (termValue J e) (termValue s e))
        c (termValue N e)).eval (readGaussian x e + c) := by
  rw [read_evaluate,bufferPolynomial_eq,eval_shifted_eq_eval_centered _ c,add_sub_cancel_right]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorRows
