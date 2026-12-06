import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianPolynomialMultiplicationResidual
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalVariableHornerBudget

/-! # A finite size bound for the actual monic multiplication residual

The correction reads a Horner prefix of the original leading stage
values. Its existing finite Horner budget is independent of the root
sample and its precision.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialMultiplicationResidualBound

open_ipra
open GaussianPolynomialMonicCompanion (rowShape values monicValues)
open GaussianPolynomialMultiplicationMatrix (stage)
open GaussianPolynomialMultiplicationResidual
  (leadingValue subst_leadingValue correction subst_correction correction_zero correction_succ evaluationWithResidual
    stage_evaluation_with_residual)
open GaussianRationalHorner (evaluate horner qadd qmul qzero qmul_canonical horner_zero horner_succ)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power bounded_product bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive size_prefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "stageData" => GaussianPolynomialMultiplicationMatrix.data
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length

def leadingBody : PTm 2 := leadingValue (fstT (var 1)) (sndT (var 1)) (var 0)
def leadingRows (d x N : PTm n) : PTm n := Foundations.MasterCertificate.sequence leadingBody N (pairT d x)

ipra_subst leadingRows

theorem leading_rows_length (d x N : PTm n) : Γ ⊢[PRAAx] length (leadingRows d x N) ≐ N :=
  Foundations.MasterCertificate.sequence_length _ _ _

theorem leading_rows_at (d x N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (leadingRows d x N) j ≐ leadingValue d x j := by
  have row := Foundations.MasterCertificate.sequence_decode leadingBody (x := pairT d x) hj
  have read : Γ ⊢[PRAAx] inst2 leadingBody j (pairT d x) ≐ leadingValue d x j := by
    ipra_congr (leadingValue (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair d x, snd_pair d x, .eqRefl j] using [leadingBody, subst_leadingValue, inst2]
  exact row.eqTrans read

def correctionPrefix (d x y N j : PTm n) : Fm PTm n :=
  le j N ⟶ correction d x y j ≐ horner (leadingRows d x N) y j

ipra_subst correctionPrefix

theorem correction_horner_prefix (d x y N j : PTm n) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] correction d x y j ≐ horner (leadingRows d x N) y j := by
  let d₁ := Syn.shift d
  let x₁ := Syn.shift x
  let y₁ := Syn.shift y
  let N₁ := Syn.shift N
  have all : Γ ⊢[PRAAx] .all (correctionPrefix d₁ x₁ y₁ N₁ (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [d₁, x₁, y₁, N₁, subst_correctionPrefix]
    · exact .impI ((correction_zero d x y).eqTrans (horner_zero _ _).eqSymm)
    · refine .impI ?_
      let k : PTm (n+1) := var 0
      let Δ := le (succ k) N₁ :: correctionPrefix d₁ x₁ y₁ N₁ k :: Γ.map Fm.shift
      have step : Δ ⊢[PRAAx] lt k N₁ := Prf.hyp0
      have prev : Δ ⊢[PRAAx] correction d₁ x₁ y₁ k ≐ horner (leadingRows d₁ x₁ N₁) y₁ k :=
        .impE Prf.hyp1 (le_of_lt step)
      have point := (qmul_congr (.eqRefl y₁) prev).eqTrans (qmul_commutative _ _)
      exact (correction_succ d₁ x₁ y₁ k).eqTrans
        ((qadd_congr point (leading_rows_at d₁ x₁ N₁ k step).eqSymm).eqTrans (horner_succ _ _ _).eqSymm)
  have read : Γ ⊢[PRAAx] correctionPrefix d x y N j := by
    ipra_simpa_inst [subst_correctionPrefix, d₁, x₁, y₁, N₁] using all.allE j
  exact read.impE hj

theorem correction_bound (d x y N j R : PTm n) (hj : Γ ⊢[PRAAx] le j N) (hy : Γ ⊢[PRAAx] bounded y R one) :
    Γ ⊢[PRAAx] bounded (correction d x y j) (size (leadingRows d x N) R j) (denominator (leadingRows d x N)) :=
  bound_congr (correction_horner_prefix d x y N j hj).eqSymm (.eqRefl _) (.eqRefl _)
    (size_prefix _ _ _ _ hy (le_congr (.eqRefl _) (leading_rows_length d x N).eqSymm hj))

/-- A bound on the original monic polynomial's value at a sample gives
a genuine Euclidean error for the corresponding multiplication stage. -/
theorem approximate_stage_evaluation (F G m a c x y j N R A B : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (hj : Γ ⊢[PRAAx] le j N) (hy : Γ ⊢[PRAAx] bounded y R one)
    (hB : Γ ⊢[PRAAx] le one B) (hRoot : Γ ⊢[PRAAx] bounded (evaluate (monicValues F m x) y) A B) :
    let C := leadingRows (stageData F G m a c) x N
    Γ ⊢[PRAAx] distanceBounded (qmul (evaluate (values G m x) y) (power y j))
      (evaluate (values (stage F G m a c j) m x) y) (A*size C R j) (B*denominator C) := by
  intro C
  let r := correction (stageData F G m a c) x y j
  let v := qmul (evaluate (monicValues F m x) y) r
  let u := evaluate (values (stage F G m a c j) m x) y
  let w := qmul (evaluate (values G m x) y) (power y j)
  have exactValue : Γ ⊢[PRAAx] qadd u v ≐ w :=
    stage_evaluation_with_residual F G m a c x y j hm hF hG
  have residual := (qsub_congr exactValue.eqSymm (.eqRefl u)).eqTrans
    (qadd_sub_cancel u v (qmul_canonical _ _))
  have cap := correction_bound (stageData F G m a c) x y N j R hj hy
  exact bound_congr residual.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hB (denominator_positive C) hRoot cap)

end LeanProofs.IPRA.Analysis.GaussianPolynomialMultiplicationResidualBound
