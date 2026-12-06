import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianPolynomialMultiplicationMatrix
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-! # Exact residual of the original monic multiplication stages

At an approximate root, the companion recurrence retains one
explicit multiple of the monic polynomial value. The multiplier is
computed from the actual leading entries of the original stages.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialMultiplicationResidual

open_ipra
open GaussianPolynomialMonicCompanion
  (rowShape values values_congr evaluation_congr monicValues companion_evaluation subst_values subst_monicValues)
open GaussianPolynomialMultiplicationMatrix
  (stage stageF stage_shape stage_zero stage_succ normalized_values_evaluation multiply_power_step)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (evaluate qadd qmul qzero horner_canonical)
open GaussianRationalLinearProduct (qadd_commutative qadd_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power power_zero)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "stageData" => GaussianPolynomialMultiplicationMatrix.data

def leadingValue (d x j : PTm n) : PTm n := evaluate (Foundations.MasterCertificate.entry (ap2 stageF j d) zero) x
def correctionData (d x y : PTm n) : PTm n := pairT y (pairT x d)
def correctionBody : PTm 3 :=
  qadd (qmul (fstT (var 2)) (var 1)) (leadingValue (sndT (sndT (var 2))) (fstT (sndT (var 2))) (var 0))
def correctionF : PR 2 := rec2 qzero correctionBody
def correction (d x y j : PTm n) : PTm n := ap2 correctionF j (correctionData d x y)

ipra_subst leadingValue
ipra_subst correctionData
ipra_subst correction

theorem correction_zero (d x y : PTm n) : Γ ⊢[PRAAx] correction d x y zero ≐ qzero := by
  simpa only [correction, correctionF, GaussianRationalHorner.subst_qzero] using
    rec2_zero (Γ := Γ) (qzero : PTm 1) correctionBody (correctionData d x y)

theorem correction_succ (d x y j : PTm n) : Γ ⊢[PRAAx]
    correction d x y (succ j) ≐ qadd (qmul y (correction d x y j)) (leadingValue d x j) := by
  let C := correctionData d x y
  let r := correction d x y j
  have read : Γ ⊢[PRAAx] correction d x y (succ j) ≐
      qadd (qmul (fstT C) r) (leadingValue (sndT (sndT C)) (fstT (sndT C)) j) := by
    simpa only [r, C, correction, correctionF, correctionBody, subst_leadingValue, GaussianRationalHorner.subst_qadd,
      GaussianRationalHorner.subst_qmul, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inst3] using
      rec2_succ (Γ := Γ) (qzero : PTm 1) correctionBody j C
  have tail : Γ ⊢[PRAAx] sndT C ≐ pairT x d := snd_pair _ _
  have lx : Γ ⊢[PRAAx] fstT (sndT C) ≐ x := (congrFst tail).eqTrans (fst_pair _ _)
  have ld : Γ ⊢[PRAAx] sndT (sndT C) ≐ d := (congrSnd tail).eqTrans (snd_pair _ _)
  have head : Γ ⊢[PRAAx] leadingValue (sndT (sndT C)) (fstT (sndT C)) j ≐ leadingValue d x j := by
    ipra_congr (leadingValue (var 0) (var 1) (var 2) : PTm 3) with [ld, lx, .eqRefl j] using [subst_leadingValue]
  exact read.eqTrans (qadd_congr (qmul_congr (fst_pair _ _) (.eqRefl r)) head)

def evaluationWithResidual (F G m a c x y j : PTm n) : Fm PTm n :=
  qadd (evaluate (values (stage F G m a c j) m x) y)
    (qmul (evaluate (monicValues F m x) y) (correction (stageData F G m a c) x y j)) ≐
      qmul (evaluate (values G m x) y) (power y j)

ipra_subst evaluationWithResidual

private theorem evaluation_base (F G m a c x y : PTm n) :
    Γ ⊢[PRAAx] evaluationWithResidual F G m a c x y zero := by
  let z := evaluate (values G m x) y
  have left := (evaluation_congr (values_congr (stage_zero (Γ := Γ) F G m a c) (.eqRefl _) (.eqRefl _))
    (.eqRefl y)).eqTrans (normalized_values_evaluation G m x y)
  have right := (qmul_congr (Γ := Γ) (.eqRefl (evaluate (monicValues F m x) y))
    (correction_zero (stageData F G m a c) x y)).eqTrans (qmul_zero_right _)
  exact (qadd_congr left right).eqTrans
    ((qadd_zero_right z (horner_canonical _ _ _)).eqTrans
      ((GaussianReciprocalHorner.qmul_one_right z (horner_canonical _ _ _)).eqSymm.eqTrans
        (qmul_congr (.eqRefl _) (power_zero y).eqSymm)))

private theorem evaluation_step (F G m a c x y j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a)
    (ih : Γ ⊢[PRAAx] evaluationWithResidual F G m a c x y j) :
    Γ ⊢[PRAAx] evaluationWithResidual F G m a c x y (succ j) := by
  let d := stageData F G m a c
  let H := stage F G m a c j
  let Z := evaluate (monicValues F m x) y
  let u := evaluate (values H m x) y
  let v := evaluate (values (stage F G m a c (succ j)) m x) y
  let r := correction d x y j
  let l := leadingValue d x j
  have shape := stage_shape F G m a c j hG
  have next := evaluation_congr (values_congr (stage_succ (Γ := Γ) F G m a c j) (.eqRefl m) (.eqRefl x)) (.eqRefl y)
  have split : Γ ⊢[PRAAx] qmul y u ≐ qadd (qmul Z l) v :=
    (companion_evaluation F H m (GaussianPolynomialMultiplicationMatrix.bound a c j) c x y hm hF shape).eqTrans
      (qadd_congr (.eqRefl _) next.eqSymm)
  have move : Γ ⊢[PRAAx] qmul Z (qmul y r) ≐ qmul y (qmul Z r) :=
    (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (GaussianReciprocalHorner.qmul_associative _ _ _))
  have separated : Γ ⊢[PRAAx] qadd v (qmul Z (correction d x y (succ j))) ≐
      qadd (qadd (qmul Z l) v) (qmul y (qmul Z r)) := by
    have close := (qmul_congr (Γ := Γ) (.eqRefl Z) (correction_succ d x y j)).eqTrans (qmul_add Z (qmul y r) l)
    exact (qadd_congr (.eqRefl v) (close.eqTrans
      ((qadd_commutative _ _).eqTrans (qadd_congr (.eqRefl _) move)))).eqTrans
      ((qadd_associative _ _ _).eqSymm.eqTrans (qadd_congr (qadd_commutative _ _) (.eqRefl _)))
  exact separated.eqTrans ((qadd_congr split.eqSymm (.eqRefl _)).eqTrans
    ((qmul_add y u (qmul Z r)).eqSymm.eqTrans
      ((qmul_congr (.eqRefl y) ih).eqTrans (multiply_power_step _ _ _))))

/-- The original monic multiplication procedure retains exactly this
multiple of the polynomial at each independently sampled argument. -/
theorem stage_evaluation_with_residual (F G m a c x y j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) :
    Γ ⊢[PRAAx] evaluationWithResidual F G m a c x y j := by
  let Δ := Γ.map Fm.shift
  let sh (u : PTm n) := Syn.shift u
  have fs : Δ ⊢[PRAAx] rowShape (sh F) (sh m) (sh c) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianPolynomialMonicCompanion.subst_rowShape] using hF.shift
  have gs : Δ ⊢[PRAAx] rowShape (sh G) (sh m) (sh a) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianPolynomialMonicCompanion.subst_rowShape] using hG.shift
  have ms : Δ ⊢[PRAAx] le one (sh m) := Order.shift_one_le hm
  have all : Γ ⊢[PRAAx] .all (evaluationWithResidual (sh F) (sh G) (sh m) (sh a) (sh c) (sh x) (sh y) (var 0)) := by
    ipra_qfind [sh, subst_evaluationWithResidual]
    · exact evaluation_base F G m a c x y
    · exact evaluation_step (sh F) (sh G) (sh m) (sh a) (sh c) (sh x) (sh y) (var 0)
        ms.wk fs.wk gs.wk Prf.hyp0
  ipra_simpa_inst [subst_evaluationWithResidual, sh] using all.allE j

end LeanProofs.IPRA.Analysis.GaussianPolynomialMultiplicationResidual
