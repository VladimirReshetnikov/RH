import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.GaussianPolynomialMonicHornerReduction
import IPRADerivations.Core.BinderTactics

/-!
# The quotient of the polynomial-valued monic Horner fold

Notation: `F` is a list of `m` rows (Gaussian coefficient lists in `X`) standing for the monic
polynomial `F(Y) = Y^m + F_0·Y^(m−1) + … + F_(m−1)`; at a point `x` its specialization is the
Gaussian list `monicValues F m x`. The fold `GaussianPolynomialMonicHornerReduction.stage F H m a c j`
reads the rows `H_0, …, H_(j−1)` of `H` and keeps a remainder `R_j` of `Y`-degree `< m`: each
step is `R_(j+1) = Y·R_j − top(R_j)·F + H_j`, with `top(R_j)` the coefficient of `Y^(m−1)`.

The tree proves only the evaluation of the fold at the roots of `F`
(`GaussianPolynomialMonicHornerReduction.prefix_evaluation` assumes `F(x, y) = 0`). This module
supplies the quotient and the division identity at every point.

Proved, for arbitrary terms:

* `quotient F H m a c x L`: the list of length `L` whose `i`-th entry is `top(R_i)` at `x`;
  `quotient_lookup` reads it;
* `stage_decomposition`: for `j ≤ L` and every `y`,
  `H_≤j(y) = F(x, y)·Q_j(y) + R_j(x, y)`, where `H_≤j(y)` is the Horner prefix of length `j` of the
  specialized rows of `H` and `Q_j` the Horner prefix of length `j` of the quotient list;
* `full_decomposition`: the same at `j = L`, written with the evaluations of the full lists.

No hypothesis beyond `1 ≤ m` and the row shapes of `F` and `H`; no root of `F` is assumed.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsHornerQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate horner hornerF qzero qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianPolynomialMonicCompanion (rowShape row_shape_at companion values values_length
  values_lookup monicValues evaluation_congr values_congr)
open GaussianPolynomialMonicHornerReduction (stage stageF data stage_zero stage_succ stage_shape width)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode
  subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The quotient list -/

def quotientBody : PTm 2 :=
  evaluate (entry (ap2 stageF (var 0) (fstT (var 1))) zero) (sndT (var 1))

/-- The top coefficients of the successive remainders, specialized at `x`. -/
def quotient (F H m a c x L : PTm n) : PTm n := sequence quotientBody L (pairT (data F H m a c) x)

ipra_subst quotient

theorem quotient_length (F H m a c x L : PTm n) :
    Γ ⊢[PRAAx] length (quotient F H m a c x L) ≐ L := sequence_length _ _ _

theorem quotient_lookup (F H m a c x L i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (quotient F H m a c x L) i ≐ evaluate (entry (stage F H m a c i) zero) x := by
  refine (sequence_decode quotientBody hi).eqTrans ?_
  simp only [quotientBody, inst2, GaussianRationalHorner.subst_evaluate, subst_entry, subst_ap2,
    subst_fstT, subst_sndT, Syn.subst_var, ConciseIPRA.PTm.subst_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact evaluation_congr (entry_congr (congrAp2 stageF (.eqRefl _) (fst_pair _ _)) (.eqRefl _))
    (snd_pair _ _)

/-! ### One step of the fold -/

/-- The algebra of one step: from `P = F·Q + R` and `y·R = F·t + C` follows
`P·y + h = F·(Q·y + t) + (C + h)`. -/
theorem step_algebra (P f Q R t C h y : PTm n) (ih : Γ ⊢[PRAAx] P ≐ qadd (qmul f Q) R)
    (comp : Γ ⊢[PRAAx] qmul y R ≐ qadd (qmul f t) C) :
    Γ ⊢[PRAAx] qadd (qmul P y) h ≐ qadd (qmul f (qadd (qmul Q y) t)) (qadd C h) := by
  let A := qmul f (qmul Q y)
  let B := qmul f t
  have left : Γ ⊢[PRAAx] qmul P y ≐ qadd A (qadd B C) :=
    (qmul_congr ih (.eqRefl y)).eqTrans
      ((GaussianRationalPolynomialBuffers.distribute_right _ _ _).eqTrans
        (qadd_congr (GaussianReciprocalHorner.qmul_associative _ _ _)
          ((GaussianRationalPowerAlgebra.qmul_commutative R y).eqTrans comp)))
  have right : Γ ⊢[PRAAx] qmul f (qadd (qmul Q y) t) ≐ qadd A B :=
    GaussianRationalCoefficientScaling.qmul_add _ _ _
  exact (qadd_congr left (.eqRefl h)).eqTrans
    ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans
      ((qadd_congr (.eqRefl A) (GaussianRationalSumAlgebra.qadd_associative _ _ _)).eqTrans
        ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqSymm.eqTrans
          (qadd_congr right (.eqRefl _)).eqSymm)))

/-- The value of the next remainder: the companion step of `R_j` plus the incoming row. -/
theorem next_value (F H m a c j x y : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hIncoming : Γ ⊢[PRAAx] length (entry H j) ≐ succ a) :
    Γ ⊢[PRAAx] evaluate (values (stage F H m a c (succ j)) m x) y ≐
      qadd (evaluate (values (companion F (stage F H m a c j) m (width a c j) c) m x) y)
        (evaluate (entry H j) x) := by
  have shaped : Γ ⊢[PRAAx] GaussianPolynomialMultiplicationMatrix.stored
      (companion F (stage F H m a c j) m (width a c j) c) m (a+succ j*c) :=
    GaussianPolynomialMultiplicationMatrix.stored_congr (.eqRefl _) (.eqRefl _)
      (by unfold width; ipra_ring) (GaussianPolynomialMultiplicationMatrix.companion_stored _ _ _ _ _)
  exact (evaluation_congr (values_congr (stage_succ _ _ _ _ _ _) (.eqRefl _) (.eqRefl _))
    (.eqRefl _)).eqTrans
      (GaussianPolynomialConstantInjection.inject_evaluation _ _ _ _ _ _ _ hm (.andE₁ (.andE₂ shaped))
        hIncoming)

/-! ### The division identity of the fold -/

/-- **Division identity of the fold prefix.** For `j ≤ L`, at every point `y`, the Horner prefix of
length `j` of the specialized rows of `H` equals `F(x, y)` times the Horner prefix of the quotient
list plus the specialized remainder `R_j`. -/
theorem stage_decomposition (F H m a c L x y j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hH : Γ ⊢[PRAAx] rowShape H L a) (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] horner (values H L x) y j ≐
      qadd (qmul (evaluate (monicValues F m x) y) (horner (quotient F H m a c x L) y j))
        (evaluate (values (stage F H m a c j) m x) y) := by
  ipra_qfind_upto j with (horner (values (Syn.shift H) (Syn.shift L) (Syn.shift x)) (Syn.shift y) (var 0) ≐
    qadd (qmul (evaluate (monicValues (Syn.shift F) (Syn.shift m) (Syn.shift x)) (Syn.shift y))
      (horner (quotient (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift a) (Syn.shift c)
        (Syn.shift x) (Syn.shift L)) (Syn.shift y) (var 0)))
      (evaluate (values (stage (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift a) (Syn.shift c)
        (var 0)) (Syn.shift m) (Syn.shift x)) (Syn.shift y)))
  · have rest : Γ ⊢[PRAAx] evaluate (values (stage F H m a c zero) m x) y ≐ qzero :=
      (evaluation_congr (values_congr (stage_zero _ _ _ _ _) (.eqRefl _) (.eqRefl _)) (.eqRefl _)).eqTrans
        (GaussianPolynomialMonicHornerReduction.zero_rows_evaluation _ _ _ _)
    exact (GaussianRationalHorner.horner_zero _ _).eqTrans
      ((GaussianRationalSyntheticDivision.qzero_add _ GaussianRationalSyntheticDivision.qzero_canonical).eqSymm.eqTrans
        (qadd_congr ((GaussianRationalSyntheticDivision.qmul_zero_right _).eqSymm.eqTrans
          (qmul_congr (.eqRefl _) (GaussianRationalHorner.horner_zero _ _).eqSymm)) rest.eqSymm))
  · ipra_step [ih, hlt] with [hm, hF, hH, hj]
    have hj' := le_trans hlt hj
    let sF := Syn.shift F
    let sH := Syn.shift H
    let sm := Syn.shift m
    let sa := Syn.shift a
    let sc := Syn.shift c
    let sx := Syn.shift x
    let sy := Syn.shift y
    let i : PTm (n+1) := var 0
    have comp := GaussianPolynomialMonicCompanion.companion_evaluation sF (stage sF sH sm sa sc i) sm
      (width sa sc i) sc sx sy hm hF (stage_shape _ _ _ _ _ _)
    have step := step_algebra _ _ _ _ _ _ (evaluate (entry sH i) sx) sy ih comp
    exact (GaussianRationalHorner.horner_succ _ _ _).eqTrans
      ((qadd_congr (.eqRefl _) (values_lookup _ _ _ _ hj')).eqTrans
        (step.eqTrans (qadd_congr
          (qmul_congr (.eqRefl _)
            ((qadd_congr (.eqRefl _) (quotient_lookup _ _ _ _ _ _ _ _ hj').eqSymm).eqTrans
              (GaussianRationalHorner.horner_succ _ _ _).eqSymm))
          (next_value _ _ _ _ _ _ _ _ hm (row_shape_at _ _ _ _ hH hj')).eqSymm)))

/-- **Division identity of the full fold.** At every point `y`:
`H(x, y) = F(x, y)·Q(y) + R_L(x, y)` with `Q = quotient F H m a c x L` of length `L`. -/
theorem full_decomposition (F H m a c L x y : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hH : Γ ⊢[PRAAx] rowShape H L a) :
    Γ ⊢[PRAAx] evaluate (values H L x) y ≐
      qadd (qmul (evaluate (monicValues F m x) y) (evaluate (quotient F H m a c x L) y))
        (evaluate (values (stage F H m a c L) m x) y) :=
  (congrAp3 hornerF (values_length _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((stage_decomposition F H m a c L x y L hm hF hH (le_refl _)).eqTrans
      (qadd_congr (qmul_congr (.eqRefl _)
        (congrAp3 hornerF (quotient_length _ _ _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _))) (.eqRefl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsHornerQuotient
