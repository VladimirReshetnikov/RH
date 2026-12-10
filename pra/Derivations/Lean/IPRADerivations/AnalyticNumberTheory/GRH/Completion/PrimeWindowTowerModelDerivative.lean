import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDerivative
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalPolynomialEulerSlope

/-!
# The coefficient table of the derivative of a stored polynomial

For a coefficient table `C` of length `d+1` (a polynomial of degree at most `d`, coefficients in
descending order), `derivativeTable C d` is the coefficient table of length `d` whose entry `i` is
`(d - i)·C_i`.

* `derivative_table_length`: the length is `d`.
* `derivative_table_entry`: the entry `i < d` is `natScale (d - i) (entry C i)`.
* `derivative_table_evaluation`: at every Gaussian rational `z`,

      evaluate (derivativeTable C d) z = GaussianRationalHornerDerivative.evaluate C z,

  the value of the Horner derivative of `C`. The degree `d = 0` is included: both sides are zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate horner hornerF horner_succ horner_zero horner_canonical qadd
  qmul qzero)
open GaussianRationalSyntheticDivision (qadd_congr quotient quotient_length quotient_lookup)
open GaussianRationalNaturalScale (natScale natScale_congr natScale_one_canonical)
open GaussianRationalEulerCoefficients (euler euler_lookup rowBody row_at)
open PrincipalRightRawDerivative (derivative_eq_quotient_at_base)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The coefficient table of the derivative: the entry `i < d` is `(d - i)·C_i`. -/
def derivativeTable (C d : PTm n) : PTm n := sequence rowBody d (pairT C d)

ipra_subst derivativeTable [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence]

theorem derivative_table_length (C d : PTm n) :
    Γ ⊢[PRAAx] length (derivativeTable C d) ≐ d :=
  sequence_length _ _ _

theorem derivative_table_entry (C d i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (derivativeTable C d) i ≐ natScale (monus d i) (entry C i) :=
  (sequence_decode rowBody hi).eqTrans (row_at C d i)

private theorem same_euler_prefix (C d : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift d) ⟶
      entry (Syn.shift (derivativeTable C d)) (var 0) ≐ entry (Syn.shift (euler C d)) (var 0)) := by
  ipra_enter [live]
  simpa only [Syn.shift, subst_derivativeTable, GaussianRationalEulerCoefficients.subst_euler] using
    (derivative_table_entry (Syn.shift C) (Syn.shift d) (var 0) live).eqTrans
      (euler_lookup (Syn.shift C) (Syn.shift d) (var 0) (le_of_lt live)).eqSymm

private theorem positive_degree (C d z : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (derivativeTable C d) z ≐
      GaussianRationalHornerDerivative.evaluate C z :=
  let j := pred d
  let Q := quotient C z d
  have pos : Γ ⊢[PRAAx] d ≐ succ j := Common.pos_of_one_le hd
  have hj : Γ ⊢[PRAAx] lt j d := lt_congr (.eqRefl _) pos.eqSymm (le_refl _)
  ((congrAp3 hornerF (derivative_table_length C d) (.eqRefl _) (.eqRefl _)).eqTrans
    (GaussianRationalHorner.horner_congr_entries _ _ z d d (same_euler_prefix C d) (le_refl _))).eqTrans
    (((congrAp3 hornerF pos (.eqRefl _) (.eqRefl _)).eqTrans
      ((GaussianRationalPolynomialEulerSlope.horner_prefix C d z j (le_of_lt hj)).eqTrans
        (qadd_congr
          ((natScale_congr
            ((congrMonus pos (.eqRefl j)).eqTrans
              ((congrMonus (by ipra_ring : Γ ⊢[PRAAx] succ j ≐ j+one) (.eqRefl _)).eqTrans
                (add_monus' _ _)))
            (.eqRefl _)).eqTrans (natScale_one_canonical _ (horner_canonical _ _ _)))
          (.eqRefl _)))).eqTrans
      ((GaussianRationalLinearProduct.qadd_commutative _ _).eqTrans
        (((congrAp3 hornerF ((quotient_length C z d).eqTrans pos) (.eqRefl _) (.eqRefl _)).eqTrans
          ((horner_succ Q z j).eqTrans
            (qadd_congr (.eqRefl _) (quotient_lookup C z d j hj)))).eqSymm.eqTrans
          (derivative_eq_quotient_at_base C z d hC).eqSymm)))

/-- **The value of the derivative table.** For a table `C` of length `d+1`, the Horner value of
`derivativeTable C d` at `z` is the Horner derivative of `C` at `z`. -/
theorem derivative_table_evaluation (C d z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (derivativeTable C d) z ≐
      GaussianRationalHornerDerivative.evaluate C z :=
  .orE (zero_or_succ d)
    (((congrAp3 hornerF ((derivative_table_length C d).eqTrans Prf.hyp0) (.eqRefl _) (.eqRefl _)).eqTrans
      (horner_zero _ z)).eqTrans
      (GaussianRationalHornerDerivative.evaluate_constant C z
        (hC.wk.eqTrans (congrSucc Prf.hyp0))).eqSymm)
    (positive_degree C d z hC.wk
      (le_congr (.eqRefl _) (Prf.hyp0 : ((d ≐ succ (pred d))::Γ) ⊢[PRAAx] _).eqSymm
        (Common.one_le_succ (pred d))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelDerivative
