import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples
import IPRADerivations.Analysis.Exponential.FiniteSeries.ScalarSeries.ExponentialSeries
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! At the exact Taylor center the literal principal sample depends
only on a finite coprime harmonic head. The stored logarithm
observations vanish from this coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenterHead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (ofGaussian ofGaussian_canonical qmul qzero evaluate horner_succ)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GaussianRationalReciprocal (power_zero)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalFiniteSum (sum)
open PrincipalTaylorCoefficientProgram
  (classCode summand data body coefficient cutoff scheduledCoefficient body_at subst_classCode)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor)
open PrincipalTaylorScheduledTable
  (scheduledTable scheduled_table_at scheduled_length scheduled_lookup scheduled_canonical)
open StandardGaussianFiniteFolds (naturalPoint)
open GeneratedVertexNormSamples (principalValue values values_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual degree-zero head summand is the principal unit bit
divided by the integer power of its index. -/
def headTerm (q a m : PTm n) : PTm n := ofGaussian (classCode q m) (pw m a)

def headBody : PTm 2 := headTerm (fstT (var 1)) (sndT (var 1)) (succ (var 0))

def head (N q a : PTm n) : PTm n := sum headBody N (pairT q a)

ipra_subst headTerm [subst_classCode]
ipra_subst head

theorem head_body_at (q a i : PTm n) :
    Γ ⊢[PRAAx] inst2 headBody i (pairT q a) ≐ headTerm q a (succ i) := by
  simp only [headBody,inst2,subst_headTerm,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,ConciseIPRA.PTm.subst_succ]
  ipra_congr (headTerm (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair q a,snd_pair q a,.eqRefl _]

theorem summand_zero (p q a m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] summand p q a zero m ≐ headTerm q a m := by
  have hd : Γ ⊢[PRAAx] pw m a*Products.fact zero ≐ pw m a := by
    ipra_rw [ExponentialSeries.fact_zero']
    ipra_ring
  have hw : Γ ⊢[PRAAx] ofGaussian (classCode q m) (pw m a*Products.fact zero) ≐ headTerm q a m := by
    unfold headTerm
    ipra_rw [hd]
  exact (GaussianRationalSyntheticDivision.qmul_congr hw (power_zero _)).eqTrans
    (qmul_one_right _ (ofGaussian_canonical _ _ (pw_one_le hm a)))

/-- This exact identity holds for every finite cutoff and every
internal logarithm clock. -/
theorem coefficient_zero (N p q a : PTm n) : Γ ⊢[PRAAx] coefficient N p q a zero ≐ head N q a := by
  refine GaussianRationalFiniteSum.sum_congr_bounded body headBody N (data p q a zero) (pairT q a) ?_
  ipra_enter [_hi] using [PrincipalTaylorCoefficientProgram.subst_data, subst_pairT, ConciseIPRA.PTm.subst_zero]
  exact (body_at (var 0 : PTm (n+1)) _ _ _ zero).eqTrans
    ((summand_zero _ _ _ (succ (var 0)) (Common.one_le_succ _)).eqTrans (head_body_at _ _ (var 0)).eqSymm)

theorem scheduled_zero (q J s : PTm n) :
    Γ ⊢[PRAAx] scheduledCoefficient q J s zero ≐
      qmul (naturalPoint (monus (anchor J) one)) (head (cutoff J s) q (anchor J)) := by
  let N := cutoff J s
  let p := QuarticTaylorCoefficientProgram.logStage N zero (PrincipalTaylorCoefficientProgram.headStage J s)
  have h : Γ ⊢[PRAAx] PrincipalTaylorCoefficientProgram.headApprox q J s zero ≐ head N q (anchor J) :=
    coefficient_zero N p q (anchor J)
  have hz : Γ ⊢[PRAAx] monus one (eqb zero zero) ≐ zero := Common.eqb_compl_zero_of_eq (.eqRefl zero)
  unfold scheduledCoefficient
  ipra_gauss_eq with [h, hz]

/-- Centered Horner evaluation reads the actual scheduled constant row. -/
theorem principal_value_center (q J k : PTm n) :
    Γ ⊢[PRAAx] principalValue q J k qzero ≐
      qmul (naturalPoint (monus (anchor J) one)) (head (cutoff J (coefficientPrecisionFor q J k)) q (anchor J)) := by
  let N := termCountFor q J k
  let i := pred N
  let C := scheduledTable q J k
  have hN : Γ ⊢[PRAAx] N ≐ succ i := Common.pos_of_one_le (termCountFor_positive q J k)
  have hi : Γ ⊢[PRAAx] lt i N := by ipra_le! with [hN]
  have hL : Γ ⊢[PRAAx] length C ≐ N := scheduled_length q J k
  have hc := canonical_coefficient_at C i (scheduled_canonical q J k) (by
    ipra_rw [hL]
    exact hi)
  have eval : Γ ⊢[PRAAx] evaluate C qzero ≐ entry C i := by
    unfold evaluate
    ipra_rw [hL, hN, horner_succ C qzero i]
    ipra_gauss_eq with [hc]
  have coeff : Γ ⊢[PRAAx] scheduledCoefficient q J (coefficientPrecisionFor q J k) (monus N (succ i)) ≐
      scheduledCoefficient q J (coefficientPrecisionFor q J k) zero := by
    ipra_rw [← hN, monus_self N]
  have raw : Γ ⊢[PRAAx] principalValue q J k qzero ≐ evaluate C qzero := by
    unfold principalValue
    ipra_rw [scheduled_table_at q J k]
  exact raw.eqTrans (eval.eqTrans ((scheduled_lookup q J k i hi).eqTrans
    (coeff.eqTrans (scheduled_zero q J (coefficientPrecisionFor q J k)))))

theorem slot_zero_center (q J k : PTm n) :
    Γ ⊢[PRAAx] entry (values q J k qzero) zero ≐
      qmul (naturalPoint (monus (anchor J) one)) (head (cutoff J (coefficientPrecisionFor q J k)) q (anchor J)) :=
  (values_zero q J k qzero).eqTrans (principal_value_center q J k)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenterHead
