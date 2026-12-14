import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftBasis
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Evaluating a packed polynomial at a monic packet element

Read the F coefficients of A as natural scalars and sum their multiples
of the powers of X in the target packet. The two packet widths can differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def monicEvalTerm : PTm 2 :=
  let qJ := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let XA := fstT (sndT (var 1))
  scalarVector (fstT qJ) (sndT qJ) (entry (sndT XA) (var 0))
    (monicPower (fstT qJ) (sndT qJ) (fstT rs) (sndT rs) (fstT XA) (var 0))

theorem monic_eval_term (q J r s X A i : PTm n) :
    Γ ⊢[PRAAx] inst2 monicEvalTerm i (crossData q J r s X A zero) ≐
      scalarVector q J (entry A i) (monicPower q J r s X i) := by
  ipra_eval [monicEvalTerm,crossData,subst_scalarVector,subst_entry,subst_monicPower]

def monicEval (q J r s X F A : PTm n) :=
  residueVectorSumFold monicEvalTerm q J F (crossData q J r s X A zero)
ipra_subst monicEval [subst_residueVectorSumFold,subst_crossData]

def monicEvalData (q J r s X F : PTm n) := pairT (pairT (pairT q J) (pairT r s)) (pairT X F)
ipra_subst monicEvalData

def monicEvalBody : PTm 2 :=
  let qJ := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let XF := sndT (var 1)
  monicEval (fstT qJ) (sndT qJ) (fstT rs) (sndT rs) (fstT XF) (sndT XF) (var 0)

theorem monic_eval_at (q J r s X F A : PTm n) :
    Γ ⊢[PRAAx] inst2 monicEvalBody A (monicEvalData q J r s X F) ≐ monicEval q J r s X F A := by
  ipra_eval [monicEvalBody,monicEvalData,subst_monicEval]

theorem monic_eval_congr (q J r s X F : PTm n) {A B : PTm n} (eq : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] monicEval q J r s X F A ≐ monicEval q J r s X F B := by
  ipra_rw [eq] using [subst_monicEval]

theorem monic_eval_zero (q J r s X F : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicEval q J r s X F (digitRows q F zero) ≐ digitRows q J zero := by
  refine fold_zero monicEvalTerm _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_crossData,subst_digitRows]
  ipra_scope i sh Δ shifting [q,F]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates q' F') hi
  refine (monic_eval_term _ _ _ _ _ _ _).eqTrans (scalar_vector_dvd _ _ _ _ hq ?_)
  exact (congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)

theorem monic_eval_add (q J r s X F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicEval q J r s X F (sumVector q F A B) ≐
      sumVector q J (monicEval q J r s X F A) (monicEval q J r s X F B) := by
  refine fold_add monicEvalTerm monicEvalTerm monicEvalTerm _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_crossData,subst_sumVector]
  refine (monic_eval_term _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [sum_vector_at _ _ _ _ _ hi] using [subst_scalarVector]
  refine (coeff_scale_rem _ _ _ _ hq).eqSymm.eqTrans ?_
  exact (scalar_add_vec _ _ _ _ _ hq).eqTrans
    (sum_congr _ _ (monic_eval_term _ _ _ _ _ _ _).eqSymm (monic_eval_term _ _ _ _ _ _ _).eqSymm)

theorem monic_eval_scale (q J r s X F a A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicEval q J r s X F (scalarVector q F a A) ≐
      scalarVector q J a (monicEval q J r s X F A) := by
  refine Prf.eqSymm (fold_scale monicEvalTerm monicEvalTerm _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq] using [subst_crossData,subst_scalarVector]
  refine Prf.eqSymm ((monic_eval_term _ _ _ _ _ _ _).eqTrans ?_)
  ipra_rw [scalar_vector_at _ _ _ _ _ hi] using [subst_scalarVector]
  refine (coeff_scale_rem _ _ _ _ hq).eqSymm.eqTrans ?_
  exact (Coefficients.scale_mul _ _ _ _ _ hq).eqSymm.eqTrans
    (scalar_right_congr _ _ _ (monic_eval_term _ _ _ _ _ _ _).eqSymm)

theorem monic_eval_reduced (q J r s X F A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q J one (monicEval q J r s X F A) ≐ monicEval q J r s X F A :=
  (one_vec _ _ _).eqTrans (empty_add_fold monicEvalTerm _ _ _ _ hq)

#print axioms monic_eval_term
#print axioms monic_eval_at
#print axioms monic_eval_congr
#print axioms monic_eval_zero
#print axioms monic_eval_add
#print axioms monic_eval_scale
#print axioms monic_eval_reduced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
