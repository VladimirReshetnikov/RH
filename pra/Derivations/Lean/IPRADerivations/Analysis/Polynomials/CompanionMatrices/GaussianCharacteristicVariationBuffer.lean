import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicReplacement

/-! # Polynomial realization of the sum of column variations

We keep the common coefficient width m+1 through all partial sums, including
the empty sum. In particular we can compare all entries on an evaluation grid. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalCharacteristicPolynomial (shiftedTable subst_shiftedTable)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalMonicReduction (zeros_canonical added_canonical canonical_coefficients_congr
  evaluate_congr)
open GaussianRationalPolynomialBuffers (zeros added zeros_length added_length zeros_evaluation
  added_evaluation)
open GaussianRationalSyntheticDivision (canonicalCoefficients qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t m : PTm n}

private def initial : PTm 1 := zeros (succ (sndT (sndT (var 0))))
private def step : PTm 3 :=
  let m := sndT (sndT (var 2))
  added (var 1) (replacement (fstT (var 2)) (fstT (sndT (var 2))) m (var 0)) (succ m)
private def prefixF := rec2 initial step
def bufferPrefix (A B m t : PTm n) := ap2 prefixF t (data A B m)
def buffer (A B m : PTm n) := bufferPrefix A B m m

ipra_subst bufferPrefix
ipra_subst buffer

theorem buffer_zero (A B m : PTm n) :
    Γ ⊢[PRAAx] bufferPrefix A B m zero ≐ zeros (succ m) := by
  refine (rec2_zero initial step (data A B m)).eqTrans ?_
  ipra_eval [initial,data]

theorem buffer_step (A B m t : PTm n) : Γ ⊢[PRAAx] bufferPrefix A B m (succ t) ≐
    added (bufferPrefix A B m t) (replacement A B m t) (succ m) := by
  refine (rec2_succ initial step t (data A B m)).eqTrans ?_
  ipra_eval [step,data]

theorem prefix_length (A B m t : PTm n) :
    Γ ⊢[PRAAx] length (bufferPrefix A B m t) ≐ succ m := by
  refine .orE (zero_or_succ t) ?_ ?_
  · exact (congrFst ((congrAp2 prefixF Prf.hyp0 (.eqRefl _)).eqTrans
      (buffer_zero _ _ _))).eqTrans (zeros_length _)
  · exact (congrFst ((congrAp2 prefixF Prf.hyp0 (.eqRefl _)).eqTrans
      (buffer_step _ _ _ _))).eqTrans (added_length _ _ _)

theorem buffer_length (A B m : PTm n) :
    Γ ⊢[PRAAx] length (buffer A B m) ≐ succ m := prefix_length _ _ _ _

theorem buffer_canonical (A B m : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (buffer A B m) := by
  refine .orE (zero_or_succ m) ?_ ?_
  · exact canonical_coefficients_congr ((congrAp2 prefixF Prf.hyp0 (.eqRefl _)).eqTrans
      (buffer_zero _ _ _)) (zeros_canonical _)
  · exact canonical_coefficients_congr ((congrAp2 prefixF Prf.hyp0 (.eqRefl _)).eqTrans
      (buffer_step _ _ _ _)) (added_canonical _ _ _)

theorem prefix_evaluation (A B z : PTm n) (ht : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] evaluate (bufferPrefix A B m t) z ≐ sum body t (data (shiftedTable A m z) B m) := by
  ipra_induct_upto t (trivial) using [subst_evaluate,subst_bufferPrefix,subst_sum,subst_data,subst_shiftedTable]
  · exact (evaluate_congr (buffer_zero _ _ _) (.eqRefl _)).eqTrans
      ((zeros_evaluation _ _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm)
  · ipra_step [ih,hi] with [ht] using [subst_evaluate,subst_bufferPrefix,subst_sum,subst_data,subst_shiftedTable]
    ipra_scope i sh Δ shifting [A,B,m,z]
    have d := replacement_evaluation A' B' z' (le_trans hi ht)
    exact (evaluate_congr (buffer_step _ _ _ _) (.eqRefl _)).eqTrans
      ((added_evaluation _ _ _ _ (prefix_length _ _ _ _) (replacement_length _ _ _ _)).eqTrans
        ((qadd_congr ih (d.eqTrans (body_at _ _ _ _).eqSymm)).eqTrans
          (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm))

theorem buffer_evaluation (A B m z : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer A B m) z ≐ variation (shiftedTable A m z) B m :=
  prefix_evaluation A B z (le_refl m)

#print axioms buffer_length
#print axioms buffer_canonical
#print axioms buffer_evaluation

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
