import IPRADerivations.Algebra.FiniteSeries.WordDegreeBounds

/-! # Scale the homogeneous pieces of a packed series

The weight program takes the degree and a parameter. The two
specializations use the degree and its complement in the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def degreeWeightData (q F d U A x : PTm n) :=
  pairT (pairT q F) (pairT (wordBlock d U) (pairT A x))
omit [Coefficients] in
ipra_subst degreeWeightData [subst_wordBlock]

def degreeWeightBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let c := sndT b
  coeffScale (fstT a) (sndT a) (inst2 f (quo (var 0) (fstT b)) (sndT c))
    (entry (fstT c) (var 0))

def degreeWeights (f : PTm 2) (q F d U A x : PTm n) :=
  sequence (degreeWeightBody f) (wordLength d U) (degreeWeightData q F d U A x)
omit [Coefficients] in
ipra_subst degreeWeights [subst_sequence,subst_wordLength,subst_degreeWeightData]

theorem degree_weight_at (f : PTm 2) (q F d U A x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (degreeWeights f q F d U A x) i ≐
      coeffScale q F (inst2 f (quo i (wordBlock d U)) x) (entry A i) := by
  refine (sequence_decode (degreeWeightBody f) hi).eqTrans ?_
  ipra_eval [degreeWeightBody,degreeWeightData,subst_coeffScale,subst_inst2,subst_entry,quo]
  have data := snd_pair (Γ := Γ) (pairT q F) (pairT (wordBlock d U) (pairT A x))
  have h := congrInst2 f (congrAp2 quoF (.eqRefl i) data.fstE) data.sndE.sndE
  ipra_rw [h.eqSymm] using [subst_coeffScale]

theorem degree_weights_support (f : PTm 2) (q F d U A x : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) A) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U)
      (degreeWeights f q F d U A x) := by
  unfold jetSupport
  ipra_enter [hi,out] with [hA] using [subst_jetSupport,subst_degreeWeights,subst_wordLength,subst_inst2]
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (scalar_right_congr _ _ _ (jet_support_at _ _ _ _ _ _ _ hA hi out)).eqTrans
    (scalar_zero_vec _ _ _)

def wordDilation (q F d U p A : PTm n) :=
  degreeWeights (pw (var 1) (var 0)) q F d U A p
omit [Coefficients] in
ipra_subst wordDilation [subst_degreeWeights]

def wordBalance (q F d U p A : PTm n) :=
  degreeWeights (pw (sndT (var 1)) (monus (fstT (var 1)) (var 0))) q F d U A (pairT d p)
omit [Coefficients] in
ipra_subst wordBalance [subst_degreeWeights]

theorem word_dilation_at (q F d U p A i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (wordDilation q F d U p A) i ≐
      coeffScale q F (pw p (quo i (wordBlock d U))) (entry A i) := by
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  ipra_eval [pw,subst_coeffScale]

theorem word_balance_at (q F d U p A i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (wordBalance q F d U p A) i ≐
      coeffScale q F (pw p (monus d (quo i (wordBlock d U)))) (entry A i) := by
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  ipra_eval [pw,subst_coeffScale]

#print axioms degree_weight_at
#print axioms degree_weights_support
#print axioms word_dilation_at
#print axioms word_balance_at

end LeanProofs.IPRA.Algebra.FiniteSeries
