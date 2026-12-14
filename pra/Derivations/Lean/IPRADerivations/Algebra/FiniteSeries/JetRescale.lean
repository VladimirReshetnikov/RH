import IPRADerivations.Algebra.FiniteSeries.JetEvaluation
import IPRADerivations.Algebra.FiniteSeries.WordRescale

/-! # Two rescalings of a univariate jet

An integer p acts on coefficient i by the natural scalar p^i.
A coefficient z acts by multiplication with z^i in the algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetDilationBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  coeffScale (fstT a) (sndT a) (pw (fstT b) (var 0)) (entry (sndT b) (var 0))

def jetDilation (q F N p A : PTm n) :=
  sequence jetDilationBody N (pairT (pairT q F) (pairT p A))
omit [Coefficients] in
ipra_subst jetDilation [subst_sequence]

theorem jet_dilation_at (q F N p A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetDilation q F N p A) i ≐ coeffScale q F (pw p i) (entry A i) := by
  refine (sequence_decode jetDilationBody hi).eqTrans ?_
  ipra_eval [jetDilationBody,subst_coeffScale,pw,subst_entry]

def jetRescaleBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let u := sndT (var 1)
  let P := coeffPower (fstT a) (sndT a) (fstT b) (sndT b) (fstT u) (var 0)
  coeffMul (fstT a) (sndT a) (fstT b) (sndT b) P (entry (sndT u) (var 0))

def jetRescale (q F R S N z A : PTm n) :=
  sequence jetRescaleBody N (pairT (pairT (pairT q F) (pairT R S)) (pairT z A))
omit [Coefficients] in
ipra_subst jetRescale [subst_sequence]

theorem jet_rescale_at (q F R S N z A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetRescale q F R S N z A) i ≐
      coeffMul q F R S (coeffPower q F R S z i) (entry A i) := by
  refine (sequence_decode jetRescaleBody hi).eqTrans ?_
  ipra_eval [jetRescaleBody,subst_coeffMul,subst_coeffPower,subst_entry]

#print axioms jet_dilation_at
#print axioms jet_rescale_at

end LeanProofs.IPRA.Algebra.FiniteSeries
