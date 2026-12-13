import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftNormalize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableDigit

/-! Evaluate the common interpolation weights on a monomial.
The exponent radix b and the number of interpolation nodes m are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open MinorLift (points subst_points)
open MonomialValue (monomial subst_monomial)
open GaussianRationalFiniteSum (subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (d F Q m b e : PTm n) := pairT (pairT d F) (pairT (pairT Q m) (pairT b e))
ipra_subst data

def termBody : PTm 2 :=
  let x := fstT (var 1)
  let y := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  qmul (MinorLift.weight (fstT x) (sndT x) (fstT y) (var 0))
    (monomial (points (sndT y) (fstT y) (var 0)) (fstT z) (fstT y) (sndT z))

def moment (d F Q m b e : PTm n) :=
  GaussianRationalFiniteSum.sum termBody (pw m Q) (data d F Q m b e)
ipra_subst moment

theorem term_at (d F Q m b e u : PTm n) :
    Γ ⊢[PRAAx] inst2 termBody u (data d F Q m b e) ≐
      qmul (MinorLift.weight d F Q u) (monomial (points m Q u) b Q e) := by
  ipra_eval [termBody,data,subst_qmul,MinorLift.subst_weight,subst_points,subst_monomial]

#print axioms term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
