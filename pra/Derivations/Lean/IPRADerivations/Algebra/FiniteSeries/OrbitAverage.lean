import IPRADerivations.Algebra.FiniteSeries.RescaleIteration
import IPRADerivations.Algebra.FiniteSeries.CharacterAverage
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear

/-! # Evaluating the weighted sum of the polynomial iterates

One integral substitution Y(Z z) = g(Y) represents every iterate.
The same finite sum can thus be computed in the outer variable
before substituting Y. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def orbitAverageBody : PTm 2 :=
  let x := fstT (var 1)
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let d := fstT (sndT x)
  let V := sndT (sndT x)
  let P := coeffPower (fstT a) (sndT a) (fstT b) (sndT b)
  let iter := rescaleIteration (fstT a) (sndT a) (fstT b) (sndT b)
  jetAct (fstT a) (sndT a) (fstT b) (sndT b) (succ d) (P V (var 0)) (iter d (sndT (var 1)) (var 0))

theorem orbit_average_body_at (q F R S d V g i : PTm n) :
    Γ ⊢[PRAAx] inst2 orbitAverageBody i (pairT (productData q F R S d V) g) ≐
      jetAct q F R S (succ d) (coeffPower q F R S V i) (rescaleIteration q F R S d g i) := by
  ipra_eval [orbitAverageBody,productData,subst_jetAct,subst_coeffPower,subst_rescaleIteration]

def orbitAverage (q F R S d V g m : PTm n) :=
  jetSum orbitAverageBody q F (succ d) m (pairT (productData q F R S d V) g)
omit [Coefficients] in
ipra_subst orbitAverage [subst_jetSum,subst_productData]

theorem eval_orbit_average (q F R S d Z V Y g m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (act : Γ ⊢[PRAAx] jetRescale q F R S (succ d) Z Y ≐ evalJet q F R S d (succ d) Y g) :
    Γ ⊢[PRAAx] evalJet q F R S d (succ d) Y (orbitAverage q F R S d V g m) ≐
      characterAverage q F R S (succ d) Z V Y m := by
  refine eval_jet_sum _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] with [hq,hF,hR,hd,low,act] using [subst_evalJet,subst_jetVanish,
    subst_jetRescale,subst_productData,subst_tripleData,pw]
  refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (orbit_average_body_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (eval_jet_act _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine Prf.eqTrans ?_ (character_average_body_at _ _ _ _ _ _ _ _ _).eqSymm
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (rescale_iteration _ _ _ _ _ _ _ _ _ hq hF hR hd low act).eqSymm

#print axioms orbit_average_body_at
#print axioms eval_orbit_average

end LeanProofs.IPRA.Algebra.FiniteSeries
