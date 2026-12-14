import IPRADerivations.Algebra.FiniteSeries.LinearFrobenius
import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.RightProduct

/-! # A weighted family of linear forms and its Frobenius pairing -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rows of M are the coefficients, W their integer multiplicities.
Z is the common family of t series. -/
def pairingData (p F R S N t M Z W e : PTm n) :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT N t) (pairT (pairT M Z) (pairT W e)))
omit [Coefficients] in
ipra_subst pairingData

def weightedPair (p F R S N e a L : PTm n) :=
  jetScale p F N a (jetMul p F R S N (jetPower p F R S N L (pw p e)) L)
omit [Coefficients] in
ipra_subst weightedPair [subst_jetScale,subst_jetMul,subst_jetPower,pw]

def pairingBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := fstT (sndT (sndT (var 1)))
  let w := sndT (sndT (sndT (var 1)))
  weightedPair (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT w) (entry (fstT w) (var 0))
    (linearForm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (entry (fstT d) (var 0)) (sndT d))

theorem pairing_at (p F R S N t M Z W e h : PTm n) :
    Γ ⊢[PRAAx] inst2 pairingBody h (pairingData p F R S N t M Z W e) ≐
      weightedPair p F R S N e (entry W h) (linearForm p F R S N t (entry M h) Z) := by
  ipra_eval [pairingBody,pairingData,subst_weightedPair,subst_linearForm,subst_entry]

def formPairing (p F R S N t M Z W e m : PTm n) :=
  jetSum pairingBody p F N m (pairingData p F R S N t M Z W e)
omit [Coefficients] in
ipra_subst formPairing [subst_jetSum,subst_pairingData]

/-- Contribution of row h to the resolution at coordinate u. -/
def formContribution (p F R S N t M Z W e h u : PTm n) :=
  jetScale p F N (entry W h) (jetAct p F R S N
    (coeffPower p F R S (entry (entry M h) u) (pw p e))
    (linearForm p F R S N t (entry M h) Z))
omit [Coefficients] in
ipra_subst formContribution [subst_jetScale,subst_jetAct,subst_entry,subst_coeffPower,pw,subst_linearForm]

def contributionBody : PTm 2 :=
  let x := sndT (var 1)
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (sndT x)
  let d := fstT (sndT (sndT x))
  let w := sndT (sndT (sndT x))
  formContribution (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT d) (sndT d) (fstT w) (sndT w) (var 0) (fstT (var 1))

theorem contribution_at (p F R S N t M Z W e h u : PTm n) :
    Γ ⊢[PRAAx] inst2 contributionBody h (pairT u (pairingData p F R S N t M Z W e)) ≐
      formContribution p F R S N t M Z W e h u := by
  ipra_eval [contributionBody,pairingData,subst_formContribution]

def resolvedForm (p F R S N t M Z W e m u : PTm n) :=
  jetSum contributionBody p F N m (pairT u (pairingData p F R S N t M Z W e))
omit [Coefficients] in
ipra_subst resolvedForm [subst_jetSum,subst_pairingData]

#print axioms pairing_at
#print axioms contribution_at

end LeanProofs.IPRA.Algebra.FiniteSeries
