import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaMeshZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaIsolated

/-! A single iPRA formula for the simple zero of unweighted
sigma. Every mesh represents the same zero. Every nonzero step
in the stated neighborhood has a computed reciprocal. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSimpleZero

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode subst_decode)
open GaussianNameArithmetic (multiplyF multiplyData subst_multiplyData)
open GaussianNameEquivalence (crossEquivalent subst_crossEquivalent)
open GaussianNameReciprocal (nameF nameData apart subst_apart subst_nameData)
open GaussianNameRingLaws (zeroF oneF)
open TerminalVacuumJacobiSigmaChartModulus (allowed subst_allowed subst_sigma subst_stepData subst_weight subst_radius)
open TerminalVacuumJacobiSigmaChartRate (radius)
open TerminalVacuumJacobiSigmaIsolated (budget height sigma_reciprocal sigma_apart)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaPunctured (bound)
open TerminalVacuumJacobiSigmaUnweightedModulus (unitDerivative derivative_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst bound [GaussianNameBounds.subst_U]
ipra_subst budget [GaussianRootSchedule.subst_binaryLength]
ipra_subst height

def vanishes (d H : PTm n) : Fm PTm n := .all
  (le one (var 0) ⟶ crossEquivalent sigmaF zeroF
    (sigma (var 0) (Syn.shift d) (Syn.shift H) (ZT.ofNat zero) (ZT.ofNat zero)) zero)

def invertible (d H x : PTm n) : Fm PTm n :=
  let u := decode (fstT (sndT x))
  let v := decode (sndT (sndT x))
  let y := sigma (fstT x) d H u v
  let h := height (fstT x) d H u v
  apart sigmaF h y ⋏ crossEquivalent (multiplyF sigmaF (nameF sigmaF)) oneF
    (multiplyData sigmaF (nameF sigmaF) y (nameData h y)) y

def isolated (d H : PTm n) : Fm PTm n := .all
  (allowed (Syn.shift (radius d H one)) (var 0) ⟶ invertible (Syn.shift d) (Syn.shift H) (var 0))

def simpleZero (d H : PTm n) := vanishes d H ⋏ unitDerivative d H ⋏ isolated d H

ipra_subst invertible

theorem at_origin (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] vanishes d H := by
  unfold vanishes
  ipra_enter [hm] with [hd] using [subst_crossEquivalent,subst_sigma,ZT.subst_ofNat]
  exact TerminalVacuumJacobiSigmaMeshZero.sigma_zero _ _ _ _ hm hd

theorem punctured (d H : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] isolated d H := by
  unfold isolated
  ipra_enter [h] with [hd,hH] using [subst_allowed,subst_radius,subst_invertible]
  ipra_scope x sh Δ shifting [d,H]
  exact .andI (sigma_apart (fstT x) d' H' _ _ h.andE₁ hd hH h.andE₂.andE₁ h.andE₂.andE₂)
    (sigma_reciprocal (fstT x) d' H' _ _ h.andE₁ hd hH h.andE₂.andE₁ h.andE₂.andE₂)

theorem simple_zero (d H : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] simpleZero d H :=
  .andI (at_origin d H hd) (.andI (derivative_one d H hd hH) (punctured d H hd hH))

#print axioms at_origin
#print axioms punctured
#print axioms simple_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSimpleZero
