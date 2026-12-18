import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNonzero
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCoverUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleConstantQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLiveTargets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountMargins
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountRadius

/-! # One unit entry for both global corrections

Append a single coefficient list before the final basis segment.
Use this address for both multipliers, with zero logarithmic cost
at the infinite place. All finite twists can still vary by prime. -/

set_option autoImplicit false
set_option maxHeartbeats 395000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append stores_right stores_append)
open GaussianRationalMonicReduction (singleton)
open GaussianRationalReciprocal (bound_congr qone_bounded)
open RationalGaussianEmbedding (scalarOne embed_one)
open RationalMonicConstant (constant)
open RationalMonicQuotient (quotient)
open RationalPositiveCover (scalar_one_parts)
open RationalScalarRows (rows)
open TerminalGeneratorMultiplier (caps)
open TerminalLatticeCyclic (normalized)
open TerminalRateAccount (caps_of_log margins rates)
open TerminalRateCeiling (paid)
open TerminalRateExactFees (Arch)
open TerminalRateMargin (strict_cap)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (f : Data 1) (L tail r u : PTm 1)

def unitEntry :=
  let B := constant scalarOne f.degree
  quotient (rows (normalized f.generator f.degree) f.degree) B B f.degree

def withUnitEntry := append (append L (singleton (unitEntry f))) tail

def unitData : Data 1 := { f with gamma := length L, volume := length L }

def unitArch (c s : ZT 1) : Arch := ⟨c,s,ZT.ofNat zero,ZT.ofNat zero⟩

theorem unit_labels :
    let d := compile (unitData f L) (withUnitEntry f L tail) r u
    Γ ⊢[PRAAx] constantLabels d.gamma f.degree scalarOne :=
  constant_labels (m := f.degree) (F := normalized f.generator f.degree) (q := scalarOne)
    (j := length L) (L := withUnitEntry f L tail) f.generator u (stored_polynomial
    (stores_append tail (stores_right L (singleton (unitEntry f)))))

theorem unit_live (hm : Γ ⊢[PRAAx] le one f.degree) :
    let a := unitData f L
    let T := withUnitEntry f L tail
    Γ ⊢[PRAAx] liveEntries a T r (gammaIndex a T) (volumeIndex a T) := by
  have e := constant_label_at (unit_labels (Γ := Γ) f L tail r zero) hm
  have nz := RationalNonzero.ne_zero_of_nonzero scalarOne
    (le_congr (.eqRefl _) (scalar_one_parts (Γ := Γ)).andE₁.eqSymm (le_refl one))
  have h : Γ ⊢[PRAAx] neg (TerminalGeneratorProjection.target
      (compile (unitData f L) (withUnitEntry f L tail) r zero).gamma f.degree zero ≐
      GaussianRationalHorner.qzero) := .impI (nz.wk.impE (e.wk.eqSymm.eqTrans Prf.hyp0))
  exact live_of_targets (unitData f L) (withUnitEntry f L tail) r zero zero hm (.orI₂ h) h

variable (D fill : PTm 1) (c s : ZT 1)

def unitChecks :=
  let a := unitData f L
  let b := margins (unitArch c s) D f.columns fill
  let d := compile a (withUnitEntry f L tail) r u
  TerminalGeneratorFilling.filling f.filling f.rows f.coordinates fill ⋏
    side r b d d.conjugate ⋏ side r b d d.original

theorem unit_estimates (hm : Γ ⊢[PRAAx] le one f.degree) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] unitChecks f L tail r u D fill c s) :
    let a := unitData f L
    let A := unitArch c s
    Γ ⊢[PRAAx] estimates a (withUnitEntry f L tail) r (rates A D f.columns)
      (margins A D f.columns fill) u := by
  intro a A
  let J := TerminalRateBudget.scale D f.columns
  let e := TerminalRateBudget.raw f.columns (ZT.ofNat zero)
  let d := compile a (withUnitEntry f L tail) r u
  have hj := TerminalRateBudget.scale_positive D f.columns hd
  have bound : Γ ⊢[PRAAx] caps d.gamma f.degree one one :=
    (caps_iff_bound one one hm (unit_labels f L tail r u)).iffMpr
      (bound_congr embed_one.eqSymm (.eqRefl _) (.eqRefl _) qone_bounded)
  have val := caps_of_log d.gamma f.degree one one D f.columns (ZT.ofNat zero)
    hd (RationalLogarithmRate.under_one D hd) bound
  have cost := Prf.andI val (Prf.andI (paid J e hj).andE₁.andE₂ (TerminalRateMargin.gap J e hj))
  exact .andI h.andE₁ (.andI (strict_cap J (TerminalRateBudget.raw f.columns c) hj)
    (.andI (strict_cap J (TerminalRateBudget.raw f.columns s) hj)
      (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂ (.andI cost cost)))))

#print axioms unit_labels
#print axioms unit_live
#print axioms unit_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
