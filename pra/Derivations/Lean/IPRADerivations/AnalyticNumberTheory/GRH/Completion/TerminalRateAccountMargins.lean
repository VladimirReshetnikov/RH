import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountShort
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePrimary

/-! Fit the supplemental columns and all four strict margins before choosing a rank. The two determinant comparisons now use only primary rows and the two scalar comparisons use the unraised radii. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalGeneratorMultiplier (caps)
open TerminalLatticeSample (Margins compile primarySide primaryChecks)
open TerminalRateBudget (scale scale_positive raw)
open TerminalRateCeiling (top bottom paid)
open TerminalRateExactFees (Arch)
open TerminalRateMargin (cap gap strict_cap)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def quote (D S q l : PTm 1) (c g v : ZT 1) : Arch := ⟨c,short D S q l,g,v⟩

def margins (a : Arch) (D k fill : PTm 1) : Margins :=
  let J := scale D k
  ⟨fill,cap J (raw k a.covolume),cap J (raw k a.short),
    top J (raw k a.gamma),bottom J (raw k a.gamma),top J (raw k a.volume),bottom J (raw k a.volume)⟩

def observations (f : Data 1) (L r u D fill : PTm 1) (a : Arch) :=
  let b := margins a D f.columns fill
  let d := compile f L r u
  primarySide r b d d.conjugate ⋏ primarySide r b d d.original ⋏
    caps d.gamma f.degree b.gammaNum b.gammaDen ⋏ caps d.volume f.degree b.volumeNum b.volumeDen

theorem primary (f : Data 1) (L r u D fill S q l : PTm 1) (c g v : ZT 1)
    (hd : Γ ⊢[PRAAx] le one D) :
    let a := quote D S q l c g v
    (Γ ⊢[PRAAx] observations f L r u D fill a) →
    (Γ ⊢[PRAAx] primaryChecks f L r (rates a D f.columns) (margins a D f.columns fill) S q l u) := by
  intro a h
  have hj := scale_positive D f.columns hd
  have hs := strict_cap _ (raw f.columns a.covolume) hj
  have ht := strict_cap _ (raw f.columns a.short) hj
  have hg := (paid _ (raw f.columns g) hj).andE₁.andE₂
  have hv := (paid _ (raw f.columns v) hj).andE₁.andE₂
  dsimp only [observations] at h
  ipra_rcases h as ⟨left,right,gamma,volume⟩
  refine .andI hs (.andI ht (.andI (short_paid D f.columns S q l hd)
    (.andI left (.andI right (.andI ?_ ?_)))))
  · exact .andI gamma (.andI hg (gap _ (raw f.columns g) hj))
  · exact .andI volume (.andI hv (gap _ (raw f.columns v) hj))

#print axioms primary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
