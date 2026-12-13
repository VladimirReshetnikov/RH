import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountLibrary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountMeasured

/-! Test gamma and volume on the final grid. Each bound can also be proved on the original coefficients by clearing the exact rational ceiling. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (OrbitSample fieldInput)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalLatticeSample (primarySide compile)
open TerminalRateBudget (scale raw)
open TerminalRateCeiling (top bottom)
open TerminalGeneratorMultiplier (caps)
open TerminalLatticeSample (get pool)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {s : Inputs} {t : PTm 1}
variable {p : OrbitSample s t}

def Exponents.atEntry (e : Exponents) (F m L u i D k : PTm 1) :=
  let a := raw k (e.price D)
  caps (get (pool F m L u) i) m (top (scale D k) a) (bottom (scale D k) a)

def entries (p : OrbitSample s t) (g v : Exponents) :=
  let f := p.data
  let D := unitCost p
  g.atEntry f.generator f.degree p.L p.u f.gamma D f.columns ⋏
  v.atEntry f.generator f.degree p.L p.u f.volume D f.columns

theorem entries_of_clears (g v : Exponents)
    (field : Γ ⊢[PRAAx] fieldInput p.data p.L p.r)
    (hd : Γ ⊢[PRAAx] le one (unitCost p))
    (hg : Γ ⊢[PRAAx] g.clears p.data.generator p.data.degree p.L p.data.gamma (unitCost p) p.data.columns)
    (hv : Γ ⊢[PRAAx] v.clears p.data.generator p.data.degree p.L p.data.volume (unitCost p) p.data.columns) :
    Γ ⊢[PRAAx] entries p g v := by
  have rank := (TerminalLatticeSample.source_of_field _ _ _ field).andE₂.andE₂
  have scalar := library_of_clears (Γ := Γ) p.data.generator p.data.degree p.L p.u
  exact .andI (scalar p.data.gamma _ _ g field.andE₁ rank hd hg)
    (scalar p.data.volume _ _ v field.andE₁ rank hd hv)

theorem entries_of_within (g v : Exponents)
    (field : Γ ⊢[PRAAx] fieldInput p.data p.L p.r)
    (hd : Γ ⊢[PRAAx] le one (unitCost p))
    (hg : Γ ⊢[PRAAx] g.within p.data.generator p.data.degree p.L p.data.gamma)
    (hv : Γ ⊢[PRAAx] v.within p.data.generator p.data.degree p.L p.data.volume) :
    Γ ⊢[PRAAx] entries p g v :=
  entries_of_clears g v field hd (clears_of_within _ _ _ _ _ _ _ hd hg)
    (clears_of_within _ _ _ _ _ _ _ hd hv)

def quoted (p : OrbitSample s t) (c : ZT 1) (g v : Exponents) : Prices :=
  ⟨c,g.price (unitCost p),v.price (unitCost p)⟩

def determinants (p : OrbitSample s t) (a : Prices) :=
  let b := margins (a.arch p) (unitCost p) p.a.columns p.margins.filling
  let d := compile p.data p.L p.r p.u
  primarySide p.r b d d.conjugate ⋏ primarySide p.r b d d.original

theorem measured_of_entries (c : ZT 1) (g v : Exponents) (e : Γ ⊢[PRAAx] entries p g v)
    (det : Γ ⊢[PRAAx] determinants p (quoted p c g v)) :
    Γ ⊢[PRAAx] (quoted p c g v).measured p :=
  .andI det.andE₁ (.andI det.andE₂ e)

theorem measured_iff (c : ZT 1) (g v : Exponents) :
    (quoted p c g v).measured p ∈ theory M x ↔
      entries p g v ∈ theory M x ∧ determinants p (quoted p c g v) ∈ theory M x :=
  ⟨fun w => ⟨w.2.2,w.1,w.2.1⟩,fun w => ⟨w.2.1,w.2.2,w.1⟩⟩

#print axioms entries_of_clears
#print axioms entries_of_within
#print axioms measured_of_entries
#print axioms measured_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
