import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFillFit

/-! Use one coordinate matrix for both the nonzero minor and
the comparison with the conjugate data. The filling is only
used for its coefficient bound and injectivity. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open TerminalGeneratorReference (referenceClasses)
open TerminalReferenceGram (coordinates)
open TerminalGeneratorFilling (filling)
open TerminalGramProducer (Rates)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r : PTm 1) (b : Margins) (E V u i : PTm 1)

def filledLoss := a.coordinates*(b.filling*E)

def rawComparison :=
  let m := a.coordinates
  let c := a.classes
  let k := a.columns
  let X := referenceClasses (compile a L r u).conjugate a.degree i c m k a.group a.support r
  let Z := originalCoordinates a L r u i
  fits true (coordinates X c m k) (coordinates Z c m k) (m*c) k E
    (precisionFor a L b.filling (filledLoss a b E) V)

theorem compare_raw (hb : Γ ⊢[PRAAx] le one a.rows)
    (hn : Γ ⊢[PRAAx] le one a.coordinates)
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates b.filling)
    (hV : Γ ⊢[PRAAx] le (heightAt a L r (referenceAt a L r u i)) V)
    (p : Γ ⊢[PRAAx] rawComparison a L r b E V u i) :
    Γ ⊢[PRAAx] comparisonAt a L r b.filling (filledLoss a b E) V u i := by
  have hR : Γ ⊢[PRAAx] le one (precisionFor a L b.filling (filledLoss a b E) V) :=
    le_trans (Common.one_le_succ _) (le_add_right _ _)
  exact .andI hV (fill_fit _ _ _ _ _ _ _ _ _ _ hb hn hR hf p)

theorem checks_of_coordinates (z : Rates) (W : PTm 1)
    (d : Γ ⊢[PRAAx] dimensions a r z) (e : Γ ⊢[PRAAx] estimates a L r z b u)
    (hu : Γ ⊢[PRAAx] le (advanceGrid a L b.filling (filledLoss a b E) V) u)
    (hi : Γ ⊢[PRAAx] lt i a.degree)
    (hn : Γ ⊢[PRAAx] le one a.coordinates) (hf : Γ ⊢[PRAAx] injectiveFilling a)
    (minor : Γ ⊢[PRAAx] coordinateMinor a L r u i W)
    (hV : Γ ⊢[PRAAx] le (heightAt a L r (referenceAt a L r u i)) V)
    (p : Γ ⊢[PRAAx] rawComparison a L r b E V u i) :
    Γ ⊢[PRAAx] frameChecks a L r b (filledLoss a b E) V u i :=
  .andI hi (.andI hu (.andI
    (independent_of_coordinates a L r u i W d.andE₁ hn hf minor)
    (compare_raw a L r b E V u i d.andE₁ hn e.andE₁ hV p)))

#print axioms compare_raw
#print axioms checks_of_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
