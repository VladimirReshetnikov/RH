import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateProduct

/-! Fund strict margins for all four determinant factors by one
numerator unit in the selected covolume. At auxiliary count u,
there are 2+2u factors with multiplicity. Each spends two units
to separate the ceilings and one to bound the upper logarithm,
so refine the common denominator by 6(u+1). -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateBudget

open_ipra
open TerminalCorrectedProducer (Input)
open TerminalGramProducer (Rates)
open TerminalLocalHeight (Budget)
open TerminalRateCeiling (top bottom paid fits)
open TerminalRateMargin (raised)
open TerminalRateProduct (total aggregate change_scale)

variable {Γ : List (Fm PTm 1)}

def refinement (u : PTm 1) := num 6*succ u
def scale (D u : PTm 1) := D*refinement u
def raw (u : PTm 1) (a : ZT 1) := ZT.ofNat (refinement u)*a
def target (u : PTm 1) (a : ZT 1) := raised (raw u a)
def charge (u : PTm 1) (a : ZT 1) := target u a+ZT.ofNat one

def padded (b : Budget) : Budget := { b with covolume := b.covolume+ZT.ofNat one }

def rates (b : Budget) (D u : PTm 1) : Rates :=
  let A := scale D u
  let numAt (a : ZT 1) := top A (target u a)
  let denAt (a : ZT 1) := bottom A (target u a)
  ⟨numAt b.covolume,denAt b.covolume,numAt b.short,denAt b.short,
    numAt b.gammaArch,denAt b.gammaArch,numAt b.volumeArch,denAt b.volumeArch⟩

theorem scale_positive (D u : PTm 1) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (scale D u) := by
  ipra_pos [hD] using [scale,refinement]

theorem positive (b : Budget) (D u : PTm 1) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] (rates b D u).positive := by
  have h := scale_positive D u hD
  have pos (a : ZT 1) := (paid _ (target u a) h).andE₁.andE₂
  exact .andI (pos b.covolume) (.andI (pos b.short) (.andI (pos b.gammaArch) (pos b.volumeArch)))

theorem price (b : Budget) (D u : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq
      (total u (charge u b.covolume) (charge u b.short) (charge u b.gammaArch)
        (charge u b.volumeArch)*ZT.ofNat D)
      ((padded b).arch u*ZT.ofNat (scale D u)) := by
  apply ZT.derive
  simp only [total,charge,target,raised,raw,padded,Budget.arch,scale,refinement,
    ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem affordable (a : Input) (b : Budget) (D r : PTm 1) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] a.affordable r (padded b) D (rates b D (a.field.auxiliary r)) := by
  let u := a.field.auxiliary r
  let z := rates b D u
  have h := scale_positive D u hD
  have upper (e : ZT 1) := paid (scale D u) (target u e) h
  have issued := aggregate z a.field.columnCount r (scale D u)
    (charge u b.covolume) (charge u b.short) (charge u b.gammaArch) (charge u b.volumeArch)
    h (upper _) (upper _) (upper _) (upper _)
  exact fits _ _ D ((padded b).arch u) hD (change_scale h hD issued (price b D u))

#print axioms positive
#print axioms price
#print axioms affordable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateBudget
