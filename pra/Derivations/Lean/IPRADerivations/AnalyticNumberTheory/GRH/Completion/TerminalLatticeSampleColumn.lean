import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountFees

/-! # Fixed Gram norm from observations at the column rates

The estimate may use any sufficiently fine observation grid. The full
rank condition and the resulting norm use the fixed tables, independently
of this extra precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero)
open TerminalTraceGram (Data)
open TerminalRateExactFees (Arch)
open TerminalRateAccount (rates positive)

variable {Γ : List (Fm PTm 1)}

def sampleColumn (a : Data 1) (L r D : PTm 1) (b : Arch) (m : Margins) (u : PTm 1) :=
  let z := rates b D a.columns
  admissible a ⋏ le one a.rows ⋏ le one a.classes ⋏ le one a.support ⋏
    (fixed a L r).full r ⋏ le (grid a L r z m) u ⋏ estimates a L r z m u

theorem of_sample_column (a : Data 1) (L r D : PTm 1) (b : Arch) (m : Margins) (u : PTm 1)
    (hr : Γ ⊢[PRAAx] le r a.columns)
    (hD : Γ ⊢[PRAAx] le one D)
    (obs : Γ ⊢[PRAAx] sampleColumn a L r D b m u) :
    let f := fixed a L r
    Γ ⊢[PRAAx] nonzero (f.q r) ⋏ f.norms r (rates b D a.columns) := by
  intro f
  dsimp only [sampleColumn] at obs
  ipra_rcases obs as ⟨ha,rows,classes,supp,rank,fit,est⟩
  have dims : Γ ⊢[PRAAx] dimensions a r (rates b D a.columns) :=
    .andI rows (.andI classes (.andI supp (.andI hr (positive b D a.columns hD))))
  exact .andI (f.unit _ _ (f.inverse_of_rank r ha.andE₁ rank))
    (fixed_norms a L r _ m u ha dims fit est)

#print axioms of_sample_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
