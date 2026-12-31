import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxFrequencies
import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.TorusProjection

/-! # Fourier projection of the quadratic congruences on a box -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FirstNonzeroSum (firstMiss)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open TerminalVacuumTorusCycles (cycle)
open TerminalVacuumTorusAverage (subst_cycle)

export LeanProofs.IPRA.Analysis.FiniteFourier (phase subst_phase)
export LeanProofs.IPRA.Foundations.FirstNonzeroSum (mark subst_mark)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernel (T V : PTm 2) (M N R t w x : PTm n) :=
  let D := modulus T V M N R x
  cycle (phase D M t) D M (frequencies T V M N R D w x)

ipra_subst kernel [subst_modulus,subst_cycle,subst_phase,subst_frequencies]

theorem at_word (T V : PTm 2) (M N R t w x : PTm n) :
    let D := modulus T V M N R x
    Γ ⊢[PRAAx] distanceBounded (kernel T V M N R t w x)
      (naturalPoint (pw D M * mark (residueCost T V M N R w x))) one (unit t) := by
  intro D
  have hd : Γ ⊢[PRAAx] le two D := le_add_right _ _
  let i := firstMiss (residueBody T V) M (packing N R D w x)
  exact FiniteFourier.projection D M (frequencies T V M N R D w x)
    (residueCost T V M N R w x) i t (le_trans Common.one_le_two hd)
    (.impI (silent T V M N R D w x hd.wk Prf.hyp0))
    (.impI (heard T V M N R D w x hd.wk Prf.hyp0))

#print axioms at_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
