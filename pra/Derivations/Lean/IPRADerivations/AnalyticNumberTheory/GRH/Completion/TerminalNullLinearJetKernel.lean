import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetStep

/-! For every supported slot word, the divided-power coefficient equals
the ordinary coefficient divided by the full multi-index factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalHorner (qmul)
open TerminalJetDivisibility (multiFact subst_multiFact)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divided_scale_prefix (M m b H A i : PTm n) :
    Γ ⊢[PRAAx] scaledWindow (dividedPrefix M m b H A i) (linearPrefix M m b H A i)
      (totalDegree A i * H) (reciprocalWeight (multiFact A i)) := by
  ipra_binduct_upto i using [subst_scaledWindow,subst_dividedPrefix,subst_linearPrefix,
    totalDegree,subst_reciprocalWeight,subst_multiFact]
  · exact divided_scale_zero _ _ _ _ _
  · ipra_step [ih,_hi] using [subst_scaledWindow,subst_dividedPrefix,subst_linearPrefix,
      totalDegree,subst_reciprocalWeight,subst_multiFact]
    exact divided_scale_next _ _ _ _ _ _ ih

theorem divided_coefficient (M m b H A i d j : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree A i ≐ d) :
    Γ ⊢[PRAAx] exponentCoefficient (dividedPrefix M m b H A i) (d*H) j ≐
      qmul (reciprocalWeight (multiFact A i))
        (exponentCoefficient (linearPrefix M m b H A i) (d*H) j) := by
  ipra_rw [degree.eqSymm] using [subst_exponentCoefficient]
  exact scaled_window_at _ _ _ _ _ (divided_scale_prefix _ _ _ _ _ _)

def directionKernel (Y G C m Q N b e : PTm n) :=
  let L := slotCount Q N
  dividedPrefix (linearMatrix Y G C m Q N) m b (pw b (volume Q N m)) (degreeCounts b e L) L
ipra_subst directionKernel [subst_dividedPrefix,subst_linearMatrix,subst_volume,subst_degreeCounts,
  subst_slotCount]

theorem direction_kernel_coefficient (Y G C m Q N d i j : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d) :
    let L := d * pw (succ d) (volume Q N m)
    let A := degreeCounts (succ d) i (slotCount Q N)
    Γ ⊢[PRAAx] exponentCoefficient (directionKernel Y G C m Q N (succ d) i) L j ≐
      qmul (reciprocalWeight (multiFact A (slotCount Q N)))
        (exponentCoefficient (directionRow Y G C m Q N (succ d) i) L j) :=
  divided_coefficient _ _ _ _ _ _ _ _ degree

#print axioms divided_scale_prefix
#print axioms divided_coefficient
#print axioms direction_kernel_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
