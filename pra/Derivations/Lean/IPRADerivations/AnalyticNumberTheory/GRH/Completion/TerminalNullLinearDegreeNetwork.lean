import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeModel

/-! Use one comparison on valid degree-d words and one ordinary
polynomial comparison per live exponential order. Extra source columns
and words of the wrong degree need no separate input. -/

set_option autoImplicit false
set_option maxHeartbeats 1670000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalJetExponential (residue)
open RationalPolynomialPowers (power)
open RationalPolynomialProductGaussianEmbedding (product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem network_radix_pullback (g : Generated M x)
    (Y G C m N d i D I W A B r H J V E X c F R Z t P L s : PTm 1)
    (degree : (totalDegree (degreeCounts (succ d) i (slotCount a.Q N)) (slotCount a.Q N) ≐ d)
      ∈ theory M x) (bound : le i E ∈ theory M x)
    (symm :
      let U := volume a.Q N m
      let T := pw (succ d) (slotCount a.Q N)
      let K := directionKernel Y G C m a.Q N (succ d) i
      ∀ j : PTm 1, lt j (pw (succ d) U) ∈ theory M x →
        (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ theory M x →
        (fstT (exponentCoefficient K (d * pw (succ d) U) j) ≐
         fstT (exponentCoefficient (dividedPrefix L s (succ d) T (degreeCounts (succ d) j U) U)
           (d*T) i)) ∈ theory M x)
    (matchP :
      let U := volume a.Q N m
      let T := pw (succ d) (slotCount a.Q N)
      let Y' := xiTable a.p E (a.networkGamma E X c F t) R Z t
      ∀ h : PTm 1, lt h H ∈ theory M x → (residue a.p D I h ≐ r) ∈ theory M x →
        (fstT (exponentCoefficient (orderImage L s U d T W A B h (sourceWidth d U J)) (d*T) i) ≐
          entry (product V (power Y' E h) E (h*E)) i) ∈ theory M x)
    (ht : a.poweredCoefficient D I (theory M x) P (a.networkSeries D I V E X c F R Z t i r H)) :
    a.poweredCoefficient D I (theory M x) P
      (sourcePullback Y G C m a.Q N d i (seriesCoefficients a.p D I W A B r H) J) := by
  refine extend_radix_pullback g a Y G C m N d i _ J D I P degree ?_
  refine network_image_pullback a g Y G C m N d i D I W A B r H _ V E X c F R Z t P L s
    bound ?_ matchP ht
  intro U K T j hj
  have ctx := prepend hj (by simp [Uses] : Uses (theory M x) [])
  have short := close (maximal M x) ctx (le_trans (item ctx 0) (source_width_bound d U J))
  exact direction_dual_entry _ _ _ _ _ _ _ _ _ _ _ _ degree (symm j short)

#print axioms network_radix_pullback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
