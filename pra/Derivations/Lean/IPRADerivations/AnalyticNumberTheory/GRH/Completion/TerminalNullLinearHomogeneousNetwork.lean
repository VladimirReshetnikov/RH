import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousDirection

/-! For the actual network, divided-power symmetry now requires no
extra premise. Only the comparison with the network polynomial remains. -/

set_option autoImplicit false
set_option maxHeartbeats 1860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalJetExponential (residue)
open RationalPolynomialPowers (power)
open RationalPolynomialProductGaussianEmbedding (product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem network_transpose_pullback (g : Generated M x)
    (Y G C m N d i D I W A B r H J V E X c F R Z t P : PTm 1)
    (degree : (digitTotal (succ d) (slotCount a.Q N) i ≐ d) ∈ theory M x)
    (hi : lt i (pw (succ d) (slotCount a.Q N)) ∈ theory M x)
    (bound : le i E ∈ theory M x)
    (matchP :
      let U := volume a.Q N m
      let s := slotCount a.Q N
      let T := pw (succ d) s
      let L := directionTranspose Y G C m a.Q N
      let Y' := xiTable a.p E (a.networkGamma E X c F t) R Z t
      ∀ h : PTm 1, lt h H ∈ theory M x → (residue a.p D I h ≐ r) ∈ theory M x →
        (fstT (exponentCoefficient (orderImage L s U d T W A B h (sourceWidth d U J)) (d*T) i) ≐
          entry (product V (power Y' E h) E (h*E)) i) ∈ theory M x)
    (ht : a.poweredCoefficient D I (theory M x) P (a.networkSeries D I V E X c F R Z t i r H)) :
    a.poweredCoefficient D I (theory M x) P
      (sourcePullback Y G C m a.Q N d i (seriesCoefficients a.p D I W A B r H) J) := by
  refine network_radix_pullback a g Y G C m N d i D I W A B r H J V E X c F R Z t P
    (directionTranspose Y G C m a.Q N) (slotCount a.Q N) degree bound ?_ matchP ht
  intro U T K j hj dj
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hi (prepend hj (prepend degree (prepend dj nil)))
  exact close (maximal M x) ctx (congrFst (direction_kernel_transpose Y G C m a.Q N d i j
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3)))

#print axioms network_transpose_pullback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
