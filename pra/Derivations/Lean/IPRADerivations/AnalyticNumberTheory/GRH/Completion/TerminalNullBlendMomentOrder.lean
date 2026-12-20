import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousNetwork
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! Identify each source jet before weighting. This comparison requires no integrality at a single node. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated of_derivation)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalJetExponential (residue)
open RationalPolynomialPowers (power)
open RationalPolynomialProductGaussianEmbedding (product)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def transposedOrders (Y G C m N d i D I W A B r H J V E X c F R Z t : PTm 1)
    (Ω : Set (Fm PTm 1)) : Prop :=
  let U := volume a.Q N m
  let s := slotCount a.Q N
  let T := pw (succ d) s
  let L := directionTranspose Y G C m a.Q N
  let Y' := xiTable a.p E (a.networkGamma E X c F t) R Z t
  ∀ h : PTm 1, lt h H ∈ Ω → (residue a.p D I h ≐ r) ∈ Ω →
    (fstT (exponentCoefficient (orderImage L s U d T W A B h (sourceWidth d U J)) (d*T) i) ≐
      entry (product V (power Y' E h) E (h*E)) i) ∈ Ω

theorem transpose_series_eq (g : Generated M x)
    (Y G C m N d i D I W A B r H J V E X c F R Z t : PTm 1)
    (degree : (digitTotal (succ d) (slotCount a.Q N) i ≐ d) ∈ theory M x)
    (hi : lt i (pw (succ d) (slotCount a.Q N)) ∈ theory M x)
    (bound : le i E ∈ theory M x)
    (compare : transposedOrders a Y G C m N d i D I W A B r H J V E X c F R Z t (theory M x)) :
    (sourcePullback Y G C m a.Q N d i (seriesCoefficients a.p D I W A B r H) J ≐
      a.networkSeries D I V E X c F R Z t i r H) ∈ theory M x := by
  let U := volume a.Q N m
  let s := slotCount a.Q N
  let T := pw (succ d) s
  let K := sourceWidth d U J
  let L := directionTranspose Y G C m a.Q N
  let Y' := xiTable a.p E (a.networkGamma E X c F t) R Z t
  have hk := of_derivation (M := M) (x := x) .nil (source_width_le d U J)
  have trim := trim_source_pullback g Y G C m a.Q N d i (seriesCoefficients a.p D I W A B r H) K J hk (by
    intro _ _ j hj after
    exact of_derivation (ipra_uses [degree, hj, after]) (source_weight_tail Y G C m a.Q N d i J j
      Prf.hyp0 Prf.hyp1 Prf.hyp2))
  have dual := direction_dual g Y G C m a.Q N d i K L s T (by
    intro _ _ j hj
    refine direction_dual_entry _ _ _ _ _ _ _ _ _ _ _ _ degree ?_
    intro _ _ dj
    exact of_derivation (ipra_uses [hi, hj, degree, dj])
      (congrFst (direction_kernel_transpose Y G C m a.Q N d i j
        Prf.hyp0 (le_trans Prf.hyp1 (source_width_bound d U J)) Prf.hyp2 Prf.hyp3)))
  let weights := directionWeights Y G C m a.Q N d i
  have orders := orders_match g (orderPullback weights W A B K) a.p D I V Y' E i r H (by
    intro h hh hr
    exact of_derivation (ipra_uses [dual, bound, compare h hh hr])
      (order_pullback_product weights W A B K L s U d T i h V Y' E i
        Prf.hyp0 Prf.hyp1 Prf.hyp2))
  exact of_derivation (ipra_uses [trim, orders]) (Prf.hyp0.eqTrans
    (source_series Y G C m a.Q N d i a.p D I W A B r H K V Y' E i Prf.hyp1))

#print axioms transpose_series_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
