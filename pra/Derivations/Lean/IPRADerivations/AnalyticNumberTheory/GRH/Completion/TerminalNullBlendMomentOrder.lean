import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousNetwork

/-! Identify each source jet before weighting. This comparison requires no integrality at a single node. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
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

variable {Γ : List (Fm PTm 1)}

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
  have nil : Uses (theory M x) [] := by simp [Uses]
  have hk := close (maximal M x) nil (source_width_le d U J)
  have trim := trim_source_pullback g Y G C m a.Q N d i (seriesCoefficients a.p D I W A B r H) K J hk (by
    intro _ _ j hj after
    have ctx := prepend degree (prepend hj (prepend after nil))
    exact close (maximal M x) ctx (source_weight_tail Y G C m a.Q N d i J j
      (item ctx 0) (item ctx 1) (item ctx 2)))
  have dual := direction_dual g Y G C m a.Q N d i K L s T (by
    intro _ _ j hj
    refine direction_dual_entry _ _ _ _ _ _ _ _ _ _ _ _ degree ?_
    intro _ _ dj
    have ctx := prepend hi (prepend hj (prepend degree (prepend dj nil)))
    exact close (maximal M x) ctx (congrFst (direction_kernel_transpose Y G C m a.Q N d i j
      (item ctx 0) (le_trans (item ctx 1) (source_width_bound d U J)) (item ctx 2) (item ctx 3))))
  let weights := directionWeights Y G C m a.Q N d i
  have orders := orders_match g (orderPullback weights W A B K) a.p D I V Y' E i r H (by
    intro h hh hr
    have ctx := prepend dual (prepend bound (prepend (compare h hh hr) nil))
    exact close (maximal M x) ctx (order_pullback_product weights W A B K L s U d T i h V Y' E i
      (item ctx 0) (item ctx 1) (item ctx 2)))
  have ctx := prepend trim (prepend orders nil)
  exact close (maximal M x) ctx ((item ctx 0).eqTrans
    (source_series Y G C m a.Q N d i a.p D I W A B r H K V Y' E i (item ctx 1)))

#print axioms transpose_series_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
