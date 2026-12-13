import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetTarget

/-! Use a transpose identity on monomials and a polynomial substitution
at each required exponential order to obtain the network replay. -/

set_option autoImplicit false
set_option maxHeartbeats 1590000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (series residue subst_residue)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalPolynomialPowers (power)
open RationalPolynomialProductGaussianEmbedding (product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

theorem direction_dual (g : Generated M x) (Y G C m Q N d i J Z t H : PTm 1)
    (eq :
      let U := volume Q N m
      let K := directionKernel Y G C m Q N (succ d) i
      ∀ j : PTm 1, lt j J ∈ theory M x →
        (pullbackEntry d U K (d * pw (succ d) U) j ≐ dualEntry Z t U d H i j) ∈ theory M x) :
    dualWeights (directionWeights Y G C m Q N d i) Z t (volume Q N m) d H i J (var 0)
      ∈ theory M x := by
  unfold dualWeights
  rw [all_iff g]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,subst_dualEntry,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,direction_weights_at]
  exact eq

variable (a : FamilyNetwork 1)

theorem network_image_pullback (g : Generated M x)
    (Y G C m N d i D I W A B r H J V E X c F R Z t P L s : PTm 1)
    (bound : le i E ∈ theory M x)
    (dual :
      let U := volume a.Q N m
      let K := directionKernel Y G C m a.Q N (succ d) i
      let T := pw (succ d) (slotCount a.Q N)
      ∀ j : PTm 1, lt j J ∈ theory M x →
        (pullbackEntry d U K (d * pw (succ d) U) j ≐ dualEntry L s U d T i j) ∈ theory M x)
    (matchP :
      let U := volume a.Q N m
      let T := pw (succ d) (slotCount a.Q N)
      let Y' := xiTable a.p E (a.networkGamma E X c F t) R Z t
      ∀ h : PTm 1, lt h H ∈ theory M x → (residue a.p D I h ≐ r) ∈ theory M x →
        (fstT (exponentCoefficient (orderImage L s U d T W A B h J) (d*T) i) ≐
          entry (product V (power Y' E h) E (h*E)) i) ∈ theory M x)
    (ht : a.poweredCoefficient D I (theory M x) P (a.networkSeries D I V E X c F R Z t i r H)) :
    a.poweredCoefficient D I (theory M x) P
      (sourcePullback Y G C m a.Q N d i (seriesCoefficients a.p D I W A B r H) J) := by
  let T := pw (succ d) (slotCount a.Q N)
  let Y' := xiTable a.p E (a.networkGamma E X c F t) R Z t
  have e := direction_dual g Y G C m a.Q N d i J L s T dual
  refine network_pullback a g Y G C m N d i D I W A B r H J V E X c F R Z t i P ?_ ht
  intro _ _ h hh hr
  have ctx := prepend e (prepend bound (prepend (matchP h hh hr)
    (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) ctx
  exact order_pullback_product _ W A B J L s (volume a.Q N m) d T i h V Y' E i
    (item ctx 0) (item ctx 1) (item ctx 2)

#print axioms direction_dual
#print axioms network_image_pullback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
