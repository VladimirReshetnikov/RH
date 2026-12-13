import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldLimit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCoprime

/-! A Bézout identity for a single nonzero coefficient list gives a quantitative separation on any bounded root family. The two cofactors set the root demand and the lower bound independently. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open TerminalEulerQuotient (original)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalHorner (qadd qmul subst_evaluate subst_qadd subst_qmul)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianReconstructedDerivativeBezout (derivative_floor_from_bezout)
open RationalPolynomialGaussianEmbedding (coefficients)
open TerminalCrossCoprime (cap identity)
open TerminalCrossRemainder (horner)

variable {M : PRAModel} {x : M.V}

def demand (U R : PTm 1) := two * cap U R

theorem demand_positive (U R : PTm 1) : le one (demand U R) ∈ theory M x :=
  close (maximal M x) (Γ := []) (by simp [Uses])
    (Common.one_le_mul _ _ Common.one_le_two (le_add_right _ _))

theorem floor_at {Γ : List (Fm PTm 1)} (F A U V R w : PTm 1)
    (e : Γ ⊢[PRAAx] identity F A U V)
    (hz : Γ ⊢[PRAAx] bounded w R one)
    (hf : Γ ⊢[PRAAx] bounded (evaluate F w) one (demand U R)) :
    Γ ⊢[PRAAx] lower (evaluate A w) one (demand V R) := by
  have eq : Γ ⊢[PRAAx] qadd (qmul (evaluate U w) (evaluate F w))
      (qmul (evaluate V w) (evaluate A w)) ≐ qone := by
    unfold identity at e
    ipra_elim e at w using [subst_qadd,subst_qmul,subst_evaluate,subst_qone]
  have d : Γ ⊢[PRAAx] le one (demand U R) :=
    Common.one_le_mul _ _ Common.one_le_two (le_add_right _ _)
  exact derivative_floor_from_bezout _ _ _ _ _ (cap U R) (cap V R) one zero _ d (le_add_right _ _)
    (bounded_radius_mono_one (le_add_left _ _) (horner U R w hz))
    (bounded_radius_mono_one (le_add_left _ _) (horner V R w hz)) hf
    (distance_refl_zero _ _ d) eq
    (le_congr (.eqRefl _) (by unfold demand; ipra_ring) (le_refl _))

def Coprime (Ω : Set (Fm PTm 1)) (P m : PTm 1) :=
  ∀ A : PTm 1, nontrivial A m Ω → ∃ U V : PTm 1,
    identity (original P m) (coefficients A m) U V ∈ Ω

theorem separated_of_coprime {P m R : PTm 1} {z : PTm 1 → PTm 1}
    (root : Root (theory M x) P m R z) (coprime : Coprime (theory M x) P m) :
    Separated (theory M x) m z := by
  intro A ha
  obtain ⟨U,V,e⟩ := coprime A ha
  obtain ⟨u,h⟩ := root _ (demand_positive U R)
  refine ⟨demand V R,demand_positive V R,u,?_⟩
  intro v hv
  obtain ⟨a,b⟩ := h v hv
  let Δ := [identity (original P m) (coefficients A m) U V, bounded (z v) R one,
    bounded (evaluate (original P m) (z v)) one (demand U R)]
  have use : Uses (theory M x) Δ := by simp [Uses,Δ,e,a,b]
  exact close (maximal M x) use (floor_at (original P m) (coefficients A m) U V R (z v)
    Prf.hyp0 Prf.hyp1 Prf.hyp2)

#print axioms demand_positive
#print axioms floor_at
#print axioms separated_of_coprime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
