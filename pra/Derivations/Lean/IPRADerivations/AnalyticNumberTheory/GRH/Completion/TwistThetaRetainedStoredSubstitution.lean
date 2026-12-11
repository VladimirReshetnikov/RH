import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredResidual

/-! Reindex the stored retained factors through an object-language binder. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredSubstitution

open_ipra
open TwistThetaOrdinaryStoredSubstitution (substSchedule subst_uniform subst_storedDegree subst_residual)
open TwistThetaPrimitiveCatalogueEntries (subst_thetaParity)
open TwistThetaRetainedStoredRight (storedPolynomials)
open TwistThetaRetainedStoredResidual (storedGamma storedResidual)

variable {n m : ℕ}

@[simp] theorem subst_plain (σ : Fin n → PTm m) (d Q o s t z Y C : PTm n) :
    Syn.subst σ (storedPolynomials d Q o s t z Y C).1 =
      (storedPolynomials (Syn.subst σ d) (Syn.subst σ Q) (Syn.subst σ o) (Syn.subst σ s)
        (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ Y) (Syn.subst σ C)).1 := by
  have chart := subst_uniform σ t z Y C
  simp [storedPolynomials, ← chart, substSchedule, TwistThetaCoefficientPhaseTransfer.subst_data, subst_thetaParity, one]

@[simp] theorem subst_mobius (σ : Fin n → PTm m) (d Q o s t z Y C : PTm n) :
    Syn.subst σ (storedPolynomials d Q o s t z Y C).2 =
      (storedPolynomials (Syn.subst σ d) (Syn.subst σ Q) (Syn.subst σ o) (Syn.subst σ s)
        (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ Y) (Syn.subst σ C)).2 := by
  have chart := subst_uniform σ t z Y C
  simp [storedPolynomials, ← chart, substSchedule, TwistThetaCoefficientPhaseTransfer.subst_data, subst_thetaParity, one]

@[simp] theorem subst_storedGamma (σ : Fin n → PTm m) (j t z Y C : PTm n) :
    Syn.subst σ (storedGamma j t z Y C) =
      storedGamma (Syn.subst σ j) (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ Y) (Syn.subst σ C) := by
  have chart := subst_uniform σ t z Y C
  simp [storedGamma, ← chart, substSchedule, one]

ipra_subst storedResidual [subst_plain, subst_mobius, subst_storedGamma, subst_thetaParity]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredSubstitution
