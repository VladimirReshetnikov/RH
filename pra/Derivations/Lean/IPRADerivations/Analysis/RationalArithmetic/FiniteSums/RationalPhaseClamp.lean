import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalSignedSize

/-! # Signed samples with a pointwise amplitude bound -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clip a natural sample to the interval [0, p]. -/
def clamp (p u : PTm n) := monus p (monus p u)

ipra_subst clamp

theorem clamp_le (p u : PTm n) : Γ ⊢[PRAAx] le (clamp p u) p :=
  Common.monus_le_self p _

theorem clamp_eq {p u : PTm n} (h : Γ ⊢[PRAAx] le u p) : Γ ⊢[PRAAx] clamp p u ≐ u :=
  Common.monus_monus_of_le h

/-- The signed difference of two clipped samples, with common weight A. -/
def phase (A u v p : PTm 2) : ZB := ⟨A * clamp p u, A * clamp p v⟩

theorem phase_val (A : PTm 2) {u v p : PTm 2} {i x : PTm n}
    (hu : Γ ⊢[PRAAx] le (inst2 u i x) (inst2 p i x))
    (hv : Γ ⊢[PRAAx] le (inst2 v i x) (inst2 p i x)) :
    Γ ⊢[PRAAx] ZT.eq ((phase A u v p).val i x)
      ⟨inst2 A i x * inst2 u i x, inst2 A i x * inst2 v i x⟩ := by
  simp [phase,ZB.val,ZT.eq,inst2,subst_clamp]
  exact congrAdd (congrMul (.eqRefl _) (clamp_eq hu)) (congrMul (.eqRefl _) (clamp_eq hv).eqSymm)

theorem phase_le (A u v p : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] le (zabs ((phase A u v p).val i x)) (inst2 (A*p) i x) := by
  simp [phase,ZB.val,zabs,inst2,subst_clamp]
  exact ad_le_of
    (le_trans (mul_le_mul_left _ (clamp_le _ _)) (le_add_left _ _))
    (le_trans (mul_le_mul_left _ (clamp_le _ _)) (le_add_left _ _))

theorem phase_majorizes (A u v p : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] majorizes (phase A u v p) (A*p) N x x :=
  .allI (.impI (phase_le A u v p _ _))

#print axioms phase_val
#print axioms phase_majorizes

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
