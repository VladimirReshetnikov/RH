import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicMeshes

/-! # A lower harmonic estimate independent of the target mesh

Subtracting 1/72 from the harmonic interval at any positive mesh
pays for the endpoint error at every mesh of size at least 72.
Truncated subtraction also handles an interval shorter than 1/72. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open Products (fact)
open GammaEulerMesh (factorial_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowerMeshNum (b M : PTm n) :=
  let F := fact (M*succ b)
  monus (num 72*monus (S (M*b) F) (S M F)) F

def lowerMeshDen (b M : PTm n) := num 72*fact (M*succ b)

ipra_subst lowerMeshNum [S,fact]
ipra_subst lowerMeshDen [fact]

theorem lowerMeshDen_positive (b M : PTm n) :
    Γ ⊢[PRAAx] le one (lowerMeshDen b M) :=
  Common.one_le_mul _ _ (Common.one_le_succ (num 71)) (factorial_positive _)

theorem lower_mesh_le (b M B K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M)
    (mesh : Γ ⊢[PRAAx] le (num 72) B) (hk : Γ ⊢[PRAAx] le (B*succ b) K) :
    Γ ⊢[PRAAx] le (fact K*lowerMeshNum b M)
      (lowerMeshDen b M*monus (S (B*b) (fact K)) (S B (fact K))) := by
  have hB := le_trans (Common.one_le_succ (num 71)) mesh
  have cmp := under_compare_scales (Common.one_le_mul _ _ hB (factorial_positive K))
    (factorial_positive (M*succ b)) (under_nat_harmonic hb hB hk)
    (under_reciprocal_harmonic hb hm (le_refl _)) (le_refl _)
  unfold lowerMeshNum lowerMeshDen
  refine le_congr (Common.monus_scale _ _ _) (.eqRefl _) (Order.monus_le_of_le_add ?_)
  apply Common.mul_cancel_le hB
  apply ZT.le_of_ofNat_le
  ipra_zle [harmonicUpper] 72*zsl cmp + 𝔞 (fact K*fact (M*succ b))*sl mesh

#print axioms lowerMeshDen_positive
#print axioms lower_mesh_le

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
