import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsPrimeMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialFunding

/-! One harmonic mesh supports every integer cutoff on the long
grid. The cubic cost for the prime sum is covered by three times the
logarithmic length, already reserved for the first real disk. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMeshBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open NearRowsPrimeMesh (factor charge subst_charge)
open Products (fact)
open PsiModulus (le_fact)
open RetainedReportRadiusBudget (binary_length_ge_of_unit)
open RHContourInitialFunding (reserve)
open RHContourInitialObservation (cost bits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fixed (M R L : PTm n) :=
  le one M ⋏ le (charge (unit L)) M ⋏ le (M*unit L) R ⋏ le (unit (L+num 4)) (fact R)

ipra_subst fixed [GaussianCoefficientNameBounds.subst_unit]

theorem at_cutoff (M R L k : PTm n)
    (h : Γ ⊢[PRAAx] fixed M R L) (hk : Γ ⊢[PRAAx] le k (unit L)) :
    Γ ⊢[PRAAx] le one M ⋏ le (num 3*k) M ⋏ le (M*k) R ⋏ le (charge k) M := by
  unfold fixed at h
  ipra_rcases h as ⟨hm,pay,room,_⟩
  have step := Order.succ_le_succ hk
  have paid := le_trans (Common.mul_le_mul (mul_le_mul_left (num 3) hk)
    (Common.mul_le_mul (mul_le_mul_left two step) step)) pay
  have n : Γ ⊢[PRAAx] le one (factor k) := by ipra_pos using [factor]
  exact .andI hm (.andI (le_trans
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ n)) paid)
    (.andI (le_trans (mul_le_mul_left _ hk) room) paid))

theorem clock (q k L m A : PTm n) : Γ ⊢[PRAAx] le (succ L) (reserve q k L m A) := by
  have hc : Γ ⊢[PRAAx] le one (cost L) := by ipra_pos using [cost]
  have bitsPaid := binary_length_ge_of_unit (unit L*cost L) L
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hc))
  ipra_le! with [bitsPaid] using [reserve,bits]

theorem cubic (L : PTm n) :
    Γ ⊢[PRAAx] le (charge (unit L)) (num 4*unit (num 3*succ L)) := by
  have lo := unit_positive (Γ := Γ) L
  have step : Γ ⊢[PRAAx] le (succ (unit L)) (two*unit L) := by ipra_le! with [lo]
  have cube := Common.mul_le_mul (le_refl (num 3*unit L))
    (Common.mul_le_mul (mul_le_mul_left two step) step)
  have eq : Γ ⊢[PRAAx] unit (num 3*succ L) ≐ num 8*(unit L*(unit L*unit L)) := by
    unfold unit
    ipra_rw [show Γ ⊢[PRAAx] num 3*succ L ≐ num 3+(L+(L+L)) by ipra_ring,
      pw_add two (num 3),pw_add two L,pw_add two L,pw_numeral 2 3]
    exact .eqRefl _
  ipra_le! with [cube,congrMul (.eqRefl (num 4)) eq] using [charge,factor]

theorem paid (M R L p : PTm n)
    (he : Γ ⊢[PRAAx] le (num 3*succ L) p)
    (mesh : Γ ⊢[PRAAx] M ≐ GammaEulerConstantName.mesh p)
    (cover : Γ ⊢[PRAAx] le (M*unit L) R) :
    Γ ⊢[PRAAx] fixed M R L := by
  have enough : Γ ⊢[PRAAx] le (num 4*unit (num 3*succ L)) M :=
    le_congr (.eqRefl _) mesh.eqSymm (mul_le_mul_left (num 4) (unit_monotone he))
  have large : Γ ⊢[PRAAx] le (unit (L+num 4)) M := by
    have high : Γ ⊢[PRAAx] unit (two+(num 3*succ L)) ≐ num 4*unit (num 3*succ L) :=
      (pw_add two _ _).eqTrans (congrMul (pw_numeral 2 2) (.eqRefl _))
    exact le_trans (unit_monotone (by ipra_le!)) (le_congr high.eqSymm (.eqRefl _) enough)
  have hR := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left M (unit_positive L))) cover
  exact .andI (le_trans (unit_positive _) large) (.andI (le_trans (cubic L) enough)
    (.andI cover (le_trans large (le_trans hR (le_fact _)))))

#print axioms at_cutoff
#print axioms clock
#print axioms cubic
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMeshBudget
