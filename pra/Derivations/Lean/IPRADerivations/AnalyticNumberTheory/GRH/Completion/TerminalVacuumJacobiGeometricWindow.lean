import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeometricSumBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SpecializeTactic

/-! Sum a common radius with an inverse eighth power in each row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGeometricWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra
  (radiusPoint radius_bounded radius_represents radius_numerator_norm subst_radiusPoint)
open GaussianGeometricSumBounds (decay sum_bound_on)
open GaussianRationalFiniteSum (sum sum_canonical multiplyBody)
open GaussianRationalLowerBounds (lower lower_from_representation cancel_bounded_product)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open QSumTactics (qsum_compile_mul_left qsum_read_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cappedDecay (f : PTm 2) (i x A D : PTm n) : Fm PTm n :=
  bounded (inst2 f i x) A (D*pw (num 8) i)

ipra_subst cappedDecay [subst_bounded, subst_inst2, pw]

private theorem subst_up_shift {k : ℕ} (σ : Fin n → PTm k) (x : PTm n) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => var i.succ) x) = Syn.shift (Syn.subst σ x) := by
  change Syn.subst (Syn.up σ) (Syn.shift x) = _
  rw [Syn.subst_shift, Syn.shift_subst]
  simp

private theorem scalar_lower (A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] lower (radiusPoint one A) one A :=
  lower_from_representation _ _ _ _ _ hA hA (radius_represents one _ hA)
    (le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] A*A ≐ A*A*(one*one)).eqTrans
        (congrMul (.eqRefl _) (radius_numerator_norm one).eqSymm))
      (le_refl _))

/-- Geometric summation with a positive numerator cap on each row. -/
theorem sum_capped (f : PTm 2) (K x A D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      cappedDecay f (var 0) (Syn.shift x) (Syn.shift A) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f K x) (num 8*A) (num 7*D) := by
  let v := radiusPoint one A
  have unitRows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      decay (multiplyBody f) (var 0) (Syn.shift (pairT v x)) (Syn.shift D)) := by
    ipra_enter [hi] with [hA,hD,rows] using [v,subst_radiusPoint,subst_cappedDecay]
    ipra_scope i sh Δ
    simp only [subst_up_shift] at rows
    ipra_specialize rows at i as row with [hi] using [subst_cappedDecay]
    let A' := sh A
    let m := radiusPoint one A'
    let X := inst2 f i (sh x)
    let D' := sh D*pw (num 8) i
    have hD' : Δ ⊢[PRAAx] le one D' :=
      Common.one_le_mul _ _ hD (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
    have product := bounded_product m X one A' A' D' hA hD' (radius_bounded one _ hA) row
    have size : Δ ⊢[PRAAx] le ((one*A')*D') (one*(A'*D')) :=
      le_congr (by ipra_ring) (.eqRefl _) (le_refl _)
    have ready := bounded_radius_mono _ _ _ one D' (Common.one_le_mul _ _ hA hD') hD' size product
    exact bound_congr (qsum_read_mul_left f m i (sh x) (.eqRefl _)).eqSymm (.eqRefl _) (.eqRefl _) ready
  have folded := sum_bound_on (multiplyBody f) K (pairT v x) D hD unitRows
  have read := qsum_compile_mul_left (Γ := Γ) v f K x (.eqRefl (sum f K x))
  have product := bound_congr (read.eqSymm.eqTrans (qmul_commutative v (sum f K x)))
    (.eqRefl _) (.eqRefl _) folded
  have hd : Γ ⊢[PRAAx] le one (num 7*D) := Common.one_le_mul _ _ (by ipra_le!) hD
  exact cancel_bounded_product (sum f K x) v _ _ _ (sum_canonical _ _ _) hd hA
    (scalar_lower A hA) product

#print axioms sum_capped

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGeometricWindow
