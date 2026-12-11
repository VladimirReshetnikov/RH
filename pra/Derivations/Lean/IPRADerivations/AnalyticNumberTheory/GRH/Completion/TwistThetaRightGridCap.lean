import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightColumnCap
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquarePrefixBound

/-! Sum the inverse-square column bounds on the exact right-edge grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGridCap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (columnFirst column_sum_at)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn)
open RetainedBoundedSquareSummation (prefix_bound)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase)
open TwistThetaRightTimeKernel (quadrature column_factor)
open TwistThetaRightTransposition (matrixBody coefficient_first)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The full native time grid has norm at most four once the columns have
their inverse-square cap and the raw character clock pays its rounding. -/
theorem grid_bound (f : PTm 2) (H C d V j p x z y : PTm n) (hC : Γ ⊢[PRAAx] le one C)
    (amp : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift C) ⟶
      bounded (inst2 f (var 0) (Syn.shift x)) (num 8) (num 7)))
    (cols : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift C) ⟶
      bounded (quadrature gridPhase (Syn.shift H) (var 0) (Syn.shift V) (Syn.shift j)
        (Syn.shift p) (Syn.shift z) (Syn.shift y)) (num 7) (num 4*(succ (var 0)*succ (var 0))))) :
    Γ ⊢[PRAAx] bounded (originGrid f gridPhase H C d V j p x z y) (num 4) one := by
  let a := matrixBody f gridPhase
  let data := TwistThetaRightOriginGrid.gridData C d V j p x z y
  have full := coefficient_first (Γ := Γ) f gridPhase H C d V j p x z y
  have cap : Γ ⊢[PRAAx] bounded (columnFirst a H C data) (two*two) one := by
    unfold columnFirst
    apply prefix_bound _ C two one _ hC (le_refl one)
    unfold RetainedBoundedSquareSummation.squareRows scaledRowsBoundedOn
    ipra_enter [hi] with [amp, cols] using [a, data, TwistThetaRightOriginGrid.subst_gridData]
    ipra_scope k sh Δ
    let D := num 4*(succ k*succ k)
    let zeta := qmul (primeCharacter (sh d) (succ k)) (inst2 f k (sh x))
    let cell := quadrature gridPhase (sh H) k (sh V) (sh j) (sh p) (sh z) (sh y)
    ipra_specialize amp at k as ampK with [hi] using [subst_inst2, Syn.subst_subst, Syn.up_succ]
    ipra_specialize cols at k as capK with [hi]
      using [quadrature, TwistThetaRightTimeKernel.subst_kernelData, GaussianRationalFiniteSum.subst_sum,
        Syn.subst_subst, Syn.up_succ]
    have h7 : Δ ⊢[PRAAx] le one (num 7) := by ipra_pos
    have hD : Δ ⊢[PRAAx] le one D := by ipra_pos using [D]
    have char : Δ ⊢[PRAAx] bounded zeta (num 8) (num 7) :=
      bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
        (bounded_product_one_left h7 (character_unit (sh d) (succ k)) ampK)
    have cellCap := bounded_product zeta cell (num 8) (num 7) (num 7) D h7 hD char capK
    let args := TwistThetaRightOriginGrid.gridData (sh C) (sh d) (sh V) (sh j) (sh p) (sh x) (sh z) (sh y)
    have read := (column_sum_at (Γ := Δ) a k (sh H) args).eqTrans
      (column_factor (Γ := Δ) f gridPhase (sh H) (sh C) k (sh d) (sh V) (sh j) (sh p) (sh x) (sh z) (sh y))
    have hPay : Δ ⊢[PRAAx] (num 8*num 7)*(one*(succ (zero+k)*succ (zero+k))) ≐ two*(num 7*D) := by
      unfold D
      ipra_ring
    have hSquare : Δ ⊢[PRAAx] le one (one*(succ (zero+k)*succ (zero+k))) := by ipra_pos
    rw [← GaussianRationalFubini.column_sum_body_at]
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (by ipra_pos with [h7,hD])
        hSquare (le_congr hPay.eqSymm (.eqRefl _) (le_refl _)) cellCap)
  exact bound_congr full.eqSymm (by ipra_ring) (.eqRefl _) cap

#print axioms grid_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGridCap
