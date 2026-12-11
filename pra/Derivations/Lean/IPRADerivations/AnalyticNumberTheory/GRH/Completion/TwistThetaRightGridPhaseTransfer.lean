import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGridCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCoefficientPhaseTransfer

/-! Coefficient-phase changes in the exact right Mellin grid are paid
by the finite inverse-square column sum. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGridPhaseTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (columnFirst columnSumBody column_sum_at)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (multiply_distance_bound distance_mul_left)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn)
open QSumTactics (qsum_compile_sub qsum_read_sub)
open RetainedBoundedSquareSummation (prefix_bound squareRows)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaRightOriginGrid (originGrid gridData subst_gridData)
open TwistThetaRightPhase (gridPhase)
open TwistThetaRightTimeKernel (quadrature column_factor subst_kernelData)
open TwistThetaRightTransposition (matrixBody coefficient_first)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- A common coefficient-radius bound yields a grid bound independent
of the panel and coefficient counts. -/
theorem origin_grid_phase_distance (f g : PTm 2) (H C d V j p x y z w A D : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hD : Γ ⊢[PRAAx] le one D)
    (amp : Γ ⊢[PRAAx] termsDistance f g C x y A D)
    (cols : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift C) ⟶
      bounded (quadrature gridPhase (Syn.shift H) (var 0) (Syn.shift V) (Syn.shift j)
        (Syn.shift p) (Syn.shift z) (Syn.shift w)) (num 7) (num 4*(succ (var 0)*succ (var 0))))) :
    Γ ⊢[PRAAx] distanceBounded (originGrid f gridPhase H C d V j p x z w)
      (originGrid g gridPhase H C d V j p y z w) (num 4*A) D := by
  let f₀ := matrixBody f gridPhase
  let g₀ := matrixBody g gridPhase
  let L := columnSumBody f₀
  let R := columnSumBody g₀
  let l := pairT H (gridData C d V j p x z w)
  let r := pairT H (gridData C d V j p y z w)
  let F := GaussianInverseBinomialRows.pairAddBody L (GaussianRationalMatrixFiniteSums.negativeBody R)
  let args := pairT l r
  have rows : Γ ⊢[PRAAx] squareRows F zero C (two*A) D args := by
    unfold squareRows scaledRowsBoundedOn
    ipra_enter [hi] with [amp, cols, hD] using [args, l, r, subst_gridData, subst_termsDistance]
    ipra_scope k sh Δ shifting [H,C,d,V,j,p,x,y,z,w,A,D]
    let B := num 4*(succ k*succ k)
    let χ := primeCharacter d' (succ k)
    let Q := quadrature gridPhase H' k V' j' p' z' w'
    let u := gridData C' d' V' j' p' x' z' w'
    let v := gridData C' d' V' j' p' y' z' w'
    have delta := term_distance_at f g C' x' y' A' D' k amp hi
    ipra_specialize cols at k as col with [hi] using [quadrature, subst_kernelData, subst_sum, Syn.subst_subst, Syn.up_succ]
    have capB : Δ ⊢[PRAAx] le one B := by ipra_pos using [B]
    have c := multiply_distance_bound χ _ _ A' D' hD (character_unit d' (succ k)) delta
    have weighted := distance_mul_left capB hD col c
    have left := (column_sum_at (Γ := Δ) f₀ k H' u).eqTrans
      ((column_factor (Γ := Δ) f gridPhase H' C' k d' V' j' p' x' z' w').eqTrans
        (GaussianRationalPowerAlgebra.qmul_commutative _ Q))
    have right := (column_sum_at (Γ := Δ) g₀ k H' v).eqTrans
      ((column_factor (Γ := Δ) g gridPhase H' C' k d' V' j' p' y' z' w').eqTrans
        (GaussianRationalPowerAlgebra.qmul_commutative _ Q))
    have pay : Δ ⊢[PRAAx] le ((num 7*A')*(D'*(succ (zero+k)*succ (zero+k)))) ((two*A')*(B*D')) := by
      have scale := mul_le_mul_right (A'*D'*(succ k*succ k))
        (show Δ ⊢[PRAAx] le (num 7) (num 8) by ipra_le!)
      exact le_congr (by ipra_ring) (by unfold B; ipra_ring) scale
    have wanted : Δ ⊢[PRAAx] le one (D'*(succ (zero+k)*succ (zero+k))) :=
      Common.one_le_mul _ _ hD (Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _))
    have source := GaussianRationalHorner.positive_product B D' capB hD
    have near := distance_radius_mono _ _ _ _ _ _ source wanted pay weighted
    exact bound_congr (qsum_read_sub L R k (pairT H' u) (pairT H' v) left right).eqSymm
      (.eqRefl _) (.eqRefl _) near
  have total := prefix_bound F C (two*A) D args hC hD rows
  have diff := qsum_compile_sub (Γ := Γ) L R C l r
    (coefficient_first f gridPhase H C d V j p x z w)
    (coefficient_first g gridPhase H C d V j p y z w)
  exact bound_congr diff.eqSymm (by ipra_ring) (.eqRefl _) total

#print axioms origin_grid_phase_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGridPhaseTransfer
