import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootComplement
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootUnitReserve

/-! Relate the two actual finite observations of conjugate additive
roots, with an explicit error from the original phase clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootConjugateComplement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialRealPart (conjugate_product)
open GaussianMonicResidualRadius (bounded_difference_same_den monus_le_left)
open GaussianRationalConjugation (point point_bound point_congr point_one)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono_same)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (qone bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative)
open ChangedLevelPrimeIdentity (root_at_zero)
open CharacterCyclicRootMultiplication (cyclic_root_product cyclicProductBudget)
open CharacterRootComplement (complementProductBudget complementary_root_product)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootUnitReserve (root_norm_square_distance)
open CharacterRootWrappedProduct (root_sample_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def conjugateBudget : PTm n :=
  let M : PTm n := pw (num 3) (num 8)
  (two*M)*productBudget + M*(complementProductBudget+productBudget)

/-- The actual sample at the complementary residue is close to the
Gaussian-rational conjugate of the actual original root sample. -/
theorem complementary_root_conjugation (p h r s : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p h (monus h r)) (point (rootSample p h r)) conjugateBudget (unit s) := by
  let R := rootSample p h r
  let C := rootSample p h (monus h r)
  let V := point R
  let D := qsub C V
  let A := qmul R V
  let M : PTm n := pw (num 3) (num 8)
  let U := unit s
  have hU := unit_positive (Γ := Γ) s
  have rBound := root_sample_bounded p h r hh hr
  have cBound := root_sample_bounded p h (monus h r) hh (monus_le_left h r)
  have vBound := point_bound R M one (le_refl one) rBound
  have dBound : Γ ⊢[PRAAx] bounded D (two*M) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (bounded_difference_same_den C V M M one (le_refl one) cBound vBound)
  have unitA : Γ ⊢[PRAAx] distanceBounded A qone productBudget U :=
    distance_congr (conjugate_product R).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (root_norm_square_distance p h r s hh hr hp)
  have unitC := complementary_root_product p h r s hh hr hp
  have defect := distance_triangle_same (qmul R C) qone A _ _ U hU unitC
    (distance_symmetric _ _ _ _ hU unitA)
  have prod : Γ ⊢[PRAAx] bounded (qmul R D) (complementProductBudget+productBudget) U :=
    bound_congr (multiplication_difference R C V) (.eqRefl _) (.eqRefl _) defect
  have first := bounded_product_one_left hU dBound (distance_symmetric _ _ _ _ hU unitA)
  have second := bounded_product_one_left hU vBound prod
  have collapse : Γ ⊢[PRAAx] qadd (qmul D (qsub qone A)) (qmul V (qmul R D)) ≐ D := by
    have left := (multiplication_difference (Γ := Γ) D qone A).eqSymm.eqTrans
      (qsub_congr (qmul_one_right D (qsub_canonical C V)) (.eqRefl _))
    have right := (qmul_associative (Γ := Γ) V R D).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative V R) (.eqRefl D)).eqTrans (qmul_commutative A D))
    exact (qadd_congr left right).eqTrans ((qadd_commutative _ _).eqTrans
      (GaussianRationalLinearProduct.add_sub_right (qmul D A) D (qsub_canonical C V)))
  exact bound_congr collapse (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ U hU first second)

/-- Reduce the complementary exponent back into the original live residue range. -/
theorem complementary_root_residue (p h r s : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p h (rem (monus h r) h)) (point (rootSample p h r))
      conjugateBudget (unit s) := by
  ipra_rcases eq_or_ne r zero as hz | hne with [hh, hr, hp]
  · let Δ := (r ≐ zero) :: Γ
    have hd := (congrMonus (.eqRefl h) hz).eqTrans (monus_zero h)
    have hmod : Δ ⊢[PRAAx] rem h h ≐ zero :=
      (congrAp2 remF (by ipra_ring : Δ ⊢[PRAAx] h ≐ h*one+zero) (.eqRefl h)).eqTrans
        ((rem_add_mul (Common.pos_of_one_le hh) one zero).eqTrans (rem_zero h))
    have lhs : Δ ⊢[PRAAx] rootSample p h (rem (monus h r) h) ≐ rootSample p h zero := by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl p, .eqRefl h, (congrAp2 remF hd (.eqRefl h)).eqTrans hmod]
    have rhs : Δ ⊢[PRAAx] rootSample p h r ≐ rootSample p h zero := by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, .eqRefl h, hz]
    have one_root := root_at_zero p h hh
    have l := lhs.eqTrans one_root
    have v := (point_congr (rhs.eqTrans one_root)).eqTrans point_one
    exact distance_congr l.eqSymm v.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive s) (zero_le _)
        (GaussianRationalPowerDifference.distance_refl_zero qone (unit s) (unit_positive s)))
  · let Δ := neg (r ≐ zero) :: Γ
    have pos := OrderTactics.one_le_of_ne_zero hne
    have split := eq_add_of_le hr
    have hd : Δ ⊢[PRAAx] lt (monus h r) h := by ipra_le! with [pos, split]
    have read : Δ ⊢[PRAAx] rootSample p h (rem (monus h r) h) ≐ rootSample p h (monus h r) := by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl p, .eqRefl h, rem_small (Common.pos_of_one_le hh) hd]
    exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (complementary_root_conjugation p h r s hh hr hp)

def innerProductBudget : PTm n := pw (num 3) (num 8)*conjugateBudget+cyclicProductBudget

/-- The product of an actual additive root and an actual conjugate root
approximates the original root sample at the reduced difference. -/
theorem root_inner_product (p h a b s : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (ha : Γ ⊢[PRAAx] lt a h) (hb : Γ ⊢[PRAAx] lt b h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rootSample p h a) (point (rootSample p h b)))
      (rootSample p h (rem (a+monus h b) h)) innerProductBudget (unit s) := by
  let r := monus h b
  let k := rem r h
  let pos := Common.pos_of_one_le hh
  have hk := (div_mod_at (x := r) pos).andE₂
  have red : Γ ⊢[PRAAx] rem (a+k) h ≐ rem (a+r) h :=
    rem_add_congr pos (.eqRefl _) (Division.rem_idempotent pos)
  have target : Γ ⊢[PRAAx] rootSample p h (rem (a+k) h) ≐ rootSample p h (rem (a+r) h) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, .eqRefl h, red]
  have back := distance_symmetric _ _ _ _ (unit_positive s) (complementary_root_residue p h b s hh (le_of_lt hb) hp)
  have stage := distance_mul_left_one (unit_positive s) (root_sample_bounded p h a hh (le_of_lt ha)) back
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive s) stage
    (distance_congr (.eqRefl _) target (.eqRefl _) (.eqRefl _) (cyclic_root_product p h a k s hh ha hk hp))

#print axioms root_inner_product

#print axioms complementary_root_conjugation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootConjugateComplement
