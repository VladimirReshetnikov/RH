import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerScheduledUnit
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianSquaredNormUpper

/-! Arbitrarily fine unit-disk radius bounds for the original retained
character observations, using their existing Machin clock. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDyadicRadius

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (ofGaussian_represents)
open GaussianRationalReciprocal (qone bound_congr bounded_product_one_left)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootUnitReserve (root_norm_square_distance)
open CharacterPiRadius (natural_point_bounded)
open ChangedLevelCharacterSamples (sample)
open GeneratedExponentTables (count block block_entry)
open RawExponentTableProgram (totientT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A precision sufficient to make the radius excess at most 2^-s. -/
def phaseClock (s : PTm n) : PTm n := phasePrecisionFloor (s+s+num 14)

private theorem unit_scalar_represents : Γ ⊢[PRAAx]
    RationalArithmetic.represents (fstT (qone : PTm n)) (ZT.ofNat (one*one)) (one*one) := by
  have h := (ofGaussian_represents (Γ := Γ)
    (ComplexLogarithmRemainder.oneCode : PTm n) one (le_refl one)).andE₁
  apply GaussianRationalHorner.scalar_congr (.eqRefl _) _ (one_mul one).eqSymm h
  apply ZT.derive
  simp only [ComplexLogarithmRemainder.oneCode,ComplexLogarithmRemainder.eval_re_code,ZT.toZ_ofNat]
  ipra_simps
  ring

/-- The actual root sample has norm at most 1+2^-s. -/
theorem root_bound (p h r s : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phaseClock s) p) :
    Γ ⊢[PRAAx] bounded (rootSample p h r) (unit s+one) (unit s) := by
  let Z := rootSample p h r
  let t := s+s+num 14
  have budget : Γ ⊢[PRAAx] le (productBudget : PTm n) (num 16384) := by
    have e : Γ ⊢[PRAAx] (productBudget : PTm n) ≐ num 13124 := by
      unfold productBudget
      exact (congrAdd (congrMul (.eqRefl _) (pw_numeral 3 8)) (.eqRefl _)).eqTrans (by ipra_ring)
    exact le_congr e.eqSymm (.eqRefl _) (le_of_eq_add (d := num 3260) (by ipra_ring))
  have tPower : Γ ⊢[PRAAx] unit t ≐ unit (s+s)*num 16384 :=
    (pw_add two (s+s) (num 14)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 14))
  have pay : Γ ⊢[PRAAx] le (productBudget*unit (s+s)) (one*unit t) :=
    le_congr (.eqRefl _) ((mul_comm (num 16384) (unit (s+s))).eqTrans
      (tPower.eqSymm.eqTrans (one_mul _).eqSymm)) (mul_le_mul_right _ budget)
  have hs := unit_positive (Γ := Γ) (s+s)
  have near := distance_radius_mono _ _ _ _ one (unit (s+s)) (unit_positive t) hs pay
    (root_norm_square_distance p h r t hh hr hp)
  have upper := RationalValueBounds.upper_of_radius _ _ _ _
    (GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ hs near)
  have eq : Γ ⊢[PRAAx] fstT (RationalGaussianEmbedding.embed (qnormSq Z)) ≐ qnormSq Z :=
    (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
      (GaussianRationalMetric.qnormSq_canonical _))
  have upper' := RationalValueBounds.upper_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _) upper
  exact bound_congr (.eqRefl _) (by ipra_ring) (one_mul _)
    (GaussianSquaredNormUpper.bound_of_dyadic_squared_upper Z _ one one s
      (le_refl _) unit_scalar_represents upper')

/-- The bound at a live slot uses the actual visibility bit, so it also
covers the zero values of a character off the units. -/
theorem sample_bound (q ordinal c N s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phaseClock s) c) :
    Γ ⊢[PRAAx] bounded (sample q ordinal c N) (unit s+one) (unit s) := by
  let T := entry (block q) ordinal
  let h := fstT T
  let d := entry (sndT T) (rem N q)
  let b := monus one (eqb d zero)
  have order : Γ ⊢[PRAAx] h ≐ totientT q :=
    (congrFst (block_entry q ordinal ho)).eqTrans (fst_pair _ _)
  have hh : Γ ⊢[PRAAx] le one h :=
    le_congr (.eqRefl _) order.eqSymm (Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos hq))
  have hd : Γ ⊢[PRAAx] le (monus d one) h :=
    le_of_lt (RetainedCharacterCycle.packet_exponent_lt q ordinal (rem N q) hq ho (rem_lt' hq N))
  have mask : Γ ⊢[PRAAx] bounded (StandardGaussianFiniteFolds.naturalPoint b) one one :=
    bounded_radius_mono_one (Common.monus_le_self one (eqb d zero)) (natural_point_bounded b)
  change Γ ⊢[PRAAx] bounded
    (GaussianRationalHorner.qmul (StandardGaussianFiniteFolds.naturalPoint b) (rootSample c h (monus d one)))
      (unit s+one) (unit s)
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product_one_left (unit_positive s) mask (root_bound c h (monus d one) s hh hd hc))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDyadicRadius
