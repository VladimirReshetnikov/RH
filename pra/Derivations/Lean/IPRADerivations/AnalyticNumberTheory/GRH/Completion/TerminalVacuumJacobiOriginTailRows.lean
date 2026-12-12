import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDyadicDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootUnitReserve

/-! Normalizer tail rows have a dyadic bound at a paid Gaussian clock.
The exact observed root norm uses its independent native phase clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiOriginTailRows

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootUnitReserve (root_sample_unit_reserve)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product bound_congr)
open MetricTactics (bounded_sum_same)
open TerminalVacuumJacobiDyadicDecay (decay_at)
open TerminalVacuumJacobiOrigin (phase spatial term time timeDenominator original_row)
open TerminalVacuumJacobiOriginSchedule (ceiling lateIndex denominator_positive tail_time lowerDenominator)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumJacobiWindow (body data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

theorem paired_tail_row (p q c d k : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c) (pLate : Γ ⊢[PRAAx] le (num 552) p)
    (qLate : Γ ⊢[PRAAx] le (num 32*unit (lateIndex c d k)) (unit q)) :
    Γ ⊢[PRAAx] bounded (inst2 body (succ k) (data p q one c d (ZT.ofNat zero) (ZT.ofNat zero)))
      (num 9) (num 4*unit (lateIndex c d k)) := by
  let R := lateIndex c d k
  let U := unit R
  let V := unit q
  have hU := unit_positive (Γ := Γ) R
  have hV := unit_positive (Γ := Γ) q
  have h8 := Common.one_le_mul (num 16) U (by ipra_le!) hU
  have raw := decay_at R (time c (succ k)) (timeDenominator d) q (denominator_positive d hd)
    (tail_time c d k hd scale)
  have pay : Γ ⊢[PRAAx] le ((V+two*U)*(num 16*U)) (num 17*(U*V)) := by
    change Γ ⊢[PRAAx] le (num 32*U) V at qLate
    ipra_le 𝔞 U*sl qLate
  have gauss : Γ ⊢[PRAAx] bounded (spatial q c d (succ k)) (num 17) (num 16*U) :=
    bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ hU hV) h8 pay raw
  let o := phaseOrder (one : PTm n)
  let m := TerminalVacuumJacobiOrigin.odd (succ k)
  let a := LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean.remainder (ZT.ofNat (m*m)) o
  have ho := order_positive (Γ := Γ) one (le_refl one)
  have phaseBound : Γ ⊢[PRAAx] bounded (phase p (succ k)) (num 65) (num 64) :=
    root_sample_unit_reserve p o a ho (le_of_lt (LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean.remainder_range _ _ ho)) pLate
  have h64 : Γ ⊢[PRAAx] le one (num 64 : PTm n) := by ipra_le!
  have product := bounded_product _ _ _ _ _ _ h8 h64 gauss phaseBound
  have hD := Common.one_le_mul _ _ h8 h64
  have twice := bounded_sum_same hD product product
  have fit : Γ ⊢[PRAAx] le
      ((num 17*num 65+num 17*num 65)*(num 4*U)) (num 9*((num 16*U)*num 64)) := by
    ipra_le 376*𝔞 U
  exact bound_congr (original_row p q c d (succ k)).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hD (Common.one_le_mul _ _ (by ipra_le!) hU) fit twice)

/-- The time floor pays the full geometric decay factor in the
literal tail row, uniformly in the torsion modulus at the origin. -/
theorem geometric_tail_row (p q c d k : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c) (pLate : Γ ⊢[PRAAx] le (num 552) p)
    (qLate : Γ ⊢[PRAAx] le (num 32*unit (lateIndex c d k)) (unit q)) :
    Γ ⊢[PRAAx] bounded (inst2 body (succ k) (data p q one c d (ZT.ofNat zero) (ZT.ofNat zero)))
      (num 9) (num 16*lowerDenominator c d*pw (num 8) k) := by
  let T := ceiling c d
  let V := unit (lateIndex c d k)
  let B := lowerDenominator c d
  let P := pw (num 8) k
  have step : Γ ⊢[PRAAx] V ≐ pw (num 4) T*(pw (num 16) k*num 4) := by
    unfold V lateIndex unit
    exact (pw_add two _ _).eqTrans (congrMul
      ((pw_pow two two T).eqSymm.eqTrans (congrAp2 powF (.eqRefl T) (pw_numeral 2 2)))
      ((pw_add two _ _).eqTrans (congrMul
        ((pw_pow two (num 4) k).eqSymm.eqTrans (congrAp2 powF (.eqRefl k) (pw_numeral 2 4)))
        (pw_numeral 2 2))))
  have lo : Γ ⊢[PRAAx] le (num 4*B*P) V := by
    have lead : Γ ⊢[PRAAx] le B (pw (num 4) T) := pw_le_pw T (by ipra_le!)
    have tail : Γ ⊢[PRAAx] le P (pw (num 16) k) := pw_le_pw k (by ipra_le!)
    exact le_congr (by ipra_ring) step.eqSymm
      (Common.mul_le_mul lead (mul_le_mul_right (num 4) tail))
  have fit : Γ ⊢[PRAAx] le (num 9*(num 16*B*P)) (num 9*(num 4*V)) := by
    ipra_le 36*sl lo
  have posB : Γ ⊢[PRAAx] le one B := GaussianFactorBudget.power_positive _ _ (by ipra_le!)
  have posP : Γ ⊢[PRAAx] le one P := GaussianFactorBudget.power_positive _ _ (by ipra_le!)
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ (by ipra_le!) (unit_positive _))
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) posB) posP) fit
    (paired_tail_row p q c d k hd scale pLate qLate)

#print axioms paired_tail_row
#print axioms geometric_tail_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiOriginTailRows
