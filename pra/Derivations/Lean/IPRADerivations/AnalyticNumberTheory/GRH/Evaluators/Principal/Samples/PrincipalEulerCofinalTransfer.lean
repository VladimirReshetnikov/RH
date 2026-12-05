import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalEulerCofinalReference

/-! Transfer the later Möbius floor to both original sample clocks. The
two errors use the common denominator 8R(32+64R), independently of the
length and precision needed by the later Euler product. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerCofinalTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalDistanceOrder (distance_radius_mono)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalTaylorSharedObservation (rawCorrected rowCost)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RawCharacterDyadicRate (gap)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open PrincipalRegularizedCofinalTail (cutoff commonPhaseClock cost)
open PrincipalEulerHeadFloor (denominatorLinear)
open PrincipalEulerCofinalReference (steps phase weight denominator_positive)
open RetainedMobiusCutoffInverse (pays_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (R : PTm n) : PTm n := num 8*(R*denominatorLinear R)

theorem original_floor (q J τ K p a b tp tn R T Z C B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (hT : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tp tn b) T one)
    (hZ : Γ ⊢[PRAAx] bounded (centeredQuery J a b tp tn b) Z one)
    (hC : Γ ⊢[PRAAx] bounded (PrincipalMeanFreePrefix.regularizingFactor (anchor J) (centeredQuery J a b tp tn b)) C one)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tp tn b) B one)
    (hTs : Γ ⊢[PRAAx] le T (cutoff q two τ)) (hB : Γ ⊢[PRAAx] le (num 10*B) (cutoff q two τ))
    (hpK : Γ ⊢[PRAAx] le p K)
    (tail : Γ ⊢[PRAAx] le ((two*cost q T C B two)*scale R) (unit τ))
    (row : Γ ⊢[PRAAx] le (rowCost (cutoff q two τ) (anchor J) Z (num 4)*scale R) (unit p)) :
    Γ ⊢[PRAAx] lower (rawCorrected (cutoff q two τ) q K p a b tp tn b (anchor J) (centeredQuery J a b tp tn b))
      one (num 4*(R*denominatorLinear R)) := by
  let u := steps R
  let P := phase q τ R p a b tp tn B
  let K' := weight q τ R K P a b tp tn
  let H := cutoff q two τ
  let A := anchor J
  let z := centeredQuery J a b tp tn b
  let g := R*denominatorLinear R
  let E := scale R
  let U := rawCorrected (cutoff q two (τ+u)) q K' P a b tp tn b A z
  let V := rawCorrected H q K' P a b tp tn b A z
  let W := rawCorrected H q K p a b tp tn b A z
  let t := two*cost q T C B two
  have gpos : Γ ⊢[PRAAx] le one g := positive_product _ _ hr (denominator_positive R)
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ _) gpos
  have hH : Γ ⊢[PRAAx] le one H := positive_product _ _ hq (unit_positive _)
  have hPk : Γ ⊢[PRAAx] le (p+commonPhaseClock q τ u a b tp tn b B two) P := le_add_right _ _
  have hK' : Γ ⊢[PRAAx] le (K+rawClock P b) K' := pays_floor _ _ _ _ _ _ _ _
  have val := PrincipalEulerCofinalReference.late_floor q J τ R K p a b tp tn B hq hb hr hg
  have base : Γ ⊢[PRAAx] lower U ((two+one)+one) E := lower_weaken _ _ _ _ _ hE
    (positive_product _ _ Common.one_le_two gpos)
    (le_of_eq_add (d := zero) (by dsimp [E,scale,g]; ipra_ring)) val
  have compare := PrincipalRegularizedCofinalTail.cofinal_at_later q τ u K' P a b tp tn b T two A z C B hq hb
    (le_trans hg.andE₁ (by ipra_le sl (zero_le a))) hb hT hTs hB hC hs (QuarticTaylorBudgets.anchor_positive J)
    (.eqRefl _) (le_trans (le_add_left _ p) hPk) (le_trans (le_add_left _ K) hK')
  have e : Γ ⊢[PRAAx] le (t*E*pred (unit u)) (unit τ*unit u) := le_trans
    (mul_le_mul_left (t*E) (le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive u)).eqSymm (le_succ_self _))) (mul_le_mul_right (unit u) tail)
  have err := distance_radius_mono U V _ _ one E (unit_positive _) hE
    (le_congr (by dsimp [t]; ipra_ring) ((pw_add two τ u).eqSymm.eqTrans (one_mul _).eqSymm) e) compare
  have middle := lower_after_error U V (two+one) one E (le_refl one) hE base err
  have retimed := PrincipalRawPrefixRetiming.corrected_later H q K K' p P a b tp tn b A z Z hq hH hb hb hZ hpK
    (le_trans (le_add_right _ _) hK') (le_trans (le_add_right _ _) hPk)
  have err' := distance_radius_mono V W _ _ one E (unit_positive p) hE
    (le_congr (.eqRefl _) (one_mul _).eqSymm row) retimed
  have original := lower_after_error V W two one E (le_refl one) hE middle err'
  exact lower_weaken _ one (num 4*g) two E (positive_product _ _ (Common.one_le_succ _) gpos) hE
    (le_of_eq_add (d := zero) (by dsimp [E,scale,g]; ipra_ring)) original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerCofinalTransfer
