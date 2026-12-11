import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalDivisionByNatural
import IPRADerivations.Analysis.Polynomials.Coefficients.Operations.GaussianRationalCoefficientRecursion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussNonunitFrequency
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussTotientEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussUnitEnergy

/-! The squared norm of the actual retained quadratic twist Gauss sum
approaches the full modulus at an explicit dyadic rate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussNorm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootSeparation (separationDenominator separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalCoefficientRecursion (inversePoint scale_recovery)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_symmetric distance_triangle_same)
open GaussianRationalDivisionByNatural (inverse_bound)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at subst_sum)
open GaussianRationalFrequencyEnergy (energyBody)
open GaussianRationalHorner (qmul qzero qmul_canonical ofGaussian_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GeneratedExponentTables (count subst_count)
open MetricTactics (distance_zero_of_bounded)
open PrincipalMeanFreeTable (natural_radius)
open QSumTactics (qsum_distance_bounded)
open RawExponentTableProgram (totientT subst_totientT)
open RetainedCharacterCycle (modulus_at_least_two)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces)
open TwistThetaGaussFrequency (frequencyBody frequencySum)
open TwistThetaGaussNonunitFrequency (nonunitBudget nonunit_frequency_bound)
open TwistThetaGaussPermutation (data)
open TwistThetaGaussPairEnergy (energySum energy_at payload subst_payload)
open TwistThetaGaussParseval (pairBudget)
open TwistThetaGaussTotientEnergy
  (frequency_totient unitBody unit_at unit_mask_unit unit_mask_nonunit weighted_unit_mass totientEnergy)
open TwistThetaGaussUnitEnergy
  (gaussSum normProduct subst_normProduct transformRadius sampleRadius multiplierBudget unitEnergyBudget
    frequency_bounded unit_frequency_energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frequencyEnergyBudget (q d : PTm n) : PTm n :=
  unitEnergyBudget (q*d)+transformRadius (q*d)*nonunitBudget q d

def normBudget (q d : PTm n) : PTm n :=
  let H := q*d
  H*frequencyEnergyBudget q d + ((H*H)*pairBudget H sampleRadius+H*(H*productBudget))

private theorem nonunit_frequency_energy (Q target d c p k s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hn : Γ ⊢[PRAAx] neg (gcd k (conductor Q target*d) ≐ one))
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    Γ ⊢[PRAAx] distanceBounded (normProduct (frequencySum q o d c p k)) qzero
      (transformRadius (q*d)*nonunitBudget q d) (unit s) := by
  intro q o
  let H := q*d
  let Y := frequencySum q o d c p k
  have pick := selected_induces Q target hQ ht
  have qpos := Common.pos_of_one_le pick.andE₁
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_mul q d pick.andE₁ (le_trans (le_succ_self one) hd.andE₁)
  have coarse := frequency_bounded q o d c p k qpos pick.andE₂.andE₂.andE₁ hH
  have small := nonunit_frequency_bound Q target d c p k s hQ ht hd hodd hcop hn hs hc
  have hD := unit_positive (Γ := Γ) s
  exact distance_congr (qmul_commutative (point Y) Y) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_zero_of_bounded hD (bounded_product_one_left hD (point_bound _ _ _ (le_refl one) coarse) small))

private theorem frequency_energy_at (Q target d c p k s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hk : Γ ⊢[PRAAx] lt k (conductor Q target*d))
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    let H := q*d
    let gaussSquare := normProduct (gaussSum q o d c p)
    Γ ⊢[PRAAx] distanceBounded (inst2 (energyBody frequencyBody) k (pairT H (payload q o d c p)))
      (inst2 (multiplyBody unitBody) k (pairT gaussSquare H)) (frequencyEnergyBudget q d) (unit s) := by
  intro q o H gaussSquare
  have left := energy_at (Γ := Γ) q o d c p k
  have right := multiply_body_at (Γ := Γ) unitBody gaussSquare k H
  rw [unit_at] at right
  refine .orE (eq_or_ne (gcd k H) one) ?_ ?_
  · ipra_branch hu with [hQ, ht, hd, hodd, hk, hc, left, right]
    have pick := selected_induces Q target hQ ht
    have qpos := Common.pos_of_one_le pick.andE₁
    have close := unit_frequency_energy q o d c p k s
      (modulus_at_least_two q o qpos pick.andE₂.andE₂.andE₁) pick.andE₂.andE₂.andE₁ hd hodd hk hu hc
    have hit := right.eqTrans ((qmul_congr (.eqRefl gaussSquare) (unit_mask_unit H k hu)).eqTrans
      (qmul_one_right gaussSquare (qmul_canonical _ _)))
    exact distance_congr left.eqSymm hit.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive s) (le_add_right _ _) close)
  · ipra_branch hu with [hQ, ht, hd, hodd, hcop, hs, hc, left, right]
    have close := nonunit_frequency_energy Q target d c p k s hQ ht hd hodd hcop hu hs hc
    have miss := right.eqTrans ((qmul_congr (.eqRefl gaussSquare) (unit_mask_nonunit H k hu)).eqTrans (qmul_zero_right gaussSquare))
    exact distance_congr left.eqSymm miss.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive s) (le_add_left _ _) close)

private theorem subst_separation_precision {m : ℕ} (σ : Fin n → PTm m) (H : PTm n) :
    Syn.subst σ (separationPrecision H) = separationPrecision (Syn.subst σ H) := by
  simp only [separationPrecision, GaussianRootSchedule.subst_binaryLength, PTm.subst_mul, PTm.subst_add,
    CharacterRootQuarterSeparation.halfTurnDenominator, CharacterRootQuarterFactors.separationFactor,
    CharacterRootQuarterProduct.fourthPowerBudget, CharacterRootComplement.complementProductBudget,
    CharacterRootPhaseCutoffs.productBudget, two, one, PTm.subst_succ, PTm.subst_zero, pw, subst_ap2, PTm.subst_num]

private theorem subst_gauss_sum {m : ℕ} (σ : Fin n → PTm m) (q o d c p : PTm n) :
    Syn.subst σ (gaussSum q o d c p) =
      gaussSum (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ d) (Syn.subst σ c) (Syn.subst σ p) := by
  simp only [TwistThetaGaussUnitEnergy.gaussSum, TwistThetaGaussPermutation.data, subst_sum,
    subst_pairT, PTm.subst_mul, PTm.subst_zero]

private theorem subst_frequency_energy_budget {m : ℕ} (σ : Fin n → PTm m) (q d : PTm n) :
    Syn.subst σ (frequencyEnergyBudget q d) = frequencyEnergyBudget (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [frequencyEnergyBudget, unitEnergyBudget, nonunitBudget, transformRadius, sampleRadius,
    multiplierBudget, productBudget, cyclicProductBudget,
    CharacterRootWrappedProduct.wrapBudget, separationDenominator, CharacterRootQuarterSeparation.halfTurnDenominator,
    CharacterRootQuarterFactors.separationFactor, subst_totientT, two, one, PTm.subst_succ, PTm.subst_zero,
    PTm.subst_num, PTm.subst_mul, PTm.subst_add, pw, subst_ap2]

/-- The actual Fourier energy compares to the Gauss energy multiplied
by the exact number of unit frequencies. -/
theorem energy_as_totient_multiple (Q target d c p s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    let H := q*d
    Γ ⊢[PRAAx] distanceBounded (energySum q o d c p)
      (qmul (normProduct (gaussSum q o d c p)) (StandardGaussianFiniteFolds.naturalPoint (totientT H)))
      (H*frequencyEnergyBudget q d) (unit s) := by
  intro q o H
  let gaussSquare := normProduct (gaussSum q o d c p)
  have copShift : Γ.map Fm.shift ⊢[PRAAx] gcd (conductor (Syn.shift Q) (Syn.shift target)) (Syn.shift d) ≐ one := by
    simpa only [Syn.shift, RetainedPrimitivePacket.subst_conductor] using Gcd.shift_coprime hcop
  have rows := qsum_distance_bounded (energyBody frequencyBody) (multiplyBody unitBody) H
    (pairT H (payload q o d c p)) (pairT gaussSquare H) (frequencyEnergyBudget q d) (unit s) (unit_positive s) (by
      ipra_enter [hk] with [hQ, ht, hd, hodd, hs, hc] using
        [q, o, H, gaussSquare, subst_normProduct, subst_gauss_sum, subst_pairT, subst_payload,
          RetainedPrimitivePacket.subst_conductor, RetainedPrimitivePacket.subst_primitiveOrdinal, subst_count,
          LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, par, subst_gcd', subst_totientT,
          subst_separation_precision, phasePrecisionFloor, subst_frequency_energy_budget,
          PTm.subst_mul, unit, pw, subst_ap1, subst_ap2]
      let sh (r : PTm n) := Syn.shift r
      exact frequency_energy_at (sh Q) (sh target) (sh d) (sh c) (sh p) (var 0) (sh s)
        hQ ht hd hodd copShift.wk hk hs hc)
  exact distance_congr (.eqRefl _) (weighted_unit_mass H p gaussSquare) (.eqRefl _) (.eqRefl _) rows

/-- The squared modulus of the actual Gauss sample is close to the
native twist modulus. The denominator retains the positive totient factor. -/
theorem gauss_norm_square (Q target d c p s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hFull : Γ ⊢[PRAAx] le (separationPrecision (conductor Q target*d)) s)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    let H := q*d
    Γ ⊢[PRAAx] distanceBounded (normProduct (gaussSum q o d c p)) (naturalPoint H)
      (normBudget q d) (totientT H*unit s) := by
  intro q o H
  let gaussSquare := normProduct (gaussSum q o d c p)
  let P := naturalPoint H
  let m := totientT H
  let Pm := StandardGaussianFiniteFolds.naturalPoint m
  have pick := selected_induces Q target hQ ht
  have qpos := Common.pos_of_one_le pick.andE₁
  have qtwo := modulus_at_least_two q o qpos pick.andE₂.andE₂.andE₁
  have dpos := Common.pos_of_two_le hd.andE₁
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_mul q d pick.andE₁ (Common.one_le_of_pos dpos)
  have hm : Γ ⊢[PRAAx] le one m := Common.one_le_of_pos (phi_pos (Common.pos_of_one_le hH))
  have hD := unit_positive (Γ := Γ) s
  have part := energy_as_totient_multiple Q target d c p s hQ ht hd hodd hcop hs hc
  have mass := frequency_totient q o d c p s qtwo dpos pick.andE₂.andE₂.andE₁ hFull hp hc
  have total := distance_triangle_same _ _ _ _ _ _ hD (distance_symmetric _ _ _ _ hD part) mass
  have read (z : PTm n) : Γ ⊢[PRAAx] qmul z Pm ≐ natScale m z :=
    (qmul_commutative z Pm).eqTrans ((qmul_congr (natural_radius m).eqSymm (.eqRefl z)).eqTrans
      (natScale_as_product m z).eqSymm)
  have scaled := distance_congr (read gaussSquare) (read P) (.eqRefl _) (.eqRefl _) total
  have normalized := distance_mul_left hm hD (inverse_bound m hm) scaled
  exact distance_congr (scale_recovery m gaussSquare hm (qmul_canonical _ _))
    (scale_recovery m P hm (ofGaussian_canonical _ _ (le_refl one))) (one_mul _) (.eqRefl _) normalized

#print axioms energy_as_totient_multiple
#print axioms gauss_norm_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussNorm
