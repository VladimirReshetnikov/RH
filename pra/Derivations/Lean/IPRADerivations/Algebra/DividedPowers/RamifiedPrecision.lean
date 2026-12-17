import IPRADerivations.Algebra.DividedPowers.RamifiedQuadratic
import IPRADerivations.Algebra.DividedPowers.CurveActionPrecision
import IPRADerivations.Algebra.FiniteAlgebra.Monic.WeightedRootReduction
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection
import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # The ramified action at every length and precision below a long one

`ramified_quadratic_action` derives the ramified action and its scalar from the
action of `√−p` over the quadratic packet, at a length `d ≥ 2p² + 2p` and a
precision `k > d`. The criteria use the precision `2e` at the length `e`, so
short lengths were not covered.

Here the same hypothesis, at one length `e + t ≥ 2p² + 2p` and precision
`k > e + t`, gives the action at the length `e` and any precision `m` with
`1 ≤ m ≤ k`, for the weighted packet that the criterion forms at precision `m`
(`ramified_quadratic_action_at`). The proof reduces the action of precision `k`
by `curve_action_shorter_precision` and identifies the reduced objects:

* the inverse of `b` modulo `p^k` reduces to the inverse modulo `p^m`
  (`inverse_precision`), so the units `−1/b²` agree modulo `p^m`
  (`ramified_unit_precision`);
* the weighted relation with unit `u` reduces to the weighted relation with any
  unit congruent to `u` (`weighted_root_precision`);
* the reduction sends scalars to scalars and powers of the generator to powers
  of the generator.

The series of the action at precision `m` is the reduction of the one at
precision `k`; the statement gives its existence. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rootOf subst_rootOf)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_weighted_root project_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open Primes (prime)
open Coefficients CoordinateCoefficients PackedMonicCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The computed inverse of `b` modulo `p^k` reduces to the computed inverse modulo `p^j`. -/
theorem inverse_precision (p j k b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le one j) (hjk : Γ ⊢[PRAAx] le j k) (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero)) :
    Γ ⊢[PRAAx] rem (primePowerInverse p k b) (pw p j) ≐ rem (primePowerInverse p j b) (pw p j) := by
  let Q := pw p j
  let q := pw p k
  let ik := primePowerInverse p k b
  let ij := primePowerInverse p j b
  have h2 := hp.andE₁
  have pp := Common.pos_of_one_le (le_trans Common.one_le_two h2)
  have hQ : Γ ⊢[PRAAx] le two Q := le_trans h2 (le_base_pw hj)
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw (le_trans hj hjk))
  have posQ := Common.pos_of_one_le (le_trans Common.one_le_two hQ)
  have posq := Common.pos_of_one_le (le_trans Common.one_le_two hq)
  have factor : Γ ⊢[PRAAx] q ≐ Q * quo q Q := eq_of_dvd' posQ (pw_dvd_pw pp hjk)
  have one_rem : Γ ⊢[PRAAx] rem one Q ≐ one := (Division.div_mod_of_lt posQ hQ).andE₂
  have big : Γ ⊢[PRAAx] rem (ik * b) q ≐ one := prime_power_inverse p k b hp (le_trans hj hjk) hb
  have low : Γ ⊢[PRAAx] rem (ik * b) Q ≐ one :=
    (Division.rem_rem_of_mul posQ posq factor).eqSymm.eqTrans
      ((congrAp2 remF big (.eqRefl Q)).eqTrans one_rem)
  have small : Γ ⊢[PRAAx] rem (ij * b) Q ≐ one := prime_power_inverse p j b hp hj hb
  have A : Γ ⊢[PRAAx] rem (ik * (ij * b)) Q ≐ rem (ik * one) Q :=
    rem_mul_congr2 posQ (.eqRefl (rem ik Q)) (small.eqTrans one_rem.eqSymm)
  have B : Γ ⊢[PRAAx] rem ((ik * b) * ij) Q ≐ rem (one * ij) Q :=
    rem_mul_congr2 posQ (low.eqTrans one_rem.eqSymm) (.eqRefl (rem ij Q))
  have assoc : Γ ⊢[PRAAx] ik * (ij * b) ≐ (ik * b) * ij := by ipra_ring
  exact (congrAp2 remF (Common.mul_one_right ik).eqSymm (.eqRefl Q)).eqTrans
    (A.eqSymm.eqTrans ((congrAp2 remF assoc (.eqRefl Q)).eqTrans
      (B.eqTrans (congrAp2 remF (one_mul ij) (.eqRefl Q)))))

/-- `p^k − 1` and `p^j − 1` are congruent modulo `p^j`, `1 ≤ j ≤ k`. -/
theorem pred_power_precision (p j k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le one j) (hjk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] rem (pred (pw p k)) (pw p j) ≐ rem (pred (pw p j)) (pw p j) := by
  have h2 := hp.andE₁
  have pp := Common.pos_of_one_le (le_trans Common.one_le_two h2)
  have hQ : Γ ⊢[PRAAx] le two (pw p j) := le_trans h2 (le_base_pw hj)
  have hq : Γ ⊢[PRAAx] le two (pw p k) := le_trans h2 (le_base_pw (le_trans hj hjk))
  have posQ := Common.pos_of_one_le (le_trans Common.one_le_two hQ)
  exact (pred_rem_of_dvd (pw p j) (pw p k) (le_trans Common.one_le_two hQ)
    (le_trans Common.one_le_two hq) (pw_dvd_pw pp hjk)).eqTrans
      (Division.div_mod_of_lt posQ (Common.pred_lt posQ)).andE₂.eqSymm

/-- The units `−1/b²` of the ramified packet at precisions `k` and `j ≤ k` agree modulo `p^j`. -/
theorem ramified_unit_precision (p j k b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le one j) (hjk : Γ ⊢[PRAAx] le j k) (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero)) :
    Γ ⊢[PRAAx]
      rem (pred (pw p k) * (primePowerInverse p k b * primePowerInverse p k b)) (pw p j) ≐
      rem (pred (pw p j) * (primePowerInverse p j b * primePowerInverse p j b)) (pw p j) := by
  have hQ : Γ ⊢[PRAAx] le two (pw p j) := le_trans hp.andE₁ (le_base_pw hj)
  have posQ := Common.pos_of_one_le (le_trans Common.one_le_two hQ)
  have inv := inverse_precision p j k b hp hj hjk hb
  exact rem_mul_congr2 posQ (pred_power_precision p j k hp hj hjk) (rem_mul_congr2 posQ inv inv)

/-- The weighted relation `X^F = c·u` modulo `p^k` reduces modulo `p^j` to the weighted relation
with any unit congruent to `u` modulo `p^j`. -/
theorem weighted_root_precision (p j k F c u u' : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le one j) (hjk : Γ ⊢[PRAAx] le j k) (hF : Γ ⊢[PRAAx] le one F)
    (hu : Γ ⊢[PRAAx] rem u (pw p j) ≐ rem u' (pw p j)) :
    Γ ⊢[PRAAx] residueRelation (pw p k) (pw p j) F (weightedRoot (pw p k) c u) ≐
      weightedRoot (pw p j) c u' := by
  have h2 := hp.andE₁
  have pp := Common.pos_of_one_le (le_trans Common.one_le_two h2)
  have hQ : Γ ⊢[PRAAx] le two (pw p j) := le_trans h2 (le_base_pw hj)
  have hq : Γ ⊢[PRAAx] le two (pw p k) := le_trans h2 (le_base_pw (le_trans hj hjk))
  have posQ := Common.pos_of_one_le (le_trans Common.one_le_two hQ)
  have factor : Γ ⊢[PRAAx] pw p k ≐ pw p j * quo (pw p k) (pw p j) := eq_of_dvd' posQ (pw_dvd_pw pp hjk)
  have cu : Γ ⊢[PRAAx] rem (c * u) (pw p j) ≐ rem (c * u') (pw p j) :=
    rem_mul_congr2 posQ (.eqRefl (rem c (pw p j))) hu
  refine (residue_weighted_root (pw p k) (pw p j) F c u _ (le_trans Common.one_le_two hQ)
    (le_trans Common.one_le_two hq) hF factor).eqTrans ?_
  unfold weightedRoot
  ipra_rw [cu] using [subst_rootOf]

variable [Coefficients]

private theorem scale_congr_left (q F A : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F b A := by
  ipra_rw [h] using [subst_coeffScale]

private theorem action_congr (p k D I J R S U T d a a' P P' b f : PTm n)
    (ea : Γ ⊢[PRAAx] a ≐ a') (eP : Γ ⊢[PRAAx] P ≐ P')
    (h : Γ ⊢[PRAAx] projectedCurveAction p k D I J R S U T d a P b f) :
    Γ ⊢[PRAAx] projectedCurveAction p k D I J R S U T d a' P' b f := by
  unfold projectedCurveAction at h ⊢
  dsimp only at h ⊢
  refine .andI ?_ h.andE₂
  have first := h.andE₁
  ipra_rw [ea,eP] at first using [subst_jetRescale,subst_evalJet,subst_translatedCoordinate,pw]
  exact first

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- The ramified action and its scalar at the length `e` and any precision `m ≤ k`, from the action
of `√−p` over the quadratic packet at one length `e + t ≥ 2p² + 2p` and precision `k > e + t`. -/
theorem ramified_quadratic_action_at (p k m I S S₀ S' e t c₀ g₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hI : Γ ⊢[PRAAx] le two I) (hIp : Γ ⊢[PRAAx] succ I ≐ p)
    (hm : Γ ⊢[PRAAx] le one m) (hmk : Γ ⊢[PRAAx] le m k) (he : Γ ⊢[PRAAx] le one e)
    (hd : Γ ⊢[PRAAx] le (p * p + p * p + p + p) (e+t)) (hdk : Γ ⊢[PRAAx] lt (e+t) k)
    (sym : Γ ⊢[PRAAx] jetRescale (pw p k) two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ (succ (e+t))
        (basis (pw p k) two one)
        (translatedCoordinate p k two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ (e+t)
          (coeffScalar (pw p k) two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ c₀)) ≐
      evalJet (pw p k) two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ (e+t) (succ (e+t))
        (translatedCoordinate p k two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ (e+t)
          (coeffScalar (pw p k) two (weightedRoot (pw p k) (pred (pw p k)) p) S₀ c₀)) g₀) :
    let b := entry (entry g₀ p) zero
    let Q := pw p m
    let D := I + I
    let i := primePowerInverse p m b
    let R := weightedRoot Q p (pred Q * (i * i))
    let P := coeffScale Q D (pred Q * b) (generatorPower Q D R S' I)
    let a := coeffScalar Q D R S' c₀
    ∃ f : PTm n, Γ ⊢[PRAAx] neg (rem b p ≐ zero) ⋏ scalarCurveAction p m D I R S' e a P b f := by
  intro b Q D i R P a
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have h := ramified_quadratic_action p k I S S₀ (e+t) c₀ g₀ hp odd hI hIp hd hdk sym
  let q := pw p k
  let ik := primePowerInverse p k b
  let Rk := weightedRoot q p (pred q * (ik * ik))
  let Pk := coeffScale q D (pred q * b) (generatorPower q D Rk S I)
  let ak := coeffScalar q D Rk S c₀
  have hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero) := h.andE₁
  have h2 := hp.andE₁
  have pp := Common.pos_of_one_le (le_trans Common.one_le_two h2)
  have hk : Γ ⊢[PRAAx] le one k := le_trans hm hmk
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have hQ : Γ ⊢[PRAAx] le two Q := le_trans h2 (le_base_pw hm)
  have posq := le_trans Common.one_le_two hq
  have posQ := le_trans Common.one_le_two hQ
  have dv : Γ ⊢[PRAAx] dvd Q q := pw_dvd_pw pp hmk
  have hD1 : Γ ⊢[PRAAx] le one D := le_trans (le_trans Common.one_le_two hI) (le_add_right I I)
  have hRk : Γ ⊢[PRAAx] lt Rk (pw q D) := weighted_root_lt q p D _ posq hD1
  have hR : Γ ⊢[PRAAx] lt R (pw Q D) := weighted_root_lt Q p D _ posQ hD1
  have eR : Γ ⊢[PRAAx] residueRelation q Q D Rk ≐ R :=
    weighted_root_precision p m k D p _ _ hp hm hmk hD1 (ramified_unit_precision p m k b hp hm hmk hb)
  have hom0 := full_hom q Q D Rk S S' hq hQ dv hD1 hRk
  have hom : Γ ⊢[PRAAx] coeffHom projectBody q D Rk S Q D R S' (pairT Q D) := by
    ipra_rw [eR] at hom0 using [subst_coeffHom]
    exact hom0
  have act := curve_action_shorter_precision p m k D I I Rk S R S' zero zero e t ak Pk b _
    hp hm hmk hD1 hRk hR (le_add_right I I) he hom h.andE₂
  have ea : Γ ⊢[PRAAx] inst2 projectBody ak (pairT Q D) ≐ a :=
    (coeff_map_scale_of_hom projectBody q D Rk S Q D R S' (pairT Q D) c₀ (coeffUnit q D Rk S)
      hq hD1 hRk hQ hD1 hR hom).eqTrans (scalar_right_congr Q D c₀ hom.andE₂.andE₁)
  have base : Γ ⊢[PRAAx] inst2 projectBody (basis q D one) (pairT Q D) ≐ basis Q D one :=
    (project_body Q D _).eqTrans (project_basis Q q D D one hQ hq (le_refl D))
  have gen : Γ ⊢[PRAAx] inst2 projectBody (generatorPower q D Rk S I) (pairT Q D) ≐
      generatorPower Q D R S' I := by
    have pwr := coeff_map_power projectBody q D Rk S Q D R S' (pairT Q D) (basis q D one) I hom
    ipra_rw [base] at pwr using [subst_coeffPower]
    exact pwr
  have sc : Γ ⊢[PRAAx] coeffScale Q D (pred q * b) (generatorPower Q D R S' I) ≐
      coeffScale Q D (pred Q * b) (generatorPower Q D R S' I) :=
    (coeff_scale_rem Q D _ _ posQ).eqTrans
      ((scale_congr_left Q D _ (rem_mul_congr2 (Common.pos_of_one_le posQ)
        (pred_power_precision p m k hp hm hmk) (.eqRefl (rem b Q)))).eqTrans
        (coeff_scale_rem Q D _ _ posQ).eqSymm)
  have eP : Γ ⊢[PRAAx] inst2 projectBody Pk (pairT Q D) ≐ P :=
    (coeff_map_scale_of_hom projectBody q D Rk S Q D R S' (pairT Q D) (pred q * b)
      (generatorPower q D Rk S I) hq hD1 hRk hQ hD1 hR hom).eqTrans
        ((scalar_right_congr Q D _ gen).eqTrans sc)
  exact ⟨_, .andI hb (action_congr p m D I I R S' zero zero e _ a _ P b _ ea eP act)⟩

#print axioms inverse_precision
#print axioms pred_power_precision
#print axioms ramified_unit_precision
#print axioms weighted_root_precision
#print axioms ramified_quadratic_action_at

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
