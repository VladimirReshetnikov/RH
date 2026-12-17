import IPRADerivations.Algebra.DividedPowers.CubicScalarInert
import IPRADerivations.Algebra.DividedPowers.RootlessHalfPower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ThreeModFour
import IPRADerivations.Foundations.NumeralPrimes

/-! # The inert criterion for the curve of discriminant `−3` at every prime `p ≡ 3 (mod 4)`

`forty_eight_half_power`: for an odd prime `p` with `(p−1)/2` odd and
`x² + 3` rootless modulo `p`, `48^((p−1)/2) ≡ 1` modulo `p`, since
`48 = 3·(2·2)²` (`rootless_half_power`, `square_half_power`).

`fourth_root_at_prime_power` then gives the explicit fourth root
`c = 48^((g+1)²)` of 48 modulo `p^K`, and `cubic_inert_three_mod_four` is
`cubic_scalar_inert_hypotheses` with no hypothesis on a root: for `p` prime,
odd, `p > 2`, `(p−1)/2` odd, `x² + 3` rootless modulo `p`, and `d ≥ 1`, every
hypothesis of the action form of the inert criterion holds for the curve
`y² + c·x·y = x³ + x`, `c⁴ ≡ 48`, of invariant `j = 0`, and `δ = 3`, at
precision `p^(2d)`. `cubic_inert_mod_four` takes the condition on the prime
as `p ≡ 3 (mod 4)`.

The primes in question are the inert primes of `ℚ(√−3)` with
`p ≡ 3 (mod 4)`, that is `p ≡ 11 (mod 12)`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot weightedRoot weighted_root_lt noRoot_not_dvd)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.PTm (num)
open Primes (prime)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open ExponentialScales (inertDegree)
open WordField (maximal)
open Coefficients
open TableRing OrdinaryRing RationalMap
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.DiophantineNumberTheory.ResidueCharacter (pow_mul)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_mul)

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- `48^((p−1)/2) ≡ 1` modulo an odd prime `p` with `(p−1)/2` odd and `x² + 3` rootless. -/
theorem forty_eight_half_power (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p (num 3)) :
    Γ ⊢[PRAAx] rem (pw (num 48) (half p)) p ≐ rem one p := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have c3 : Γ ⊢[PRAAx] gcd p (num 3) ≐ one := gcd_prime hp (noRoot_not_dvd pos miss)
  have c2 : Γ ⊢[PRAAx] gcd p two ≐ one :=
    gcd_prime hp (two_nonzero_of_odd p h2 ((Mobius.rem_par p).eqTrans hodd))
  have e3 := rootless_half_power p (num 3) hp hodd m4 c3 miss
  have e4 := square_half_power p two hp hodd c2
  have e16 : Γ ⊢[PRAAx] rem (pw ((two * two) * (two * two)) (half p)) p ≐ rem one p :=
    (pow_mul hp e4 e4).eqTrans (congrAp2 remF (one_mul one) (.eqRefl p))
  have f4 : Γ ⊢[PRAAx] (two * two : PTm n) ≐ num 4 := num_mul 2 2
  have numeq : Γ ⊢[PRAAx] (num 3 : PTm n) * ((two * two) * (two * two)) ≐ num 48 :=
    (congrMul (.eqRefl _) ((congrMul f4 f4).eqTrans (num_mul 4 4))).eqTrans (num_mul 3 16)
  exact (congrAp2 remF (congrAp2 powF (.eqRefl _) numeq.eqSymm) (.eqRefl p)).eqTrans
    ((pow_mul hp e3 e16).eqTrans (congrAp2 remF (one_mul one) (.eqRefl p)))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- The two root hypotheses of `cubic_scalar_inert_hypotheses`, for the explicit fourth root of
48 at the precision `K = 2d + 2e`, `e = 2p² + 2p`. -/
theorem cubic_root_at_precisions (p d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p (num 3)) (hd : Γ ⊢[PRAAx] le one d) :
    let e := p*p+p*p+p+p
    let K := (d+d) + (e+e)
    let H := half p * pw p (pred K)
    let c := pw (num 48) ((half H + one) * (half H + one))
    (Γ ⊢[PRAAx] rem (c*c*(c*c)) (pw p (d+d)) ≐ rem (num 48) (pw p (d+d))) ∧
    (Γ ⊢[PRAAx] rem (c*c*(c*c)) (pw p (e+e)) ≐ rem (num 48) (pw p (e+e))) := by
  intro e K H c
  have h2 := hp.andE₁
  have hodd := ModularArithmetic.par_of_rem_two p odd
  have hK : Γ ⊢[PRAAx] le one K :=
    le_trans (le_trans hd (le_add_right d d)) (le_add_right (d+d) (e+e))
  have root := fourth_root_at_prime_power p K (num 48) hp hodd m4 hK
    (forty_eight_half_power p hp hodd m4 miss)
  refine ⟨ModularArithmetic.congruence_at_lower_power p (d+d) K _ _ h2 (le_add_right (d+d) (e+e)) root,
    ModularArithmetic.congruence_at_lower_power p (e+e) K _ _ h2
      (le_congr (.eqRefl _) (add_comm (e+e) (d+d)) (le_add_right (e+e) (d+d))) root⟩

/-- Every hypothesis of the action form of the inert criterion for the curve of discriminant
`−3`, at every odd prime `p` with `(p−1)/2` odd and `x² + 3` rootless modulo `p`, with no
hypothesis on the curve and none on a root. -/
theorem cubic_inert_three_mod_four (p d S s S₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p (num 3)) (hd : Γ ⊢[PRAAx] le one d) :
    let e := p*p+p*p+p+p
    let K := (d+d) + (e+e)
    let H := half p * pw p (pred K)
    let c := pw (num 48) ((half H + one) * (half H + one))
    ∃ g t T : PTm n,
      let δ := (num 3 : PTm n)
      let D := inertDegree p
      let q := pw p (d+d)
      let a := coeffScale q D c (basis q D zero)
      let b := inertLeadingScalar p D a
      let j := primePowerInverse p (d+d) b
      let u := pred q * j
      let R := weightedRoot q p u
      let J := two * D
      let rr := translatedRelation q p D u δ
      let x := translationEmbeddingData q p D s u δ
      let yy := translatedData q D R S δ
      let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
      let G := maximal p two (rem δ p)
      let l := rem G p
      let m := coef p G one
      let cn := primePowerInverse p one (mixedNorm δ l m)
      let Z := mixedSpeed q J rr s l m α
      let e₀ := two * ((primePowerInverse p (d+d) two * primePowerInverse p (d+d) two) * (c*c))
      let hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let hJ : Γ ⊢[PRAAx] le one J := le_trans Common.one_le_two
        (doubled_degree D (le_trans Common.one_le_two (inert_degree_two p hp.andE₁)))
      let hr : Γ ⊢[PRAAx] lt rr (pw q J) :=
        translated_relation_lt q p D u δ (le_trans Common.one_le_two hq)
      let ctx : TableContext Γ := ⟨q,J,rr,s,d,hq,hJ,hr⟩
      let i2 := primePowerInverse p (d+d) two
      let iδ := primePowerInverse p (d+d) δ
      let w₀ := pred q * (i2 * e₀)
      let H := inst2 packedEvalBody (coeffScalar q D R S (iδ * (p * (i2 * w₀)))) x
      (Γ ⊢[PRAAx] neg (rem b p ≐ zero) ⋏
          (splitCoeffMap packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            coeffLinear packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            inverseNormResidue p (d+d) J rr s Z cn (inverseNormError p (d+d) J rr s Z cn) ⋏
            primitiveResidue p (d+d) J rr s (coeffLift p (d+d) J rr s Z) (pred (pw p two)) ⋏
            coeffMul q J rr s (coeffUnit q J rr s) α ≐ α ⋏
            coeffMul q J rr s α α ≐ coeffScale q J (pred q) (coeffScalar q J rr s δ) ⋏
            le one l ⋏ le one m ⋏ neg (dvd p cn) ⋏ rem (cn * mixedNorm δ l m) p ≐ one) ⋏
          scalarCurveAction p (d+d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p)) ∧
      (Γ ⊢[PRAAx] jetRescale q J rr s (succ d) α
          (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) ≐
        evalJet q J rr s d (succ d) (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) g) ∧
      (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q J rr s) ∧
      (Γ ⊢[PRAAx] coeffScale q J one H ≐ H ⋏
        coeffScale q J (pred q) (coeffScalar q J rr s e₀) ≐ coeffScale q J two (coeffScalar q J rr s w₀) ⋏
        coeffAdd q J (coeffScale q J p (coeffScalar q J rr s w₀))
          (coeffMul q J rr s (coeffPower q J rr s α two) H) ≐ coeffScale q J δ H) ∧
      curveThetaTest ctx (inst2 packedEvalBody a x) (coeffZero q J) α δ t T
        (constantTable ctx (coeffScalar q J rr s e₀)) := by
  intro e K H c
  obtain ⟨rootD, rootE⟩ := cubic_root_at_precisions p d hp odd m4 miss hd
  exact cubic_scalar_inert_hypotheses p d S s S₀ c hp odd big miss hd rootD rootE

/-- The same statement with the condition on the prime in the form `p ≡ 3 (mod 4)`. -/
theorem cubic_inert_mod_four (p d S s S₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h4 : Γ ⊢[PRAAx] rem p (num 4) ≐ num 3)
    (miss : Γ ⊢[PRAAx] noRoot p (num 3)) (hd : Γ ⊢[PRAAx] le one d) :
    let e := p*p+p*p+p+p
    let K := (d+d) + (e+e)
    let H := half p * pw p (pred K)
    let c := pw (num 48) ((half H + one) * (half H + one))
    ∃ g t T : PTm n,
      let δ := (num 3 : PTm n)
      let D := inertDegree p
      let q := pw p (d+d)
      let a := coeffScale q D c (basis q D zero)
      let b := inertLeadingScalar p D a
      let j := primePowerInverse p (d+d) b
      let u := pred q * j
      let R := weightedRoot q p u
      let J := two * D
      let rr := translatedRelation q p D u δ
      let x := translationEmbeddingData q p D s u δ
      let yy := translatedData q D R S δ
      let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
      let G := maximal p two (rem δ p)
      let l := rem G p
      let m := coef p G one
      let cn := primePowerInverse p one (mixedNorm δ l m)
      let Z := mixedSpeed q J rr s l m α
      let e₀ := two * ((primePowerInverse p (d+d) two * primePowerInverse p (d+d) two) * (c*c))
      let hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let hJ : Γ ⊢[PRAAx] le one J := le_trans Common.one_le_two
        (doubled_degree D (le_trans Common.one_le_two (inert_degree_two p hp.andE₁)))
      let hr : Γ ⊢[PRAAx] lt rr (pw q J) :=
        translated_relation_lt q p D u δ (le_trans Common.one_le_two hq)
      let ctx : TableContext Γ := ⟨q,J,rr,s,d,hq,hJ,hr⟩
      let i2 := primePowerInverse p (d+d) two
      let iδ := primePowerInverse p (d+d) δ
      let w₀ := pred q * (i2 * e₀)
      let H := inst2 packedEvalBody (coeffScalar q D R S (iδ * (p * (i2 * w₀)))) x
      (Γ ⊢[PRAAx] neg (rem b p ≐ zero) ⋏
          (splitCoeffMap packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            coeffLinear packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            inverseNormResidue p (d+d) J rr s Z cn (inverseNormError p (d+d) J rr s Z cn) ⋏
            primitiveResidue p (d+d) J rr s (coeffLift p (d+d) J rr s Z) (pred (pw p two)) ⋏
            coeffMul q J rr s (coeffUnit q J rr s) α ≐ α ⋏
            coeffMul q J rr s α α ≐ coeffScale q J (pred q) (coeffScalar q J rr s δ) ⋏
            le one l ⋏ le one m ⋏ neg (dvd p cn) ⋏ rem (cn * mixedNorm δ l m) p ≐ one) ⋏
          scalarCurveAction p (d+d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p)) ∧
      (Γ ⊢[PRAAx] jetRescale q J rr s (succ d) α
          (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) ≐
        evalJet q J rr s d (succ d) (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) g) ∧
      (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q J rr s) ∧
      (Γ ⊢[PRAAx] coeffScale q J one H ≐ H ⋏
        coeffScale q J (pred q) (coeffScalar q J rr s e₀) ≐ coeffScale q J two (coeffScalar q J rr s w₀) ⋏
        coeffAdd q J (coeffScale q J p (coeffScalar q J rr s w₀))
          (coeffMul q J rr s (coeffPower q J rr s α two) H) ≐ coeffScale q J δ H) ∧
      curveThetaTest ctx (inst2 packedEvalBody a x) (coeffZero q J) α δ t T
        (constantTable ctx (coeffScalar q J rr s e₀)) := by
  have f := ModularArithmetic.three_mod_four p h4
  exact cubic_inert_three_mod_four p d S s S₀ hp f.andE₁ f.andE₂.andE₁ f.andE₂.andE₂ miss hd

#print axioms forty_eight_half_power
#print axioms cubic_root_at_precisions
#print axioms cubic_inert_three_mod_four
#print axioms cubic_inert_mod_four

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
