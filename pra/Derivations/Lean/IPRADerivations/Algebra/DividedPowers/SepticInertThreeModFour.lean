import IPRADerivations.Algebra.DividedPowers.SepticScalarInert
import IPRADerivations.Algebra.DividedPowers.SepticFourthRoot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ThreeModFour

/-! # The inert criterion for the curve of discriminant `−7` at every prime `p ≡ 3 (mod 4)`

`septic_scalar_inert_hypotheses` assumes a number `c` with `c⁴ ≡ 63` modulo
two powers of `p`. `septic_fourth_root` supplies it: for an odd prime `p`
with `(p−1)/2` odd, not dividing 3, and `x² + 7` rootless modulo `p`, the
number `c = 63^((g+1)²)` is a fourth root of 63 modulo `p^K`, and a
congruence modulo `p^K` holds modulo every lower power.

`septic_inert_three_mod_four` is the resulting statement. Its hypotheses
are on the prime only: `p` prime, odd, `p > 2`, `(p−1)/2` odd, `p ∤ 3`,
`x² + 7` rootless modulo `p`, and `d ≥ 1`. It returns every hypothesis of
the action form of the inert criterion for the curve
`y² + c·x·y = x³ + x`, `c⁴ ≡ 63`, and `δ = 7`, at precision `p^(2d)`.

The primes in question are the inert primes of `ℚ(√−7)` in the classes
3, 19 and 27 modulo 28 (other than 3). `septic_inert_mod_four` states the
conditions on the prime as `p` prime, `p ≡ 3 (mod 4)`, `p ∤ 3`, `x² + 7`
rootless. -/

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

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- The two root hypotheses of `septic_scalar_inert_hypotheses`, for the explicit fourth root
of 63 at the precision `K = 2d + 2e`, `e = 2p² + 2p`. -/
theorem septic_root_at_precisions (p d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (three : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero))
    (miss : Γ ⊢[PRAAx] noRoot p (num 7)) (hd : Γ ⊢[PRAAx] le one d) :
    let e := p*p+p*p+p+p
    let K := (d+d) + (e+e)
    let H := half p * pw p (pred K)
    let c := pw (num 63) ((half H + one) * (half H + one))
    (Γ ⊢[PRAAx] rem (c*c*(c*c)) (pw p (d+d)) ≐ rem (num 63) (pw p (d+d))) ∧
    (Γ ⊢[PRAAx] rem (c*c*(c*c)) (pw p (e+e)) ≐ rem (num 63) (pw p (e+e))) := by
  intro e K H c
  have h2 := hp.andE₁
  have hK : Γ ⊢[PRAAx] le one K :=
    le_trans (le_trans hd (le_add_right d d)) (le_add_right (d+d) (e+e))
  have root := septic_fourth_root p K hp (ModularArithmetic.par_of_rem_two p odd) m4 three miss hK
  refine ⟨ModularArithmetic.congruence_at_lower_power p (d+d) K _ _ h2 (le_add_right (d+d) (e+e)) root,
    ModularArithmetic.congruence_at_lower_power p (e+e) K _ _ h2
      (le_congr (.eqRefl _) (add_comm (e+e) (d+d)) (le_add_right (e+e) (d+d))) root⟩

/-- Every hypothesis of the action form of the inert criterion for the curve of discriminant
`−7`, at every odd prime `p` with `(p−1)/2` odd, `p ∤ 3` and `x² + 7` rootless modulo `p`,
with no hypothesis on the curve and none on a root. -/
theorem septic_inert_three_mod_four (p d S s S₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (three : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero))
    (miss : Γ ⊢[PRAAx] noRoot p (num 7)) (hd : Γ ⊢[PRAAx] le one d) :
    let e := p*p+p*p+p+p
    let K := (d+d) + (e+e)
    let H := half p * pw p (pred K)
    let c := pw (num 63) ((half H + one) * (half H + one))
    ∃ g t T : PTm n,
      let δ := (num 7 : PTm n)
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
      let e₀ := num 4 * (primePowerInverse p (d+d) (num 3) * (c*c))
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
  obtain ⟨rootD, rootE⟩ := septic_root_at_precisions p d hp odd m4 three miss hd
  exact septic_scalar_inert_hypotheses p d S s S₀ c hp odd big three miss hd rootD rootE

/-- The same statement with the condition on the prime in the form `p ≡ 3 (mod 4)`. -/
theorem septic_inert_mod_four (p d S s S₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h4 : Γ ⊢[PRAAx] rem p (num 4) ≐ num 3)
    (three : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero))
    (miss : Γ ⊢[PRAAx] noRoot p (num 7)) (hd : Γ ⊢[PRAAx] le one d) :
    let e := p*p+p*p+p+p
    let K := (d+d) + (e+e)
    let H := half p * pw p (pred K)
    let c := pw (num 63) ((half H + one) * (half H + one))
    ∃ g t T : PTm n,
      let δ := (num 7 : PTm n)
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
      let e₀ := num 4 * (primePowerInverse p (d+d) (num 3) * (c*c))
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
  exact septic_inert_three_mod_four p d S s S₀ hp f.andE₁ f.andE₂.andE₁ f.andE₂.andE₂ three miss hd

#print axioms septic_root_at_precisions
#print axioms septic_inert_three_mod_four
#print axioms septic_inert_mod_four

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
