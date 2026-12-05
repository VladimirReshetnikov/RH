import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.SmallCharacterFixedBandReport
import IPRADerivations.Foundations.NumeralPrimes

/-! Evaluate the literal height-zero Taylor cap at small moduli
and reflect the numerical bound into the object derivation. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterExactWidth

open_ipra
open LeanProofs.IPRA.Analysis
open RetainedNearRealAxisReport (width)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorDegreeBudget (magnitude blockSize outerNumerator innerNumerator)
open RetainedTaylorValueLipschitz (cap)
open GaussianCoefficientNameBounds (unit)
open TwoResidueCharacterAxis (periodLaw)
open PrincipalPoleOrdinateFloor (height)
open PrincipalRightGridFormula (denominatorT firstT)
open CountedGridResolutionTerm (resolutionT)
open RetainedReportVertexMinimum (minimumAt)
open OneSidedReportScaleTerms (reportJT reportLT)
open SmallCharacterFixedBandReport (minimum)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def literal (q : ℕ) : ℕ :=
  let A := 2^10*12^2
  let R := 2^7*A-1
  let M := 2^11*(q+1)*(A+1)^2
  let H := M*R*R
  64*(1+(H*R+H))

private abbrev Value (Γ : List (Fm PTm n)) (x : PTm n) (v : ℕ) := Γ ⊢[PRAAx] x ≐ num v

private theorem readMul {x y : PTm n} {a b : ℕ} (hx : Value Γ x a) (hy : Value Γ y b) :
    Value Γ (x*y) (a*b) := (congrMul hx hy).eqTrans (Foundations.NumeralPrimes.num_mul a b)

private theorem readAdd {x y : PTm n} {a b : ℕ} (hx : Value Γ x a) (hy : Value Γ y b) :
    Value Γ (x+y) (a+b) := by
  apply (congrAdd hx hy).eqTrans
  apply deriveNat
  ipra_simps
  exact (Nat.cast_add a b).symm

private theorem readPow {x : PTm n} {a : ℕ} (hx : Value Γ x a) (b : ℕ) :
    Value Γ (pw x (num b)) (a^b) :=
  (congrAp2 powF (.eqRefl (num b)) hx).eqTrans (pw_numeral a b)

theorem width_numeral (q : ℕ) : Γ ⊢[PRAAx] width (num q : PTm n) zero ≐ num (literal q) := by
  let A : ℕ := 2^10*12^2
  let R : ℕ := 2^7*A-1
  have ea : Value Γ (anchor zero) A :=
    readMul (pw_numeral 2 10) (readPow (zero_add (num 12)) 2)
  have eb : Value Γ (blockSize zero) (2^7*A) := readMul (pw_numeral 2 7) ea
  have er : Value Γ (outerNumerator zero) R :=
    succ_inj ((RetainedTaylorDegreeBudget.radius_numerators zero).andE₂.andE₂.eqSymm.eqTrans eb)
  have sa : Value Γ (succ (anchor zero)) (A+1) := congrSucc ea
  have em : Value Γ (magnitude (num q) zero) (2^11*(q+1)*(A+1)^2) :=
    readMul (readMul (pw_numeral 2 11) (.eqRefl (num (q+1)))) (readPow sa 2)
  have hh := readMul (readMul em er) er
  exact readMul (.eqRefl (num 64)) (readAdd (.eqRefl one) (readAdd (readMul hh er) hh))

/-- One common dyadic denominator suffices for q=3,4,6 at the
original chart, using its actual integer coefficient cap. -/
theorem small_width_bound (q : PTm n) (small : Γ ⊢[PRAAx] le (succ q) (num 8)) :
    Γ ⊢[PRAAx] le (width q zero) (unit (num 127)) := by
  let A := anchor (zero : PTm n)
  let R := outerNumerator (zero : PTm n)
  have factor := mul_le_mul_right (num 64*(unit (num 11)*pw (succ A) two)*(R*R)*(R+one)) small
  have mono : Γ ⊢[PRAAx] le (width q zero) (width (num 7) zero) := by
    dsimp only [width,cap,magnitude,unit,A,R] at *
    ipra_le sl factor
  have finite : Γ ⊢[PRAAx] le (num (literal 7) : PTm n) (num (2^127)) :=
    Foundations.NumeralPrimes.num_le (by decide)
  exact le_trans mono (le_congr (width_numeral 7).eqSymm (pw_numeral 2 127).eqSymm finite)

/-- The same dyadic width 2^(-127) applies to all three moduli,
irrespective of either report cutoff or the report height. -/
theorem common_band (q r : ℕ) (period : periodLaw q r)
    (hq : Γ ⊢[PRAAx] le one (num q : PTm n)) (hr : Γ ⊢[PRAAx] le two (num r : PTm n))
    (small : Γ ⊢[PRAAx] le (succ (num q) : PTm n) (num 8))
    (y N i j : PTm n) :
    let Q : PTm n := num q
    let J := reportJT Q y
    let H := J+num 8
    let L := reportLT N
    let D := resolutionT Q L H
    let S := denominatorT Q L H D
    (Γ ⊢[PRAAx] le (firstT Q L H D) i) → (Γ ⊢[PRAAx] le i (num 4*S)) →
    (Γ ⊢[PRAAx] le (unit (num 127)*height j (S*H)) S) → (Γ ⊢[PRAAx] minimumAt Q J D S H i j) := by
  intro Q J H L D S first right band
  have covers := le_trans (mul_le_mul_right (height j (S*H)) (small_width_bound Q small)) band
  have pos := PrincipalRightGridFormula.denominator_positive Q L H D hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two*N)) (GaussianCoefficientNameBounds.unit_positive _)
  exact minimum q r period hq hr y N S i j pos (PrincipalRightGridFormula.denominator_le_of_active Q L H D i first) right covers


/-- The exact-width refinement retains 2^408 signed row steps on
each side of the real axis at both original cutoffs. -/
theorem grid_budget (q y N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    let H := J+num 8
    let L := reportLT N
    let D := resolutionT q L H
    Γ ⊢[PRAAx] le (unit (num 127)*unit (num 408)) (denominatorT q L H D) := by
  intro J H L D
  have eq : Γ ⊢[PRAAx] unit (num 127)*unit (num 408) ≐ unit (num 135)*unit (num 400) :=
    (pw_add two _ _).eqSymm.eqTrans ((congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add two _ _))
  exact le_congr eq.eqSymm (.eqRefl _) (SmallCharacterFixedBandReport.grid_budget q y N hq)

theorem first_rows (q r : ℕ) (period : periodLaw q r)
    (hq : Γ ⊢[PRAAx] le one (num q : PTm n)) (hr : Γ ⊢[PRAAx] le two (num r : PTm n))
    (small : Γ ⊢[PRAAx] le (succ (num q) : PTm n) (num 8))
    (y N i j : PTm n) :
    let Q : PTm n := num q
    let J := reportJT Q y
    let H := J+num 8
    let L := reportLT N
    let D := resolutionT Q L H
    let S := denominatorT Q L H D
    (Γ ⊢[PRAAx] le (firstT Q L H D) i) → (Γ ⊢[PRAAx] le i (num 4*S)) →
    (Γ ⊢[PRAAx] le (height j (S*H)) (unit (num 408))) → (Γ ⊢[PRAAx] minimumAt Q J D S H i j) := by
  intro Q J H L D S first right row
  exact common_band q r period hq hr small y N i j first right
    (le_trans (mul_le_mul_left (unit (num 127)) row) (grid_budget Q y N hq))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterExactWidth
