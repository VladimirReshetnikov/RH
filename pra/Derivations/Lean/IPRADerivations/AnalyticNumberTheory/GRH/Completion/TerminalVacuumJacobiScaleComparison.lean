import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCoefficientRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiLatticeRows
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayRationalComparison
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRadiusIntegerGap

/-! The actual Gaussian snapshots of π√d/2 may be changed independently
of the shifted Jacobi phase and the Gaussian observation precision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiScaleComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootObservation (rootSample)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayMesh (observation)
open GaussianEulerDecayRationalComparison (observation_comparison)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianFourierMomentCommonGrid (weight)
open GaussianRadiusIntegerGap (radius_distance_monus)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiCoefficientRate (coefficient_close)
open TerminalVacuumJacobiSummand (phaseOrder phaseIndex order_positive sample wave)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def rate (d r s : PTm n) := (unit r+unit s)*d+num 4*(unit r+unit s)

private theorem axis_cross (a b c d L M : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] distanceBounded (GaussianDominantPairAlgebra.radiusPoint a b)
      (GaussianDominantPairAlgebra.radiusPoint c d) L M) :
    Γ ⊢[PRAAx] le (M*(a*d)) (M*(c*b)+L*(b*d)) := by
  have repl := (GaussianDominantPairAlgebra.radius_congr (.eqRefl (c*b)) (mul_comm b d)).eqTrans
    (radius_rescale c d b hd hb)
  have common := distance_congr (radius_rescale a b d hb hd).eqSymm repl.eqSymm (.eqRefl _) (.eqRefl _) h
  have gap := radius_distance_monus (a*d) (c*b) (b*d) L M (Common.one_le_mul _ _ hb hd) hM common
  have near := Common.le_add_monus (Γ := Γ) (a*d) (c*b)
  ipra_le (𝔞 M)*sl near+sl gap

/-- Exponential decay observations preserve a common nonnegative argument
when the CM coefficient is sampled independently. -/
theorem decay_at_snapshots (q S R d r s x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded (observation (numerator d r*S) (denominator r*R) q)
      (observation (numerator d s*S) (denominator s*R) q)
      (num 8*(rate d r s*S)*unit q+num 14*(unit r*unit s))
      ((unit r*unit s)*unit q) := by
  let a := numerator d r
  let b := denominator r
  let c := numerator d s
  let e := denominator s
  let L := rate d r s
  let M := unit r*unit s
  have hb := (coefficient_range d r hd).andE₁
  have he := (coefficient_range d s hd).andE₁
  have hM := Common.one_le_mul _ _ (unit_positive (Γ := Γ) r) (unit_positive s)
  have snap := coefficient_close d r s x hd
  have forward := axis_cross a b c e L M hb he hM snap
  have backward' := axis_cross c e a b L M he hb hM (distance_symmetric _ _ _ _ hM snap)
  have backward : Γ ⊢[PRAAx] le (M*(c*b)) (M*(a*e)+L*(b*e)) :=
    le_congr (.eqRefl _) (by ipra_ring) backward'
  have left : Γ ⊢[PRAAx] le (M*((a*S)*(e*R))) (M*((c*S)*(b*R))+(L*S)*(b*R)*(e*R)) := by
    ipra_le 𝔞 S*𝔞 R*sl forward+𝔞 L*𝔞 S*𝔞 b*𝔞 e*𝔞 R*sl hR
  have right : Γ ⊢[PRAAx] le (M*((c*S)*(b*R))) (M*((a*S)*(e*R))+(L*S)*(b*R)*(e*R)) := by
    ipra_le 𝔞 S*𝔞 R*sl backward+𝔞 L*𝔞 S*𝔞 b*𝔞 e*𝔞 R*sl hR
  exact observation_comparison q (a*S) (b*R) (c*S) (e*R) (L*S) M
    (Common.one_le_mul _ _ hb hR) (Common.one_le_mul _ _ he hR) hM left right

/-- The original Gaussian row uses the square of the spatial argument. -/
theorem weight_at_snapshots (q A B d r s x : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded (weight q A B (numerator d r) (denominator r))
      (weight q A B (numerator d s) (denominator s))
      (num 8*(rate d r s*(A*A))*unit q+num 14*(unit r*unit s))
      ((unit r*unit s)*unit q) :=
  decay_at_snapshots q (A*A) (B*B) d r s x (Common.one_le_mul _ _ hB hB) hd

/-- The literal signed Jacobi summand inherits the coefficient snapshot
rate; its native phase observation is common to both sides. -/
theorem sample_at_snapshots (p q N d r s x : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded
      (sample p q N (numerator d r) (denominator r) a b i)
      (sample p q N (numerator d s) (denominator s) a b i)
      (pw (num 3) (num 8)*(num 8*(rate d r s*(zabs (wave N b i)*zabs (wave N b i)))*unit q+
        num 14*(unit r*unit s))) ((unit r*unit s)*unit q) := by
  let A := zabs (wave N b i)
  let O := phaseOrder N
  let u := remainder (phaseIndex N a b i) O
  let z := rootSample p O u
  let l := weight q A (two*N) (numerator d r) (denominator r)
  let w := weight q A (two*N) (numerator d s) (denominator s)
  have hO := order_positive N hN
  have rz := root_sample_bounded p O u hO (le_of_lt (remainder_range _ _ hO))
  have hB := Common.one_le_mul two N Common.one_le_two hN
  have hE := Common.one_le_mul _ _ (Common.one_le_mul _ _ (unit_positive (Γ := Γ) r) (unit_positive s))
    (unit_positive q)
  exact distance_congr (qmul_commutative z l) (qmul_commutative z w) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hE rz (weight_at_snapshots q A (two*N) d r s x hB hd))

#print axioms decay_at_snapshots
#print axioms weight_at_snapshots
#print axioms sample_at_snapshots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiScaleComparison
