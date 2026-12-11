import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaQuadratureTimeOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMomentBudget
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianNonnegativePowerUpper
import IPRADerivations.Analysis.Geometry.Distances.GaussianRelativeNormTriangle
import IPRADerivations.Core.IntCertificates
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.OrderTactics

/-! Reflect the squared first-moment bound to the rational bound
used by each dyadic shell of the theta detector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaQuadratureFirstMoment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction fraction_represents fraction_order)
open GaussianNonnegativePowerUpper (natural_upper radius_real_represents)
open GaussianRationalHorner (positive_product scalar_congr)
open GaussianRationalMetric (comparison_to_cleared)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply order_of_representations)
open RationalNonnegativePowerOrder (natural_power_order_reflect)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalValueBounds (upper upper_congr)
open TwistThetaDyadicQuadrature (shellStart)
open TwistThetaMomentBudget (totalCost)
open TwistThetaQuadratureTimeOrder (shell_time_upper)
open TwistThetaTimeEnvelope (lateTimeNumerator lateTimeDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The first-moment coefficient leaves room for both sequences and the
dyadic quadrature within the original detector schedule. -/
def firstCost (k : PTm n) : PTm n := num 8*pw (succ (two*k)) two
ipra_subst firstCost

theorem cost_squared (k : PTm n) (hk : Γ ⊢[PRAAx] le two k) :
    Γ ⊢[PRAAx] le (totalCost k) (firstCost k*firstCost k) := by
  let Z := succ (two*k)
  have five : Γ ⊢[PRAAx] le (num 5) Z := by ipra_le! with [hk] using [Z]
  have charge : Γ ⊢[PRAAx] le (num 315) (num 64*Z) := by ipra_le 64*sl five+5
  exact le_congr (.eqRefl _) (by ipra_pow_eq using [firstCost, Z])
    (mul_le_mul_right (pw Z (num 3)) charge)

/-- A cleared Cauchy–Schwarz estimate at one node. If the late time
radius is at most (W/E)^2 + (3/P)^2, the first moment is at most
(firstCost k) * T^2 * (W/E + 3/P). -/
theorem from_square (m T k W E P M H : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hE : Γ ⊢[PRAAx] le one E) (hP : Γ ⊢[PRAAx] le one P)
    (hH : Γ ⊢[PRAAx] le one H)
    (square : Γ ⊢[PRAAx] rationalLE (multiply m m) (fraction (T*T*(T*T)*totalCost k*M) H))
    (time : Γ ⊢[PRAAx] upper (fstT (radiusPoint M H)) (fstT (radiusPoint (W*W) (E*E))) (num 9) (P*P)) :
    let A := firstCost k*(T*T)*(W*P+num 3*E)
    let B := E*P
    Γ ⊢[PRAAx] rationalLE m (fraction A B) := by
  intro A B
  let C := T*T
  let G := firstCost k
  let L := W*P
  let R := num 3*E
  let J := L+R
  have hB : Γ ⊢[PRAAx] le one B := positive_product E P hE hP
  have hEE := positive_product E E hE hE
  have hBB := positive_product B B hB hB
  have t := natural_upper _ _ M H (W*W) (E*E) (num 9) (P*P)
    (radius_real_represents M H hH) (radius_real_represents (W*W) (E*E) hEE) time
  have timeNumeral : Γ ⊢[PRAAx] le (M*(B*B)) ((L*L+R*R)*H) :=
    le_congr (by dsimp only [B]; ipra_ring) (by dsimp only [L, R]; ipra_ring) t
  have pad : Γ ⊢[PRAAx] le (L*L+R*R) (J*J) := by dsimp only [J]; ipra_le 2*𝔞 L*𝔞 R
  have timeBudget := le_trans timeNumeral (mul_le_mul_right H pad)
  have cost : Γ ⊢[PRAAx] le (C*C*totalCost k) ((G*C)*(G*C)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (C*C) (cost_squared k hk))
  have clear : Γ ⊢[PRAAx] le ((B*B)*(T*T*(T*T)*totalCost k*M)) ((A*A)*H) := by
    refine le_congr ?_ ?_ (Common.mul_le_mul cost timeBudget)
    · dsimp only [C]
      ipra_ring
    · dsimp only [A, C, G, J, L, R]
      ipra_ring
  have bound := transitive square (fraction_order _ _ _ _ hH hBB clear)
  let s := numeratorOf m
  let N := Foundations.GapDecision.zabs s
  let D := denominatorOf m
  have repr := RationalRepresentations.represents_self (Γ := Γ) m
  have squareRep : Γ ⊢[PRAAx] RationalArithmetic.represents (multiply m m) (ZT.ofNat (N*N)) (D*D) := by
    apply scalar_congr (.eqRefl _) ?_ (.eqRefl _)
      (RationalRepresentations.represents_multiply m m s s D D repr repr)
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, N, Foundations.GapDecision.zabs_sq]
  have rooted := comparison_to_cleared _ _ _ _ _ _ squareRep (fraction_represents (A*A) (B*B) hBB) bound
  have squared : Γ ⊢[PRAAx] le (pw (B*N) two) (pw (A*D) two) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) rooted
  have root := natural_power_order_reflect _ _ two Common.one_le_two squared
  have signed := PolynomialBisection.zle_scale B (GaussianRelativeNormTriangle.signed_le_absolute (Γ := Γ) s)
  apply order_of_representations _ _ s (ZT.ofNat A) D B repr (fraction_represents A B hB)
    (RationalArgmin.denominator_positive _) hB
  ipra_zle! with [signed, root] using [N]

/-- The rational first-moment bound at a node in the actual dyadic shell.
Using even observation precision makes the square-root allowance dyadic. -/
theorem at_shell_node (m d K k g W i : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k)
    (inShell : Γ ⊢[PRAAx] le (shellStart K k g) (K+i))
    (square : let T := pw W k
      let U := K+i
      let V := T*K
      let M := lateTimeNumerator (two*d) k U V
      let H := lateTimeDenominator (two*d) k U V
      Γ ⊢[PRAAx] rationalLE (multiply m m) (fraction (T*T*(T*T)*totalCost k*M) H)) :
    let T := pw W k
    let E := pw two g
    let P := unit d
    Γ ⊢[PRAAx] rationalLE m (fraction (firstCost k*(T*T)*(W*P+num 3*E)) (E*P)) := by
  intro T E P
  let U := K+i
  let V := T*K
  let p := two*d
  let M := lateTimeNumerator p k U V
  let H := lateTimeDenominator p k U V
  have hH : Γ ⊢[PRAAx] le one H :=
    positive_product _ (unit p) (RationalArgmin.denominator_positive _) (unit_positive p)
  have read : Γ ⊢[PRAAx] unit p ≐ P*P := by ipra_pow_eq using [unit, p, P]
  have time := upper_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) read
    (shell_time_upper p K k g W i hK hW hk inShell).andE₂
  exact from_square m T k W E P M H hk (pw_one_le Common.one_le_two g) (unit_positive d) hH square time

#print axioms cost_squared
#print axioms from_square
#print axioms at_shell_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaQuadratureFirstMoment
