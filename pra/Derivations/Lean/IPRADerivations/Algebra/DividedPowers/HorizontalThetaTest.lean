import IPRADerivations.Algebra.DividedPowers.HorizontalRescale
import IPRADerivations.Algebra.DividedPowers.ThetaPolynomialTestMap
import IPRADerivations.Algebra.DividedPowers.CurveMap
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! # A theta test over the ring containing the square of the speed

Use speed one in the polynomial identity and incorporate the square
into the weighted horizontal coordinate. The speed itself is needed
only over the target algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def horizontalThetaTest (c : TableContext Γ) (a B k m P e : PTm n) : Prop :=
  let b := coeffZero c.q c.F
  let X := sequence readX (succ c.N) (curveHistory c.q c.F c.R c.S a b c.N)
  let W := horizontalSquare c.q c.F c.R c.S c.N a B
  let K := jetConst c.q c.F (succ c.N)
  thetaPolynomialTest c (K a) X W (K (coeffUnit c.q c.F c.R c.S)) (thetaExponent c k)
    (K b) m P (constantTable c e)

private theorem restore_speed (c : TableContext Γ) (a x X W z k m P e : PTm n)
    (weighted : ofTable c W = constantTable c z ^ 2 * ofTable c X) :
    let K := jetConst c.q c.F (succ c.N)
    let b := K (coeffZero c.q c.F)
    thetaPolynomialTest c (K a) x W (K (coeffUnit c.q c.F c.R c.S)) (thetaExponent c k)
      b m P (constantTable c e) →
    thetaPolynomialTest c (K a) x X (K z) (thetaExponent c k) b m P (constantTable c e) := by
  intro K b h
  have hz (v : PTm n) : ofTable c (K v) = constantTable c v :=
    of_table_const_long c _ _ (le_succ_self _)
  unfold thetaPolynomialTest at h ⊢
  dsimp only at h ⊢
  rw [show ofTable c b = 0 from (hz _).trans (constant_table_zero c), hz z]
  rw [show ofTable c b = 0 from (hz _).trans (constant_table_zero c), hz (coeffUnit _ _ _ _),
    constant_table_one, weighted] at h
  refine h.trans ?_
  ring

variable [UnitalCoefficients]

theorem horizontal_theta_map (f : PTm 2) (q D R S J r s t d a B z k m P e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s t) :
    let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    let b : TableContext Γ := ⟨q,J,r,s,d,hq,hJ,hr⟩
    constantTable b (inst2 f B t) = constantTable b z ^ 2 →
    horizontalThetaTest c a B k m P e →
    curveThetaTest b (inst2 f a t) (coeffZero q J) z k m
      (jetMap f (succ (succ (succ m))) t P) (constantTable b (inst2 f e t)) := by
  intro c b sq test
  let K := jetConst q D (succ d)
  let K' := jetConst q J (succ d)
  let j := jetMap f (succ d) t
  let X := sequence readX (succ d) (curveHistory q D R S a (coeffZero q D) d)
  let Y := sequence readX (succ d) (curveHistory q J r s (inst2 f a t) (coeffZero q J) d)
  let W := horizontalSquare q D R S d a B
  let Q := jetMap f (succ (succ (succ m))) t P
  have weighted := horizontal_square_map c b f t hom (le_refl d) a B z sq
  refine restore_speed b (inst2 f a t) Y _ (j W) z k m Q (inst2 f e t) weighted ?_
  have hx : Γ ⊢[PRAAx] j X ≐ Y :=
    (jet_map_curve_pair f q D R S J r s t a (coeffZero q D) (coeffZero q J) d hq hD hR hJ hr hom).andE₁
  have cst (u : PTm n) : ofTable b (j (K u)) = ofTable b (K' (inst2 f u t)) :=
    of_table_congr b (jet_map_const f _ _ _ _ _ _ _ _ _ _ _ hom)
  have ct {u v : PTm n} (h : Γ ⊢[PRAAx] inst2 f u t ≐ v) :
      ofTable b (j (K u)) = ofTable b (K' v) := by
    rw [cst, show ofTable b (K' (inst2 f u t)) = constantTable b (inst2 f u t) from
      of_table_const_long b _ _ (le_succ_self _), constant_table_congr b h]
    exact (of_table_const_long b _ _ (le_succ_self _)).symm
  have scalar : Γ ⊢[PRAAx] inst2 f (coeffScalar q D R S k) t ≐ coeffScalar q J r s k :=
    (coeff_map_scale_of_hom f _ _ _ _ _ _ _ _ _ _ _ hq hD hR hq hJ hr hom).eqTrans
      (scalar_right_congr _ _ _ hom.andE₂.andE₁)
  have moved := theta_polynomial_test_coefficient_map c b f t hom (le_refl d)
    (a := K a) (u := X) (X := W) (r := K (coeffUnit q D R S)) (k := K (coeffScalar q D R S k))
    (β := K (coeffZero q D)) (e := constantTable c e) m P test
  have changeX (i T : PTm n) : ofTable b (evalTable b.q b.F b.R b.S i (succ b.N) (j X) T) =
      ofTable b (evalTable b.q b.F b.R b.S i (succ b.N) Y T) :=
    of_table_congr b (eval_table_congr _ _ _ _ _ _ hx (.eqRefl _))
  change thetaPolynomialTest b (j (K a)) (j X) (j W) (j (K (coeffUnit q D R S)))
    (j (K (coeffScalar q D R S k))) (j (K (coeffZero q D))) m Q
    (coefficientMap c b f t hom (le_refl d) (constantTable c e)) at moved
  unfold thetaPolynomialTest at moved
  dsimp only at moved
  rw [cst a, of_table_congr b hx, ct hom.andE₂.andE₁, ct scalar, ct hom.andE₁,
    coefficientMap_constant] at moved
  simp only [changeX] at moved
  exact moved

#print axioms horizontalThetaTest
#print axioms horizontal_theta_map

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
