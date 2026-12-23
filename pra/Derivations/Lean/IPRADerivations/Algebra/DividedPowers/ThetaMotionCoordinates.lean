import IPRADerivations.Algebra.DividedPowers.ThetaPolynomialAction
import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! # The two coordinates of a theta correspondence

Differentiate at the shorter length, keeping the long input columns.
The resulting coordinate equations only use ring operations, so they
survive passage to ordinary weighted coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.DividedPowers

namespace ThetaCoordinates

variable {R S : Type} [CommRing R] [CommRing S]

def cleared (a k e w x y X Y D D₁ D₂ D₃ : R) : Prop :=
  let A := numerator a k e x D D₁ D₂
  let Ax := numeratorX a k e x D D₁ D₂ D₃
  D ^ 2 * X = w ^ 2 * A ∧
    (D ^ 2) ^ 2 * (2 * Y + a * X) =
      w ^ 3 * (D ^ 2 * Ax - 2 * D₁ * D * A) * (2 * y + a * x)

theorem map_cleared (f : R →+* S) {a k e w x y X Y D D₁ D₂ D₃ : R}
    (h : cleared a k e w x y X Y D D₁ D₂ D₃) :
    cleared (f a) (f k) (f e) (f w) (f x) (f y) (f X) (f Y) (f D) (f D₁) (f D₂) (f D₃) := by
  have hx := congrArg f h.1
  have hv := congrArg f h.2
  simp only [numerator, numeratorX, RationalMap.H, RationalMap.K, map_mul, map_add,
    map_sub, map_pow, map_ofNat] at hx hv
  exact ⟨hx,hv⟩

#print axioms map_cleared

end ThetaCoordinates

namespace TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients ThetaCoordinates

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem restrict_motion (i : PTm n) (hi : Γ ⊢[PRAAx] le i c.N) {a x y : PTm n} {r : Carrier c}
    (h : motion c a x y r) : motion (atLength c i) a x y (restrict c i hi r) := by
  have hx := congrArg (restrict c i hi) h.1
  have hy := congrArg (restrict c i hi) h.2
  simp only [restrict_slope, map_mul, map_add, map_sub, map_one, map_ofNat, map_pow,
    restrict_table] at hx hy
  exact ⟨hx,hy⟩

theorem theta_motion_coordinates (a z k m P e w x y X Y : PTm n)
    (inv : constantTable c w * constantTable c z = 1)
    (h :
      let C := atLength c (succ c.N)
      let K := jetConst c.q c.F (succ C.N)
      motion C (K a) x y 1 ∧ motion C (K a) X Y (constantTable C z) ∧
      thetaPolynomialTest C (K a) x X (K z) (K (coeffScalar c.q c.F c.R c.S k))
        (K (coeffZero c.q c.F)) m P (constantTable C e)) :
    let E j Q := ofTable c (tableTaylor c.q c.F c.R c.S (succ c.N) j x Q)
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    let ddP := polyDerivative c.q c.F (succ m) dP
    cleared (constantTable c a) (tableScalar c k) (constantTable c e) (constantTable c w)
      (ofTable c x) (ofTable c y) (ofTable c X) (ofTable c Y)
      (E (succ (succ (succ m))) P) (E (succ (succ m)) dP) (E (succ m) ddP)
      (E m (polyDerivative c.q c.F m ddP)) := by
  let C := atLength c (succ c.N)
  let K := jetConst c.q c.F (succ C.N)
  let T := ofTable c
  let V := 2 * T Y + T (K a) * T X
  have len : Γ ⊢[PRAAx] le c.N C.N := le_succ_self _
  have long := le_trans len (le_succ_self C.N)
  have val (u : PTm n) : T (K u) = constantTable c u := of_table_const_long c _ u long
  have sl (u : PTm n) : slope c (K u) = 0 := slope_const c _ u (le_succ_self C.N)
  have src : slope c x = 2 * T y + T (K a) * T x := by
    have eq := (restrict_motion C c.N len h.1).1
    rw [map_one, _root_.one_mul] at eq
    exact eq
  have dst : slope c X = T (K z) * V := by
    have eq : restrict C c.N len (constantTable C z) = T (K z) :=
      (of_table_const_long c C.N z len).trans (val z).symm
    exact (restrict_motion C c.N len h.2.1).1.trans (congrArg (· * V) eq)
  have zeroB : ofTable C (K (coeffZero c.q c.F)) = 0 :=
    (of_table_const_long C _ _ (le_succ_self _)).trans (constant_table_zero C)
  have key := theta_polynomial_action c (K a) x X (K z) (K (coeffScalar c.q c.F c.R c.S k))
    (K (coeffZero c.q c.F)) m P (jetConst c.q c.F C.N e) (constantTable c w) V
    (sl a) (sl z) (sl _) (slope_const c _ _ (le_refl _)) zeroB
    ((congrArg (constantTable c w * ·) (val z)).trans inv) dst h.2.2
  dsimp only at key
  rw [src] at key
  unfold V T at key
  have ca : ofTable c (K a) = constantTable c a := val a
  have ck : ofTable c (K (coeffScalar c.q c.F c.R c.S k)) = tableScalar c k := val _
  have ce : ofTable c (jetConst c.q c.F C.N e) = constantTable c e := of_table_const_long c _ e len
  rw [ca, ck, ce] at key
  exact key

#print axioms restrict_motion
#print axioms theta_motion_coordinates

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers
