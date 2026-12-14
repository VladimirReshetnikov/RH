import IPRADerivations.Algebra.DividedPowers.OrdinaryAddition

/-! # Recover both coordinates after polynomial substitution

The evaluation map carries the computed inverse to an inverse of
the new denominator. Consequently, cleared equations at the
evaluated inputs already determine both outputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open Euler

omit [Coefficients] in
private theorem solve {B : Type} [CommRing B] {I L X P : B} (k : ℕ) (inv : I * L = 1)
    (h : L ^ k * X = P) : I ^ k * P = X := by
  rw [← h, ← _root_.mul_assoc, ← _root_.mul_pow, inv, _root_.one_pow, _root_.one_mul]

omit [Coefficients] in
private theorem solve_pair {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (I a x y z w : A) (X Y : B) (hi : I * den x z = 1)
    (h : den (f x) (f z) ^ 2 * X = numX (f a) (f x) (f y) (f z) (f w) ∧
         den (f x) (f z) ^ 3 * Y = numY (f a) (f x) (f y) (f z) (f w)) :
    f (I ^ 2 * numX a x y z w) = X ∧ f (I ^ 3 * numY a x y z w) = Y := by
  have inv : f I * den (f x) (f z) = 1 := by
    simpa only [den, map_mul, map_sub, map_one] using congrArg f hi
  have pair := And.intro (solve 2 inv h.1) (solve 3 inv h.2)
  simpa only [numX, numY, den, map_pow, map_mul, map_sub, map_add, map_ofNat, map_one] using pair

variable [ModularCoefficients] (c : TableContext Γ)

theorem map_addition {B : Type} [CommRing B] (f : Jet c →+* B)
    (a x y z w : PTm n) (X Y : B) (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (h : let v t := f (ofJet c t)
         let A := v (jetConst c.q c.F c.N a)
         den (v x) (v z) ^ 2 * X = numX A (v x) (v y) (v z) (v w) ∧
         den (v x) (v z) ^ 3 * Y = numY A (v x) (v y) (v z) (v w)) :
    f (ofJet c (addX c.q c.F c.R c.S c.N a x y z w)) = X ∧
    f (ofJet c (addY c.q c.F c.R c.S c.N a x y z w)) = Y := by
  rw [of_jet_addX, of_jet_addY]
  exact solve_pair f _ _ _ _ _ _ X Y (inverse_product c x z hn hx) h

#print axioms map_addition

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
