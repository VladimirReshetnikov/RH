import IPRADerivations.Algebra.DividedPowers.OrdinarySum
import IPRADerivations.Algebra.DividedPowers.OrdinaryPoint

/-! # Compose two polynomial descriptions by addition

Only the first outer x coordinate has to vanish at zero.
The cleared identities are imposed on the actual rescaled
coordinates, independently of the chosen representations. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open TableRing (atLength)
open Euler

variable [ModularCoefficients] (c : TableContext Γ)

def sumAt (a X Y r s : PTm n) : Prop :=
    let b := atLength c (succ c.N)
    let j := ofJet b
    let x t := j (jetRescale c.q c.F c.R c.S (succ c.N) t X)
    let y t := j (jetRescale c.q c.F c.R c.S (succ c.N) t Y)
    let A := j (jetConst c.q c.F (succ c.N) a)
    let u := coeffAdd c.q c.F r s
    den (x r) (x s) ^ 2 * x u = numX A (x r) (y r) (x s) (y s) ∧
    den (x r) (x s) ^ 3 * y u = numY A (x r) (y r) (x s) (y s)

theorem represents_add (a X Y r s x y z w : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (p : Γ ⊢[PRAAx] representsPoint c.q c.F c.R c.S c.N X Y r x y)
    (q : Γ ⊢[PRAAx] representsPoint c.q c.F c.R c.S c.N X Y s z w)
    (h : sumAt c a X Y r s) :
    Γ ⊢[PRAAx] representsPoint c.q c.F c.R c.S c.N X Y (coeffAdd c.q c.F r s)
      (addX c.q c.F c.R c.S (succ c.N) a x y z w)
      (addY c.q c.F c.R c.S (succ c.N) a x y z w) := by
  have l := (represents_point_iff c X Y r x y low).1 p
  have k := (represents_point_iff c X Y s z w low).1 q
  refine (represents_point_iff c _ _ _ _ _ low).2 ?_
  let b := atLength c (succ c.N)
  let D := jetRescale c.q c.F c.R c.S (succ c.N) (coeffAdd c.q c.F r s)
  refine map_addition b (evaluation c Y low) a x y z w (ofJet b (D X)) (ofJet b (D Y))
    (Common.one_le_succ c.N) hx ?_
  dsimp only
  rw [l.1, l.2, k.1, k.2, evaluation_const]
  exact h

#print axioms represents_add

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
