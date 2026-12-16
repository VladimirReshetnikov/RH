import IPRADerivations.Algebra.DividedPowers.KummerLadderFacts
import IPRADerivations.Algebra.DividedPowers.EulerLadder
import IPRADerivations.Algebra.DividedPowers.OrdinaryEvaluation

/-! # The evaluation invariant through one step of the Kummer ladder

With `ev` the evaluation of polynomial jets at the formal first coordinate `U`
(`evaluation`), a pair `(B, V)` of the ladder carries the invariant
`t · (ev V − x · ev B) = 0` for the first coordinate `x` of its multiple.

* `eval_double_step`: the doubled pair carries it for the doubled multiple, with
  the same `t` (`ladder_double`).
* `eval_odd_step`: the odd pair carries it for `n + (n + 1)`, with `t T²`
  (`ladder_adjacent`, `odd_lower`, `U = T² w`). -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer (middle center leading trailing numerator)
open Coefficients TableRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_double_step (c : TableContext Γ) (a P : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) (cubicIteration c.q c.F c.R c.S c.N a c.N) one)
    {x x2 t : Jet (atLength c (succ c.N))}
    (inv : t * (evaluation c _ low (ofJet (atLength c (succ c.N)) (sndT P)) -
      x * evaluation c _ low (ofJet (atLength c (succ c.N)) (fstT P))) = 0)
    (kd : x2 * (1 - x * x) ^ 2 = middle (constant (atLength c (succ c.N)) a) x x) :
    t * (evaluation c _ low (ofJet (atLength c (succ c.N))
        (sndT (doublePair c.q c.F c.R c.S (succ c.N) (jetConst c.q c.F (succ c.N) a) P))) -
      x2 * evaluation c _ low (ofJet (atLength c (succ c.N))
        (fstT (doublePair c.q c.F c.R c.S (succ c.N) (jetConst c.q c.F (succ c.N) a) P)))) = 0 := by
  let b := atLength c (succ c.N)
  let A := jetConst c.q c.F (succ c.N) a
  let L := leadingJet c.q c.F c.R c.S (succ c.N) (fstT P) (sndT P) (fstT P) (sndT P)
  have eB : ofJet b (fstT (doublePair c.q c.F c.R c.S (succ c.N) A P)) =
      leading (ofJet b (fstT P)) (ofJet b (sndT P)) (ofJet b (fstT P)) (ofJet b (sndT P)) ^ 2 := by
    have e : ofJet b (fstT (doublePair c.q c.F c.R c.S (succ c.N) A P)) =
        ofJet b (jetMul c.q c.F c.R c.S (succ c.N) L L) := of_jet_congr b (fst_pair _ _)
    rw [e, of_jet_mul, of_jet_leading b]; ring
  have eV : ofJet b (sndT (doublePair c.q c.F c.R c.S (succ c.N) A P)) =
      numerator (ofJet b A) (ofJet b (fstT P)) (ofJet b (sndT P)) (ofJet b (fstT P)) (ofJet b (sndT P)) 0 := by
    have e : ofJet b (sndT (doublePair c.q c.F c.R c.S (succ c.N) A P)) =
        ofJet b (centerJet c.q c.F c.R c.S (succ c.N) A (fstT P) (sndT P) (fstT P) (sndT P)) :=
      of_jet_congr b (snd_pair _ _)
    rw [e, of_jet_center b]; unfold numerator; ring
  have hA : evaluation c _ low (ofJet b A) = constant b a := evaluation_const c _ low a
  rw [eB, eV]
  exact Euler.ladder_double (evaluation c _ low) (ofJet b A) inv (by rw [hA]; exact kd)

theorem eval_odd_step (c : TableContext Γ) (a P P' : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) (cubicIteration c.q c.F c.R c.S c.N a c.N) one)
    (hd : Γ ⊢[PRAAx] le one c.N)
    (hV : Γ ⊢[PRAAx] entry (sndT P) zero ≐ coeffZero c.q c.F)
    (hV' : Γ ⊢[PRAAx] entry (sndT P') zero ≐ coeffZero c.q c.F)
    {xr xs xp t w : Jet (atLength c (succ c.N))}
    (invr : t * (evaluation c _ low (ofJet (atLength c (succ c.N)) (sndT P)) -
      xr * evaluation c _ low (ofJet (atLength c (succ c.N)) (fstT P))) = 0)
    (invs : t * (evaluation c _ low (ofJet (atLength c (succ c.N)) (sndT P')) -
      xs * evaluation c _ low (ofJet (atLength c (succ c.N)) (fstT P'))) = 0)
    (ka : xp * ofJet (atLength c (succ c.N)) (cubicIteration c.q c.F c.R c.S c.N a c.N) *
      (1 - xs * xr) ^ 2 = (xs - xr) ^ 2)
    (hX : ofJet (atLength c (succ c.N)) (cubicIteration c.q c.F c.R c.S c.N a c.N) =
      ofJet (atLength c (succ c.N)) (indeterminateJet c.q c.F c.R c.S (succ c.N)) *
        ofJet (atLength c (succ c.N)) (indeterminateJet c.q c.F c.R c.S (succ c.N)) * w)
    (hw : IsUnit w) :
    t * (ofJet (atLength c (succ c.N)) (indeterminateJet c.q c.F c.R c.S (succ c.N)) *
        ofJet (atLength c (succ c.N)) (indeterminateJet c.q c.F c.R c.S (succ c.N))) *
      (evaluation c _ low (ofJet (atLength c (succ c.N)) (sndT (oddPair c.q c.F c.R c.S (succ c.N) P P'))) -
        xp * evaluation c _ low (ofJet (atLength c (succ c.N)) (fstT (oddPair c.q c.F c.R c.S (succ c.N) P P')))) =
      0 := by
  let b := atLength c (succ c.N)
  have hN2 : Γ ⊢[PRAAx] le two (succ c.N) := Order.succ_le_succ hd
  let L := leadingJet c.q c.F c.R c.S (succ c.N) (fstT P) (sndT P) (fstT P') (sndT P')
  have eB : ofJet b (fstT (oddPair c.q c.F c.R c.S (succ c.N) P P')) =
      leading (ofJet b (fstT P)) (ofJet b (sndT P)) (ofJet b (fstT P')) (ofJet b (sndT P')) ^ 2 := by
    have e : ofJet b (fstT (oddPair c.q c.F c.R c.S (succ c.N) P P')) =
        ofJet b (jetMul c.q c.F c.R c.S (succ c.N) L L) := of_jet_congr b (fst_pair _ _)
    rw [e, of_jet_mul, of_jet_leading b]; ring
  have hW := odd_lower b P P' hN2 hV hV'
  rw [of_jet_mul, of_jet_trailing b, ← pow_two] at hW
  have hY := evaluation_indeterminate c _ low hd
  rw [eB]
  exact Euler.ladder_adjacent (evaluation c _ low) invr invs ka hW hY hX hw

#print axioms eval_double_step
#print axioms eval_odd_step

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
