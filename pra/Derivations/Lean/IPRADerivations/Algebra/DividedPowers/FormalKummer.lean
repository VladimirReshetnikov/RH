import IPRADerivations.Algebra.DividedPowers.FormalAdditivityInduction
import IPRADerivations.Algebra.DividedPowers.EulerKummer

/-! # Kummer's relations for the multiples of the formal point

Write `x_r` for the first coordinate of `[r]P` in the jet ring, `X = x_1 = U`.
For every term `s`, with `r = s + 1`:

* adjacent (`formal_kummer_adjacent`):
  `x_{2r+1} · X · (1 − x_{r+1} x_r)² = (x_{r+1} − x_r)²`;
* doubling (`formal_kummer_double`):
  `x_{2r} · (1 − x_r²)² = middle a x_r x_r`.

`[r+1]P = P + [r]P` exactly, so `[r+1]P − [r]P = P` by cancellation, and
`[r+1]P + [r]P`, `[r]P + [r]P` have the first coordinates of `[2r+1]P`, `[2r]P` by
additivity. These are the identities of the binary Kummer recursion for the
numerator of the multiplication map. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer (middle)
open Coefficients TableRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem formal_kummer_adjacent (c : TableContext Γ) (a h s : PTm n) (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h))
    (hN : Γ ⊢[PRAAx] le one c.N) :
    let b := atLength c (succ c.N)
    let x := fun k => ofJet b (fstT (formalMultiple c.q c.F c.R c.S c.N a k))
    x (succ (succ s + s)) * ofJet b (cubicIteration c.q c.F c.R c.S c.N a c.N) *
        (1 - x (succ s) * x s) ^ 2 = (x (succ s) - x s) ^ 2 := by
  intro b x
  have hb : Γ ⊢[PRAAx] le one (succ c.N) := Common.one_le_succ c.N
  have pos := table_modulus_pos c
  let U := cubicIteration c.q c.F c.R c.S c.N a c.N
  let Tt := indeterminateJet c.q c.F c.R c.S (succ c.N)
  let A := formalMultiple c.q c.F c.R c.S c.N a (succ s)
  let B := formalMultiple c.q c.F c.R c.S c.N a s
  have hU0 : Γ ⊢[PRAAx] entry U zero ≐ coeffZero c.q c.F := cubic_iteration_initial _ _ _ _ _ _ _ pos
  have hA0 := point_x_initial c a (succ s)
  have hB0 := point_x_initial c a s
  have hP : ofJet b Tt ^ 2 + constant b a * ofJet b U * ofJet b Tt = ofJet b U + ofJet b U ^ 3 :=
    ordinary_cubic c a
  have hA : ofJet b (sndT A) ^ 2 + constant b a * ofJet b (fstT A) * ofJet b (sndT A) =
      ofJet b (fstT A) + ofJet b (fstT A) ^ 3 := point_curve c a (succ s)
  have hB : ofJet b (sndT B) ^ 2 + constant b a * ofJet b (fstT B) * ofJet b (sndT B) =
      ofJet b (fstT B) + ofJet b (fstT B) ^ 3 := point_curve c a s
  -- `A = P + B`
  have eA : Γ ⊢[PRAAx] A ≐ addPair c.q c.F c.R c.S (succ c.N) a U Tt B := formal_multiple_succ _ _ _ _ _ _ _
  have ax : ofJet b (fstT A) = ofJet b (addX c.q c.F c.R c.S (succ c.N) a U Tt (fstT B) (sndT B)) :=
    of_jet_congr b ((congrFst eA).eqTrans (fst_pair _ _))
  have ay : ofJet b (sndT A) = ofJet b (addY c.q c.F c.R c.S (succ c.N) a U Tt (fstT B) (sndT B)) :=
    of_jet_congr b ((congrSnd eA).eqTrans (snd_pair _ _))
  have hXA := cleared_addX b a U Tt (fstT B) (sndT B) hb hU0
  have hYA := cleared_addY b a U Tt (fstT B) (sndT B) hb hU0
  rw [← ax] at hXA
  rw [← ay] at hYA
  -- `A − B = P`
  have uAB := den_unit_of_initial b (fstT A) (fstT B) hb hA0
  obtain ⟨Xm, Ym, hXm, hYm⟩ := Euler.exists_sum (a := constant b a) (y := ofJet b (sndT A))
    (w := -ofJet b (sndT B) - constant b a * ofJet b (fstT B)) uAB
  have back := (Euler.add_cancel hP hB (den_unit_of_initial b U (fstT B) hb hU0) uAB hXA hYA hXm hYm).1
  -- `A + B` has the first coordinate of `[2r+1]P`
  have hXp := cleared_addX b a (fstT A) (sndT A) (fstT B) (sndT B) hb hA0
  have near := ((near_iff b _ _ _ _).mp (by have e := additive c a h (succ s) s hq hN; unfold additiveFm at e; exact e)).1
  rw [near] at hXp
  have roots := (Euler.kummer_roots hA hB uAB hXp hXm).2
  rw [back] at roots
  unfold Euler.den at roots
  linear_combination roots

theorem formal_kummer_double (c : TableContext Γ) (a h s : PTm n) (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h))
    (hN : Γ ⊢[PRAAx] le one c.N) :
    let b := atLength c (succ c.N)
    let x := fun k => ofJet b (fstT (formalMultiple c.q c.F c.R c.S c.N a k))
    x (succ (s + s)) * (1 - x s * x s) ^ 2 = middle (constant b a) (x s) (x s) := by
  intro b x
  have hb : Γ ⊢[PRAAx] le one (succ c.N) := Common.one_le_succ c.N
  let A := formalMultiple c.q c.F c.R c.S c.N a s
  have hA0 := point_x_initial c a s
  have hA : ofJet b (sndT A) ^ 2 + constant b a * ofJet b (fstT A) * ofJet b (sndT A) =
      ofJet b (fstT A) + ofJet b (fstT A) ^ 3 := point_curve c a s
  have hXp := cleared_addX b a (fstT A) (sndT A) (fstT A) (sndT A) hb hA0
  have near := ((near_iff b _ _ _ _).mp (by have e := additive c a h s s hq hN; unfold additiveFm at e; exact e)).1
  rw [near] at hXp
  have d := Euler.kummer_double hA hXp
  unfold Euler.den at d
  linear_combination d

#print axioms formal_kummer_adjacent
#print axioms formal_kummer_double

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
