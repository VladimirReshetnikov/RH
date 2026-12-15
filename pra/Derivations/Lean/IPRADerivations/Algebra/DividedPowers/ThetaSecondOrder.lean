import IPRADerivations.Algebra.DividedPowers.TableDifferenceSystem

/-! # Recover theta from the squared curve parameter

The equation for the horizontal coordinate is x″ = A + 6x² + Cx.
The forcing A is common to both solutions. It defaults to 2.
For two solutions the difference has second derivative
(6(x₁+x₂) + C)(x₁−x₂). This needs no division, even by two. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

structure SecondOrderTheta (C B : Carrier c) (x u v t : PTm n) (A : Carrier c := 2) : Prop where
  ix : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F
  iu : Γ ⊢[PRAAx] entry u zero ≐ coeffZero c.q c.F
  iv : Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F
  it : Γ ⊢[PRAAx] entry t zero ≐ coeffUnit c.q c.F c.R c.S
  sx : slope c x = ofTable c u
  su : slope c u = A + 6 * ofTable c x ^ 2 + C * ofTable c x
  sv : slope c v = B + ofTable c x
  st : slope c t = -ofTable c v * ofTable c t

theorem second_order_theta_unique {A C B : Carrier c} {x u v t X U V T : PTm n}
    (s : SecondOrderTheta c C B x u v t A) (r : SecondOrderTheta c C B X U V T A) :
    let j := ofTable (atLength c (succ c.N))
    j x = j X ∧ j u = j U ∧ j v = j V ∧ j t = j T := by
  have pair := table_difference_system c 0 1 (6 * (ofTable c x + ofTable c X) + C) 0
    s.ix r.ix s.iu r.iu (by rw [s.sx,r.sx]; ring) (by rw [s.su,r.su]; ring)
  let cut := restrict (atLength c (succ c.N)) c.N (le_succ_self c.N)
  have ex : ofTable c x = ofTable c X := congrArg cut pair.1
  have ev := table_same_slope c s.iv r.iv (by rw [s.sv,r.sv,ex])
  have ev' : ofTable c v = ofTable c V := congrArg cut ev
  exact ⟨pair.1,pair.2,ev,table_linear_eq c t T (-ofTable c v) s.it r.it s.st
    (by rw [r.st,ev'])⟩

#print axioms second_order_theta_unique

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
