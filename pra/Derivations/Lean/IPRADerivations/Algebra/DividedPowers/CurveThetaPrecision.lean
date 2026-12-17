import IPRADerivations.Algebra.DividedPowers.CurveThetaTestMap
import IPRADerivations.Algebra.DividedPowers.CurveThetaRestriction
import IPRADerivations.Algebra.FiniteSeries.TowerScalarUnit

/-! # Change of coefficients and of length for the theta test of a curve, in one step

The restriction to a shorter table after a change of coefficients is the
change of coefficients into the shorter table (`restrict_coefficient_map`).
Hence a theta test over the packet of `c` at the length `c.N` gives the theta
test of the image curve over the packet of `b` at every length `i ≤ c.N`
(`curve_theta_map_shorter`), with the constant replaced by its image under
`coefficientMap c (atLength b i)`.

The only relation between the two moduli is that the target modulus divides
the source modulus (`pred_rem_of_dvd` turns it into the relation
`(q − 1) mod Q = Q − 1` used by `curve_theta_map`). For two powers of a
prime, `c.q = p^k` and `b.q = p^j` with `j ≤ k`, this is divisibility of
powers. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Restricting after a change of coefficients is the change of coefficients into the shorter
table. -/
theorem restrict_coefficient_map (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (i : PTm n) (hi : Γ ⊢[PRAAx] le i c.N) (e : Carrier c) :
    restrict (atLength b c.N) i hi (coefficientMap c (atLength b c.N) f x hom (le_refl c.N) e) =
      coefficientMap c (atLength b i) f x hom hi e := by
  induction e using table_ind c
  rfl

variable [UnitalCoefficients]

/-- A theta test is carried by a coefficient homomorphism to the theta test of the image curve at
every shorter length. -/
theorem curve_theta_map_shorter (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (dv : Γ ⊢[PRAAx] dvd b.q c.q)
    (i : PTm n) (hi : Γ ⊢[PRAAx] le i c.N)
    (a β z k m P : PTm n) (e : Carrier c) (h : curveThetaTest c a β z k m P e) :
    curveThetaTest (atLength b i) (inst2 f a x) (inst2 f β x) (inst2 f z x) k m
      (jetMap f (succ (succ (succ m))) x P) (coefficientMap c (atLength b i) f x hom hi e) := by
  have hpred := pred_rem_of_dvd b.q c.q (table_modulus_pos b) (table_modulus_pos c) dv
  have long := curve_theta_map c b f x hom hpred a β z k m P e h
  have short := curve_theta_restrict (atLength b c.N) i hi _ _ _ k m _ _ long
  rw [restrict_coefficient_map c b f x hom i hi e] at short
  exact short

#print axioms restrict_coefficient_map
#print axioms curve_theta_map_shorter

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
