import IPRADerivations.Algebra.DividedPowers.PolynomialRows
import IPRADerivations.Algebra.DividedPowers.ThetaModulusReduction

/-! # Polynomial rows under a change of coefficients

`PolynomialRows c A d P` says that the coefficient list `A`, read through the
degree `d`, represents the polynomial `P` over the ring of divided-power
tables of `c`. It is the bridge by which a polynomial identity over a
commutative ring becomes a statement about coded tables.

The ring homomorphism `coefficientMap` induced by a coefficient homomorphism
`f` carries it: the list `jetMap f (succ d) x A` represents `P.map` of the
homomorphism over the target context (`polynomial_rows_coefficient_map`). For
a monic packet and a modulus dividing the source modulus the homomorphism is
`reductionMap` and the list is the projected one (`polynomial_rows_reduce`).
So a polynomial realized over the tables at one precision is realized at
every lower precision and every shorter length. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Polynomial rows are carried by the ring homomorphism induced by a coefficient homomorphism. -/
theorem polynomial_rows_coefficient_map (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (len : Γ ⊢[PRAAx] le b.N c.N) {A : PTm n} {d : ℕ} {P : Polynomial (Carrier c)}
    (h : PolynomialRows c A d P) :
    PolynomialRows b (jetMap f (succ (num d)) x A) d
      (P.map (coefficientMap c b f x hom len)) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.degree, ?_⟩
  intro j hj
  rw [Polynomial.coeff_map, ← h.row j hj]
  have hi : Γ ⊢[PRAAx] lt (num j) (succ (num d)) :=
    Common.lt_succ_of_le (OrderTactics.num_le_num (n := n) (Γ := Γ) hj)
  exact (constant_table_congr b (jet_map_at f _ _ _ _ hi)).trans
    (coefficientMap_constant c b f x hom len _).symm

variable [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- Polynomial rows over a monic packet reduce modulo every divisor of the modulus, at every
shorter length. -/
theorem polynomial_rows_reduce (c : TableContext Γ) (Q T i : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N)
    {A : PTm n} {d : ℕ} {P : Polynomial (Carrier c)} (h : PolynomialRows c A d P) :
    PolynomialRows (reducedContext c Q T i hQ) (projectJet Q c.F (succ (num d)) A) d
      (P.map (reductionMap c Q T i hQ dv hi)) :=
  polynomial_rows_coefficient_map c (reducedContext c Q T i hQ) projectBody (pairT Q c.F)
    (full_hom c.q Q c.F c.R c.S T c.hq hQ dv c.hF c.hR) hi h

#print axioms polynomial_rows_coefficient_map
#print axioms polynomial_rows_reduce

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
