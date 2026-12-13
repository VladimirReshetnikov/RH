import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFourierStripTransport
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalUniformFirstOrderPolynomial
import IPRADerivations.Core.AlgebraTactics

/-! The horizontal and transverse first-order errors of a strip cell
come from the same actual polynomial and the same derivative at its
base node. The Taylor radius is uniform in the cell address. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiPolynomialCell

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFirstOrderPolynomial (slope)
open GaussianRationalUniformFirstOrderPolynomial (constant first_order_bound)
open GaussianRationalReciprocal (bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charge (C N U A M : PTm n) :=
  let K := constant C N U
  K*(M*A)*(M*A)+M*(K*A*A)
ipra_subst charge [GaussianRationalUniformFirstOrderPolynomial.subst_constant]

/-- A polynomial's local Cauchy--Riemann defect is quadratic in the
horizontal mesh size, uniformly for every cell in the compact disk. -/
theorem polynomial_cell (C N U z h v A B M : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z U one)
    (hh : Γ ⊢[PRAAx] bounded h A B) (hv : Γ ⊢[PRAAx] bounded v M one)
    (horiz : Γ ⊢[PRAAx] bounded (qadd z h) U one)
    (vert : Γ ⊢[PRAAx] bounded (qadd z (qmul v h)) U one) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (evaluate C (qadd z (qmul v h))) (evaluate C z))
      (qmul v (qsub (evaluate C (qadd z h)) (evaluate C z)))
      (charge C N U A M) (B*B) := by
  have hd := positive_product _ _ hB hB
  have h₁ := first_order_bound C z h N U A B hC hU hz horiz hB hh
  have h₂ := first_order_bound C z (qmul v h) N U (M*A) B hC hU hz vert hB
    (bounded_product_one_left hB hv hh)
  have h₃ := distance_congr (.eqRefl _) (qmul_associative v h (slope C z N)) (.eqRefl _) (.eqRefl _) h₂
  have h₄ := distance_mul_left_one hd hv h₁
  exact distance_triangle_same _ _ _ _ _ _ hd h₃ (distance_symmetric _ _ _ _ hd h₄)

/-- The cell estimate applies to the literal samples of any addressed
polynomial table once the two adjacent addresses are read back. -/
theorem read_cell (f : PTm 2) (C N U z h v A B M x y i : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z U one)
    (hh : Γ ⊢[PRAAx] bounded h A B) (hv : Γ ⊢[PRAAx] bounded v M one)
    (horiz : Γ ⊢[PRAAx] bounded (qadd z h) U one)
    (vert : Γ ⊢[PRAAx] bounded (qadd z (qmul v h)) U one)
    (base : Γ ⊢[PRAAx] inst2 f i x ≐ evaluate C z)
    (right : Γ ⊢[PRAAx] inst2 f (succ i) x ≐ evaluate C (qadd z h))
    (above : Γ ⊢[PRAAx] inst2 f i y ≐ evaluate C (qadd z (qmul v h))) :
    Γ ⊢[PRAAx] TerminalVacuumJacobiFourierRowTransport.cell f x y v (charge C N U A M) (B*B) i := by
  open GaussianRationalSyntheticDivision (qsub_congr qmul_congr) in
  exact distance_congr (qsub_congr above.eqSymm base.eqSymm)
    (qmul_congr (.eqRefl _) (qsub_congr right.eqSymm base.eqSymm)) (.eqRefl _) (.eqRefl _)
    (polynomial_cell C N U z h v A B M hC hU hB hz hh hv horiz vert)

#print axioms polynomial_cell
#print axioms read_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiPolynomialCell
