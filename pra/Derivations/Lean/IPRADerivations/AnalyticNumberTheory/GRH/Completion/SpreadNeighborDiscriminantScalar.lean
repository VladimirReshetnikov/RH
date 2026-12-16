import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianBezout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborClearing

/-! Scalar Bézout coefficients for a trace dual.
For a discriminant Δ prime to D, let a be its computed inverse
modulo D and b the quotient of Δ a by D. The coefficients in the
Gaussian code are a and −b. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDiscriminantScalar

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianTranslatedNonconstant (recode_eq)
open SourceCoefficientReductionSignedScalar (signed signed_mul signed_add signed_one signed_congr
  signed_canonical subst_signed)
open SpreadNeighborNormalize (inverse subst_inverse unit_pivot)
open SpreadNeighborIntegral (integer)
open SpreadNeighborBezout (distribute)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {Δ D p x : PTm n}

def quotient (Δ D : PTm n) := quo (Δ * inverse Δ D) D

def factor (Δ D : PTm n) := signed (inverse Δ D) zero

def correction (Δ D : PTm n) := signed zero (quotient Δ D)

ipra_subst quotient [subst_inverse]
ipra_subst factor [subst_inverse,subst_signed]
ipra_subst correction [subst_quotient,subst_signed]

theorem integer_signed (a b : PTm n) : Γ ⊢[PRAAx] integer (signed a b) :=
  SpreadNeighborNumerator.integer_of_signed (recode_eq _ (signed_canonical _ _))

theorem coefficients (hd : Γ ⊢[PRAAx] le two D) (h : Γ ⊢[PRAAx] gcd Δ D ≐ one) :
    Γ ⊢[PRAAx] Δ * inverse Δ D ≐ D * quotient Δ D + one := by
  have r := (PowerResidue.inv_spec hd h).eqTrans (Euler.rem_small hd (hd : Γ ⊢[PRAAx] lt one D))
  exact (div_mod_at (Common.pos_of_two_le hd)).andE₁.eqTrans (congrAdd (.eqRefl _) r)

theorem signed_equation {a b : PTm n} (e : Γ ⊢[PRAAx] Δ*a ≐ D*b+one) :
    Γ ⊢[PRAAx] qadd (qmul (signed a zero) (signed Δ zero))
      (qmul (signed D zero) (signed zero b)) ≐ qone := by
  refine (qadd_congr (signed_mul _ _ _ _) (signed_mul _ _ _ _)).eqTrans
    ((signed_add _ _ _ _).eqTrans ((signed_congr ?_).eqTrans signed_one))
  ipra_lc natEq e

theorem unit (hd : Γ ⊢[PRAAx] le two D) (h : Γ ⊢[PRAAx] gcd Δ D ≐ one) :
    Γ ⊢[PRAAx] qadd (qmul (factor Δ D) (signed Δ zero))
      (qmul (signed D zero) (correction Δ D)) ≐ qone :=
  signed_equation (coefficients hd h)

theorem combine (hd : Γ ⊢[PRAAx] le two D) (h : Γ ⊢[PRAAx] gcd Δ D ≐ one)
    (hc : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qadd (qmul (factor Δ D) (qmul (signed Δ zero) x))
      (qmul (signed D zero) (qmul (correction Δ D) x)) ≐ x :=
  (qadd_congr (qmul_associative _ _ _).eqSymm (qmul_associative _ _ _).eqSymm).eqTrans
    ((distribute _ _ _).eqTrans ((qmul_congr (unit hd h) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ hc))))

#print axioms unit
#print axioms combine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDiscriminantScalar
