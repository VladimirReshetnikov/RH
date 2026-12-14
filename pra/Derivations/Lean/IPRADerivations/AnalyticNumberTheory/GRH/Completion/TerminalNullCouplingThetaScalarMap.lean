import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.Algebra.FiniteSeries.ScalarMap

/-! # Natural scalar compatibility for packed residue homomorphisms

On packed coordinates, scaling by one and adding zero perform
the same reduction. Preservation of zero and sums therefore gives
compatibility with all natural scalar actions. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_one_as_zero_add (q F A : PTm n) :
    Γ ⊢[PRAAx] scalarVector q F one A ≐ sumVector q F (digitRows q F zero) A := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_sumVector,subst_digitRows,subst_scalarVector]
  ipra_scope l sh Δ shifting [q,F]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates q' F') hl
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact congrAp2 remF ((one_mul _).eqTrans ((congrAdd z (.eqRefl _)).eqTrans (zero_add _)).eqSymm)
    (.eqRefl _)

theorem hom_nat_scale_of_coeff_hom (f : PTm 2) (Q F R S q J r t x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q F R S q J r t x) :
    Γ ⊢[PRAAx] homNatScale f Q F q J x := by
  refine hom_nat_scale_of_one _ _ _ _ _ _ _ _ _ _ hQ hq hom ?_
  unfold homScale
  ipra_enter [] with [hom] using [subst_coeffHom]
  refine (congrInst2 f (scalar_one_as_zero_add _ _ _) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_add _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  exact (sum_congr _ _ hom.andE₁ (.eqRefl _)).eqTrans (scalar_one_as_zero_add _ _ _).eqSymm

#print axioms scalar_one_as_zero_add
#print axioms hom_nat_scale_of_coeff_hom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
