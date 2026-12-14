import IPRADerivations.Algebra.FiniteSeries.Frobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! The packed monic residue representation admits the finite series Frobenius law. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (ModularCoefficients)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_vector_dvd (p F a V : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] dvd p a) :
    Γ ⊢[PRAAx] scalarVector p F a V ≐ digitRows p F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,h] using [subst_scalarVector,subst_digitRows,dvd]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (Syn.shift p) _) hl
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ z.eqSymm)
  exact dvd_mul' (Common.pos_of_one_le hp) _ h

scoped instance residueModularCoefficients : ModularCoefficients where
  coeff_scale_dvd := @scalar_vector_dvd

#print axioms scalar_vector_dvd
#print axioms residueModularCoefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
