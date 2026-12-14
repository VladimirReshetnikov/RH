import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBinomialRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectUnit

/-! The projection to width I and modulus p kills the I-th power of
the generator. At full width the defining relation supplies the factor p. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (scalar_right_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries fold_length_congr)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basis_outside (p I i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le I i) :
    Γ ⊢[PRAAx] MonicBasis.basis p I i ≐ digitRows p I zero := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hp,hi] using [MonicBasis.subst_basis,subst_digitRows,subst_entry]
  ipra_scope j sh Δ shifting [p,I,i]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates p' I') hj
  exact (basis_at p' I' i' j hp hj).eqTrans
    ((eqb_of_ne (Common.ne_of_lt (lt_of_lt_of_le hj hi))).eqTrans z.eqSymm)

theorem project_generator_power (p Q D I R S U : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hdvd : Γ ⊢[PRAAx] dvd p Q)
    (hI : Γ ⊢[PRAAx] le I D) (hD : Γ ⊢[PRAAx] le two D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (root : Γ ⊢[PRAAx] monicPower Q D R S (MonicBasis.basis Q D one) D ≐ scalarVector Q D p U) :
    Γ ⊢[PRAAx] scalarVector p I one (monicPower Q D R S (MonicBasis.basis Q D one) I) ≐
      digitRows p I zero := by
  ipra_cases (lt_or_eq_of_le hI) as [small,full] with [hp,hQ,hdvd,hI,hD,hR,root]
  · have e := MonicBasis.generator_power Q D R S I hQ hD hR small
    exact (scalar_right_congr p I one e).eqTrans
      ((project_basis p Q D I I hp hQ hI).eqTrans (basis_outside p I I hp (le_refl I)))
  · have pos := le_trans Common.one_le_two hp
    have self : _ ⊢[PRAAx] dvd p p :=
      dvd_of_eq' (Common.pos_of_one_le pos) (Common.mul_one_right p).eqSymm
    have e := (fold_length_congr (var 1) _ _ _ _ (MonicBasis.basis Q D one) full).eqTrans root
    exact (scalar_right_congr p I one e).eqTrans
      ((project_scale p Q D I p U pos (le_trans Common.one_le_two hQ) hdvd hI).eqTrans
        (scalar_vector_dvd p I p _ pos self))

#print axioms basis_outside
#print axioms project_generator_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
