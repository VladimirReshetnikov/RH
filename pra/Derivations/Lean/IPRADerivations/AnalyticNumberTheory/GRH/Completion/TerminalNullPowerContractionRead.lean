import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerContractionSum
import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws

/-! The lifted coupling coefficient is the reduction of the natural sum
of the weighted column coordinates at the original precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)

open LeanProofs.IPRA.Algebra.FiniteAlgebra (scaled_sum_step)

theorem contraction_sum (p F S H A X Y N j m l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (_hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (couplingCoefficient p F S H A X Y N j m) l ≐
      rem (contractionSum p F S H A X Y N j m l) (pw p (succ H)) := by
  unfold couplingCoefficient liftWeighted
  ipra_induct m using [subst_entry,subst_scalarVector,subst_multinomial,subst_contraction,subst_contractionSum]
  · have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (pw p (succ H)) _) hl
    unfold contractionSum
    ipra_rw [contraction_zero,sum_zero,scalar_vector_at _ _ _ _ _ hl,z,mul_zero]
      using [subst_entry,subst_scalarVector]
  · ipra_step [ih] with [hp,hl] using [Fermat.subst_prime,subst_entry,subst_scalarVector,
      subst_multinomial,subst_contraction,subst_contractionSum]
    ipra_scope k sh Δ shifting [p,F,S,H]
    have fields := lift_fields (Γ := Δ) p' F' S' H'
    ipra_rw [contraction_next,contraction_sum_succ] using [subst_entry,subst_scalarVector]
    dsimp only [addMonomialTerm]
    ipra_rw [fields.andE₁,fields.andE₂] using [subst_entry,subst_scalarVector,subst_sumVector]
    exact scaled_sum_step _ _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) hl ih

#print axioms contraction_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
