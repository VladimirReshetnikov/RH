import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceFold

/-! Use equality of packed sequences for quantifier-free induction,
then recover every scaled coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAlgebra (product_fold_zero product_fold_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_at (f g w : PTm 2) (p F H x y z h j : PTm n)
    (factors : Γ ⊢[PRAAx] factorScales f g w p F H x y z h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F (inst2 w j z) (inst2 f j x) (inst2 g j y) := by
  ipra_elim factors at j with [hj] using [factorScales,subst_scaledCoordinates,subst_inst2]

theorem scale_fold (f g w : PTm 2) (p F S H x y z h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (factors : Γ ⊢[PRAAx] factorScales f g w p F H x y z h) :
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F (ap2 (prodF w) h z)
      (liftedProduct f p F S H h x) (liftedProduct g p F S H h y) := by
  refine from_scalar _ _ _ _ _ ?_
  ipra_induct_upto h using [subst_scalarVector,subst_liftedProduct]
  · ipra_rw [prod_zero,initial f,initial g] using [subst_scalarVector]
    exact lifted_to_scalar _ _ _ _ _ _ _ ⟨_,_,rfl⟩ (scale_unit _ _ _ _ hp)
  · ipra_step [ih,hi] with [hp,hF,factors] using [subst_scalarVector,subst_liftedProduct,
      subst_factorScales,Fermat.subst_prime]
    ipra_rw [prod_succ w,advance f,advance g] using [subst_scalarVector]
    refine lifted_to_scalar _ _ _ _ _ _ _ ⟨_,_,rfl⟩ (scale_mul _ _ _ _ _ _ _ _ _ _ hp hF
      (from_scalar _ _ _ _ _ ih) ?_)
    exact factor_at f g w _ _ _ _ _ _ _ _ factors hi

#print axioms factor_at
#print axioms scale_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
