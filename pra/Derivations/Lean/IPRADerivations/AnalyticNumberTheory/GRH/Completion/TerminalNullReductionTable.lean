import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionDigit

/-! A product over a tabulated sequence recovers the native lifted fold. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadCodedPAdicIntegrality (sDivisible_of_represents sDivisible_normalize sDivisible_zero_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem band_sequence (A : PTm 2) (p F S H Q x : PTm n) :
    Γ ⊢[PRAAx] bandProduct p F S H (sequence A Q x) Q ≐ liftedProduct A p F S H Q x := by
  refine HeckeColengthResidueAlgebra.product_fold_congr_bounded bandEntry A _ _ _ _ _ _ _ ?_
  ipra_enter [hs] using [subst_sequence]
  simp only [bandEntry,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact sequence_decode A hs

#print axioms band_sequence

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
