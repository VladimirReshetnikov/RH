import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeparate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients

/-! Apply the two exponential weights to whole coefficient tables at a fixed order. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetExponential (divisor subst_divisor factorialCost subst_factorialCost
  scales rootExponent subst_rootExponent)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetPiece (p k F R S X d N m A : PTm n) :=
  let q := pw p k
  jetScale q F N (weight p k d m)
    (jetAct q F R S N (monicPower q F R S X ((p+one)*m)) A)
ipra_subst jetPiece [subst_jetScale,subst_jetAct,subst_weight,subst_monicPower]

def jetErrorPiece (p k F R S X U C N j B : PTm n) :=
  jetAct (pw p k) F R S N (correction p k F R S X U C j) B
ipra_subst jetErrorPiece [subst_jetAct,subst_correction]

theorem jet_piece_at (p k F R S X d N m A l : PTm n) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] entry (jetPiece p k F R S X d N m A) l ≐ piece p k F R S X d m (entry A l) :=
  (jet_scale_at _ _ _ _ _ _ hl).eqTrans (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hl))

theorem jet_error_piece_at (p k F R S X U C N j B l : PTm n) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] entry (jetErrorPiece p k F R S X U C N j B) l ≐
      errorPiece p k F R S X U C j (entry B l) :=
  jet_act_at _ _ _ _ _ _ _ _ hl

theorem jet_piece_congr (p k F R S X d N : PTm n) {m m' A A' : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ m') (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] jetPiece p k F R S X d N m A ≐ jetPiece p k F R S X d N m' A' := by
  ipra_rw [hm,hA] using [subst_jetPiece]

#print axioms jet_piece_at
#print axioms jet_error_piece_at
#print axioms jet_piece_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
