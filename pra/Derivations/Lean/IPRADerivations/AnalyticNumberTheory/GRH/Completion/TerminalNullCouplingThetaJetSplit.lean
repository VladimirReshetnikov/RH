import IPRADerivations.Algebra.FiniteSeries.Binomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetSeparate

/-! Separate the power of the divisible error from a single term of the binomial expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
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
open private binom_index from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSplitCell

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetMainTerm (p k F R S X d N A i : PTm n) :=
  jetPiece p k F R S X d N i (jetPower (pw p k) F R S N A i)
ipra_subst jetMainTerm [subst_jetPiece,subst_jetPower]

def jetResidualTerm (p k F R S X U C N E j : PTm n) :=
  jetErrorPiece p k F R S X U C N j (jetPower (pw p k) F R S N E j)
ipra_subst jetResidualTerm [subst_jetErrorPiece,subst_jetPower]

def jetPerturbation (p k F R S X I N E : PTm n) :=
  jetAct (pw p k) F R S N (monicPower (pw p k) F R S X I) E
ipra_subst jetPerturbation [subst_jetAct,subst_monicPower]

theorem jet_error_power (q F R S N X I E m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let Y := monicPower q F R S X
    Γ ⊢[PRAAx] jetPower q F R S N (jetAct q F R S N (Y I) E) m ≐
      jetAct q F R S N (Y (I*m)) (jetPower q F R S N E m) :=
  (jet_act_power q F R S N _ E m hq hF hR).eqTrans
    (jet_act_congr _ _ _ _ _ (power_power _ _ _ _ _ _ _ hq hF hR) (.eqRefl _))

theorem jet_split_cell (p k F R S X U D I C d N A E m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (m+m) d) (hi : Γ ⊢[PRAAx] le i m) :
    let q := pw p k
    let B := jetPerturbation p k F R S X I N E
    Γ ⊢[PRAAx] jetPiece p k F R S X d N m (jetCell q F R S N A B m i) ≐
      jetMul q F R S N (jetMainTerm p k F R S X d N A i)
        (jetResidualTerm p k F R S X U C N E (monus m i)) := by
  intro q B
  have e := eq_add_of_le hi
  have ev := jet_error_power q F R S N X I E (monus m i) hq hF hR
  refine (jet_piece_congr p k F R S X d N e (jet_scale_congr q F N (binom_index i e)
    (jet_mul_congr q F R S N (.eqRefl (jetPower q F R S N A i)) ev))).eqTrans ?_
  exact jet_separate p k F R S X U D I C d N i (monus m i) _ _ hp hs hq hF hR root
    (le_congr (congrAdd e e) (.eqRefl _) h)

#print axioms jet_error_power
#print axioms jet_split_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
