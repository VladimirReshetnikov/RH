import IPRADerivations.Algebra.FiniteSeries.Distributivity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetPiece
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSplitCell

/-! Split a weighted binomial term of two series at the same precision as a scalar entry. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

private theorem separate_entries (p k F R S X U D I C d N i j A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le ((i+j)+(i+j)) d)
    (l r : PTm n) (hl : Γ ⊢[PRAAx] lt l N) (hr : Γ ⊢[PRAAx] lt r N) :
    let q := pw p k
    let Y := monicPower q F R S X (I*j)
    let mul := monicMul q F R S
    Γ ⊢[PRAAx] piece p k F R S X d (i+j) (scalarVector q F (binom (i+j) i)
        (mul (entry A l) (entry (jetAct q F R S N Y B) r))) ≐
      mul (entry (jetPiece p k F R S X d N i A) l) (entry (jetErrorPiece p k F R S X U C N j B) r) := by
  intro q Y mul
  refine (piece_congr _ _ _ _ _ _ _ (.eqRefl _) (scalar_right_congr _ _ _
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_act_at _ _ _ _ _ _ _ _ hr)))).eqTrans ?_
  exact (separate p k F R S X U D I C d i j (entry A l) (entry B r) hp hs hq hF hR root h).eqTrans
    (mul_pair_congr _ _ _ _ (jet_piece_at _ _ _ _ _ _ _ _ _ _ _ hl)
      (jet_error_piece_at _ _ _ _ _ _ _ _ _ _ _ _ hr)).eqSymm

theorem jet_separate (p k F R S X U D I C d N i j A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le ((i+j)+(i+j)) d) :
    let q := pw p k
    let Y := monicPower q F R S X (I*j)
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] jetPiece p k F R S X d N (i+j)
        (jetScale q F N (binom (i+j) i) (mul A (jetAct q F R S N Y B))) ≐
      mul (jetPiece p k F R S X d N i A) (jetErrorPiece p k F R S X U C N j B) := by
  dsimp only
  refine jet_mul_action _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF ?_
  unfold jetActionPairs
  ipra_enter [hl] with [hp,hs,hq,hF,hR,root,h] using [subst_jetActionRow,subst_prime,TerminalJetExponential.subst_scales,
    subst_monicPower,subst_scalarVector,subst_weight,subst_jetAct,subst_jetPiece,subst_jetErrorPiece,
    binom,bden,fact,pw]
  dsimp only [jetActionRow]
  ipra_enter [hr] with [hp,hs,hq,hF,hR,root,h,hl] using [subst_entry,Coefficients.subst_coeffMul,Coefficients.subst_coeffScale,subst_monicMul,subst_prime,TerminalJetExponential.subst_scales,
    subst_monicPower,subst_scalarVector,subst_weight,subst_jetAct,subst_jetPiece,subst_jetErrorPiece,
    binom,bden,fact,pw]
  exact separate_entries _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hq hF hR root h _ _ hl hr

#print axioms jet_separate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
