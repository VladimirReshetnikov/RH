import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonicTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRawProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFiniteSource

/-! Produce the twisted row comparison by multiplying both sides of the original scalar equality. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open GaussianRationalFubini (rowBody row_body_at row_entry)
open TerminalJetResidueProducts (rem_sum_factor)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weighted_coordinate_as_residue_sum
  scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

theorem twisted_row {Δ : List (Fm PTm 1)} (b d j F R S X k l : PTm 1) (Z G : PTm 2)
    (hp : Δ ⊢[PRAAx] prime a.p) (hq : Δ ⊢[PRAAx] le two (pw a.p (d+d)))
    (hF : Δ ⊢[PRAAx] le one F) (hR : Δ ⊢[PRAAx] lt R (pw (pw a.p (d+d)) F))
    (hl : Δ ⊢[PRAAx] lt l F)
    (e : Δ ⊢[PRAAx] localEquality a.p d F R S (inst2 G j (var 0)) (s.rawVector a b d j F Z)) :
    let q := pw a.p (d+d)
    let T := monicPower q F R S X k
    Δ ⊢[PRAAx] agreesAt a.p (d+d) (multiply (natCode (pw a.p d))
      (multiply (clearedTarget a.p d G j) (natCode (entry T l))))
      (natCode (entry (s.rawVector a b d j F (leftProduct q F R S T Z)) l)) := by
  intro q T
  have prod := s.raw_product a b d j F R S T Z (le_trans Common.one_le_two hq) hF
  exact agree_congr (.eqRefl _) (natCode_congr (entry_congr prod (.eqRefl _)))
    (twist_target _ _ _ _ _ X k _ _ _ hp hq hF hR hl e)

end SourcePlan

#print axioms SourcePlan.twisted_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
