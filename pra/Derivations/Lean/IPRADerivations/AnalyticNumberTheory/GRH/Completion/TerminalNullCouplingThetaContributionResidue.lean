import IPRADerivations.Algebra.FiniteSeries.RootPowerBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaContribution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPiece

/-! Separate the clearing factor common to the entire degree from each
ordered term. Its remaining vector is the product of a prefactor entry
with one exponential piece. The final coordinate comparison keeps the
multiplicity of the word in the expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Specialize the block factor to the monic coefficient system. -/
abbrev degreeFactor (q F R S X V D d : PTm n) :=
  LeanProofs.IPRA.Algebra.FiniteSeries.degreeFactor q F R S X V D d

export LeanProofs.IPRA.Algebra.FiniteSeries (subst_degreeFactor)

theorem numerator_factor (q F R S p D d L X V y u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := monicMul q F R S
    let P := monicPower q F R S
    Γ ⊢[PRAAx] localNumerator q F R S p D d L X (mul (mul (P V d) y) u) ≐
      mul (degreeFactor q F R S X V D d) (mul y (mul (P X ((p+one)*L)) u)) := by
  intro mul P
  refine (product_congr _ _ _ (monic_power_add q F R S X (monus D one * d) ((p+one)*L)
    hq hF hR) (.eqRefl _)).eqTrans ?_
  refine (shuffle q F R S _ _ _ _ hq hF hR).eqTrans ?_
  refine (product_congr _ _ _ (monic_raw_residue_tensor_assoc q F R S _ _ _ hq hF hR).eqSymm
    (.eqRefl _)).eqTrans ?_
  exact monic_raw_residue_tensor_assoc q F R S _ _ _ hq hF hR

theorem factor_piece (p D d F R S X V W Λ L A B z : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p (d+d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F)) :
    let q := pw p (d+d)
    let mul := monicMul q F R S
    let u := lambdaProduct q F R S Λ A B L
    Γ ⊢[PRAAx] mul (degreeFactor q F R S X V D d)
        (mul (entry W z) (piece p (d+d) F R S X d L u)) ≐
      scalarVector q F (expWeight p d L)
        (localNumerator q F R S p D d L X (factor q d F R S V W Λ A B L z)) := by
  intro q mul u
  have pos := le_trans Common.one_le_two hq
  refine (product_congr _ _ _ (.eqRefl _) (monic_scalar_right q F R S _ _ _ pos hF)).eqTrans ?_
  refine (monic_scalar_right q F R S _ _ _ pos hF).eqTrans ?_
  exact scalar_right_congr q F _ (numerator_factor q F R S p D d L X V (entry W z) u hq hF hR).eqSymm

/-- Reading a coordinate after weighting by the word frequency reduces
the original ordered contribution modulo the same prime power. -/
theorem contribution_residue (a : FamilyNetwork n) (b D d F R S X V W Λ j l L A B z : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw a.p (d+d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw a.p (d+d)) F)) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw a.p (d+d)
    let mul := monicMul q F R S
    let H := degreeFactor q F R S X V D d
    let u := lambdaProduct q F R S Λ A B L
    let r := wordFrequency (sourceWords a b d A B L z) j
    Γ ⊢[PRAAx] entry (scalarVector q F r (mul H
        (mul (entry W z) (piece a.p (d+d) F R S X d L u)))) l ≐
      rem (contribution a b D d F R S X V W Λ j l L A B z) q := by
  intro q mul H u r
  have e := factor_piece a.p D d F R S X V W Λ L A B z hq hF hR
  refine (entry_congr (scalar_right_congr q F r e) (.eqRefl _)).eqTrans ?_
  refine (entry_congr (scalar_vector_multiply q F _ _ _ (le_trans Common.one_le_two hq))
    (.eqRefl _)).eqTrans ?_
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ?_
  unfold contribution
  exact congrAp2 remF (by ipra_ring) (.eqRefl _)

#print axioms numerator_factor
#print axioms factor_piece
#print axioms contribution_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
