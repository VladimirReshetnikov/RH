import IPRADerivations.Algebra.FiniteSeries.LinearResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernel
import IPRADerivations.Algebra.FiniteSeries.SplitChain

/-! # A split extension gives the residue return

Compose the original retraction with reduction to I coordinates.
The result acts on residue vectors. Its composite with the
extended input gives exactly the projected base vector. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_output (g : PTm 2) (p I y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] reducedOutput (coeffChain g projectBody) p I (pairT y (pairT p I)) := by
  unfold reducedOutput
  ipra_enter with [hp] using [subst_coeffScale,subst_inst2]
  ipra_scope A sh Δ shifting [p,I,y]
  have eq := (coeff_chain_at (Γ := Δ) g projectBody A y' (pairT p' I')).eqTrans (project_body _ _ _)
  exact (FiniteSeries.scalar_right_congr _ _ _ eq).eqTrans
    ((shrink_scalar _ _ _ _ hp (le_refl _)).eqTrans eq.eqSymm)

theorem split_residue (f g : PTm 2) (q p D I F x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hi : Γ ⊢[PRAAx] le I D)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q D x y)
    (scal : Γ ⊢[PRAAx] homNatScale f q D q F x)
    (norm : Γ ⊢[PRAAx] reducedOutput f q F x)
    (lin : Γ ⊢[PRAAx] linearReduction g q F q D y) :
    let h := coeffChain g projectBody
    let z := pairT y (pairT p I)
    Γ ⊢[PRAAx] linearReduction h p F p I z ⋏ residueReturn f h p F I x z := by
  intro h z
  have a := linear_reduction_chain g projectBody q F q D p I y (pairT p I) lin
    (project_linear _ _ _ _ hp hq hd hi)
  have b := projected_output g p I y hp
  refine .andI (residue_linearity _ _ _ _ _ _ hq hp hd a b) ?_
  unfold residueReturn h z
  ipra_enter with [hq,hp,hd,hi,ret,scal,norm,a,b] using [subst_inst2,subst_scalarVector,
    subst_coeffRetraction,subst_homNatScale,subst_reducedOutput,subst_linearReduction,dvd]
  ipra_scope A sh Δ shifting [q,p,D,I,F,x,y]
  have fix := shrink_scalar q' D' D' A hq (le_refl _)
  have eq := (coeff_map_scale _ _ _ _ _ _ _ _ A
    (hom_nat_scale_at f _ _ _ _ _ one scal)).eqTrans (reduced_output_at _ _ _ _ A norm)
  have back := (congrInst2 g eq.eqSymm (.eqRefl y')).eqTrans
    (coeff_retraction_at f g q' D' x' y' _ ret fix)
  refine (linear_residue _ _ _ _ _ _ _ hq hp a b).eqTrans ?_
  refine (coeff_chain_at g projectBody _ _ _).eqTrans ((project_body _ _ _).eqTrans ?_)
  exact (FiniteSeries.scalar_right_congr _ _ _ back).eqTrans
    ((project_scale p' q' D' I' one A hp hq hd hi).eqTrans (shrink_scalar _ _ _ _ hp (le_refl _)))

#print axioms projected_output
#print axioms split_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
