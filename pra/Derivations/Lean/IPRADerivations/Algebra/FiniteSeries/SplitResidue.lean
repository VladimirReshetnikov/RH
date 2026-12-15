import IPRADerivations.Algebra.FiniteSeries.ResidueReturn
import IPRADerivations.Algebra.FiniteSeries.LinearResidue

/-! # Project a linear retraction to a smaller residue algebra

Reduce the output of the retraction to the first I coordinates.
The composite is linear at the smaller modulus and recovers the
projected input after extension and reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_zero project_sum project_scale)

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_linear (q D p I : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hi : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] linearReduction projectBody q D p I (pairT p I) := by
  refine .andI (.andI ?_ ?_) ?_
  · simp only [coordinate_zero]
    exact (project_body _ _ _).eqTrans (project_zero _ _ _ _ hi)
  · ipra_enter with [hp,hq,hd,hi] using [subst_homAdd,dvd]
    unfold homAdd
    simp only [coordinate_add]
    refine (project_body _ _ _).eqTrans ?_
    exact (project_sum _ _ _ _ _ _ hp hq hd hi).eqTrans
      (HeckeColengthResidueAdd.sum_congr _ _ (project_body _ _ _).eqSymm (project_body _ _ _).eqSymm)
  · unfold homNatScale homScale
    ipra_enter with [hp,hq,hd,hi] using [subst_inst2,subst_coeffScale,dvd]
    simp only [coordinate_scale]
    refine (project_body _ _ _).eqTrans ?_
    exact (project_scale _ _ _ _ _ _ hp hq hd hi).eqTrans
      (scalar_coordinate_congr _ _ _ (project_body _ _ _).eqSymm)

theorem projected_output (g : PTm 2) (p I y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] reducedOutput (coeffChain g projectBody) p I (pairT y (pairT p I)) := by
  unfold reducedOutput
  ipra_enter with [hp] using [subst_coeffScale,subst_inst2]
  ipra_scope A sh Δ shifting [p,I,y]
  have eq := (coeff_chain_at (Γ := Δ) g projectBody A y' (pairT p' I')).eqTrans (project_body _ _ _)
  rw [coordinate_scale]
  exact (scalar_coordinate_congr _ _ _ eq).eqTrans
    ((shrink_scalar _ _ _ _ hp (le_refl _)).eqTrans eq.eqSymm)

theorem split_residue [ModularCoefficients] (f g : PTm 2) (q p D I F x y : PTm n)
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
  have fix : Δ ⊢[PRAAx] coeffScale q' D' one (scalarVector q' D' one A) ≐ scalarVector q' D' one A := by
    rw [coordinate_scale]
    exact shrink_scalar q' D' D' A hq (le_refl _)
  have eq := (coeff_map_scale _ _ _ _ _ _ _ _ A
    (hom_nat_scale_at f _ _ _ _ _ one scal)).eqTrans (reduced_output_at _ _ _ _ A norm)
  rw [coordinate_scale] at eq
  have back := (congrInst2 g eq.eqSymm (.eqRefl y')).eqTrans
    (coeff_retraction_at f g q' D' x' y' _ ret fix)
  have red := linear_residue (coeffChain g projectBody) q' F' p' I' (pairT y' (pairT p' I')) (inst2 f A x') hq hp a b
  rw [coordinate_scale] at red
  refine red.eqTrans ?_
  refine (coeff_chain_at g projectBody _ _ _).eqTrans ((project_body _ _ _).eqTrans ?_)
  exact (scalar_coordinate_congr _ _ _ back).eqTrans
    ((project_scale p' q' D' I' one A hp hq hd hi).eqTrans (shrink_scalar _ _ _ _ hp (le_refl _)))

#print axioms project_linear
#print axioms projected_output
#print axioms split_residue

end LeanProofs.IPRA.Algebra.FiniteSeries
