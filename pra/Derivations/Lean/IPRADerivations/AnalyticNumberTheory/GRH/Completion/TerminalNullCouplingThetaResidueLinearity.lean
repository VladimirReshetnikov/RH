import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearResidue

/-! # Descend a normalized linear map to the residue modulus

All three operations at precision q and at precision p agree
after coordinatewise projection. The same program therefore
acts linearly at both precisions. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_residue_congr (f : PTm 2) (q F p I x A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (lin : Γ ⊢[PRAAx] linearReduction f q F p I x) (red : Γ ⊢[PRAAx] reducedOutput f p I x)
    (eq : Γ ⊢[PRAAx] scalarVector p F one A ≐ scalarVector p F one B) :
    Γ ⊢[PRAAx] inst2 f A x ≐ inst2 f B x :=
  (linear_residue _ _ _ _ _ _ _ hq hp lin red).eqSymm.eqTrans
    ((congrInst2 f eq (.eqRefl _)).eqTrans (linear_residue _ _ _ _ _ _ _ hq hp lin red))

theorem residue_linearity (f : PTm 2) (q F p I x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (lin : Γ ⊢[PRAAx] linearReduction f q F p I x) (red : Γ ⊢[PRAAx] reducedOutput f p I x) :
    Γ ⊢[PRAAx] linearReduction f p F p I x := by
  have self := dvd_self' (Common.pos_of_one_le hp)
  refine .andI (.andI ?_ ?_) ?_
  · refine Prf.eqTrans ?_ lin.andE₁.andE₁
    exact linear_residue_congr f _ _ _ _ _ _ _ hq hp lin red
      ((project_zero p p F F (le_refl _)).eqTrans (project_zero p q F F (le_refl _)).eqSymm)
  · ipra_enter with [hp,hq,hd,self,lin,red] using [subst_homAdd,subst_linearReduction,
      subst_reducedOutput,dvd]
    unfold homAdd
    refine Prf.eqTrans ?_ (linear_reduction_add f _ _ _ _ _ _ _ lin)
    exact linear_residue_congr f _ _ _ _ _ _ _ hq hp lin red
      ((project_sum _ _ _ _ _ _ hp hp self (le_refl _)).eqTrans
        (project_sum _ _ _ _ _ _ hp hq hd (le_refl _)).eqSymm)
  · unfold homNatScale homScale
    ipra_enter with [hp,hq,hd,self,lin,red] using [subst_inst2,subst_coeffScale,subst_linearReduction,
      subst_reducedOutput,dvd]
    refine Prf.eqTrans ?_ (linear_reduction_scale f _ _ _ _ _ _ _ lin)
    exact linear_residue_congr f _ _ _ _ _ _ _ hq hp lin red
      ((project_scale _ _ _ _ _ _ hp hp self (le_refl _)).eqTrans
        (project_scale _ _ _ _ _ _ hp hq hd (le_refl _)).eqSymm)

#print axioms linear_residue_congr
#print axioms residue_linearity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
