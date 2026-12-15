import IPRADerivations.Algebra.FiniteSeries.SplitResidue

/-! # Projection after a linear map factors through the full residue jet -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] [CoordinateCoefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_return (g : PTm 2) (q p F D I y N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hI : Γ ⊢[PRAAx] le I D) (lin : Γ ⊢[PRAAx] linearReduction g q F q D y) :
    Γ ⊢[PRAAx] projectJet p I N (jetMap g N y A) ≐
      jetMap (coeffChain g projectBody) N (pairT y (pairT p I)) (projectJet p F N A) := by
  have h := linear_reduction_chain g projectBody q F q D p I y (pairT p I) lin
    (project_linear _ _ _ _ hp hq hd hI)
  have red := projected_output g p I y hp
  refine sequence_congr_bounded (jetMapBody projectBody) (jetMapBody (coeffChain g projectBody)) _ _ _ ?_
  ipra_enter [hi] with [hq,hp,h,red] using [subst_linearReduction,subst_reducedOutput,
    subst_projectJet,subst_jetMap]
  refine (jet_map_body projectBody _ _ _).eqTrans (Prf.eqTrans ?_ (jet_map_body _ _ _ _).eqSymm)
  refine (congrInst2 projectBody (jet_map_at g _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine (coeff_chain_at g projectBody _ _ _).eqSymm.eqTrans ?_
  refine (linear_residue _ _ _ _ _ _ _ hq hp h red).eqSymm.eqTrans ?_
  rw [CoordinateCoefficients.coordinate_scale]
  exact congrInst2 _ (project_jet_at _ _ _ _ _ hi).eqSymm (.eqRefl _)

#print axioms project_return

end LeanProofs.IPRA.Algebra.FiniteSeries
