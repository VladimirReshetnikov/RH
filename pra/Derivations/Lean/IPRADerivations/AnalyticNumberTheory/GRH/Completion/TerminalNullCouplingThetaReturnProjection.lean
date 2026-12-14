import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReturnedTable

/-! # Project the result of a linear observation

Apply the linear map at full precision to the complete sum.
Projecting its result is the same as reducing the sum at full
width and then applying the induced map. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
  exact congrInst2 _ (project_jet_at _ _ _ _ _ hi).eqSymm (.eqRefl _)

theorem project_return_sum (g u : PTm 2) (p q F D I P S d Q b m E A B Λ r M W H y v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hi : Γ ⊢[PRAAx] le one I) (hI : Γ ⊢[PRAAx] le I D)
    (hF : Γ ⊢[PRAAx] le one F) (hP : Γ ⊢[PRAAx] lt P (pw p F))
    (perm : Γ ⊢[PRAAx] routes A B Q r) (res : Γ ⊢[PRAAx] gramRoutes p F P S Q b m E A r M W H)
    (lin : Γ ⊢[PRAAx] linearReduction g q F q D y)
    (rows : Γ ⊢[PRAAx] extendedRows projectBody u p F P S d (volume Q b m) E Λ r M H (pairT p F) v) :
    let N := wordLength d (volume Q b m)
    let z := pairT y (pairT p I)
    let C := returnedTable (coeffChain g projectBody) p F d r z Λ
    Γ ⊢[PRAAx] projectJet p I N (jetMap g N y (weightedSum u q F N H W v)) ≐
      projectedCoupling p d Q b m E A C I r := by
  intro N z C
  let L := volume Q b m
  let w := FiniteSeries.familyData p F P S N L M (variableTable p F d L) E Λ r d
  have pos := le_trans Common.one_le_two hp.andE₁
  have h := linear_reduction_chain g projectBody q F q D p I y (pairT p I) lin
    (project_linear _ _ _ _ pos hq hd hI)
  have red := projected_output g p I y pos
  have obs := residue_linearity _ _ _ _ _ _ hq pos hd h red
  have lift := returned_linear_table _ p F I d r z Λ red
  have proj := project_linear q F p F pos hq hd (le_refl _)
  have eq := additive_map_weighted projectBody u formSeriesBody q F p F (pairT p F) N H W v w
    proj.andE₁ proj.andE₂ rows
  refine (project_return g q p F D I y N _ hq pos hd hI lin).eqTrans ?_
  refine (jet_map_congr (coeffChain g projectBody) N z eq).eqTrans ?_
  exact linear_resolution _ p F I P S d Q b m E A B Λ C r M W H z hp hi hF hP perm res obs lift

#print axioms project_return
#print axioms project_return_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
