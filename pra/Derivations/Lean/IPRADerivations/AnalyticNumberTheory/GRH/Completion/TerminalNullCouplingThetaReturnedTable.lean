import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearProjection

/-! # Compute the base table after summing in the extension

The entries of the full table need not be images of base entries.
The linear return map itself supplies the base coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def returnedTable (g : PTm 2) (p F d r y A : PTm n) :=
  extendTable g d r y (extendTable projectBody d r (pairT p F) A)
ipra_subst returnedTable [subst_extendTable]

theorem returned_linear_table (g : PTm 2) (p F I d r y A : PTm n)
    (norm : Γ ⊢[PRAAx] reducedOutput g p I y) :
    Γ ⊢[PRAAx] linearTable g p F I y A (returnedTable g p F d r y A) r d := by
  unfold linearTable linearEdges returnedTable
  ipra_enter [hj,hi] with [norm] using [subst_reducedOutput,subst_extendTable,subst_inst2,
    subst_scalarVector,subst_entry]
  refine Prf.eqTrans ?_ (FiniteSeries.scalar_right_congr _ _ _
    (extend_table_at g _ _ _ _ _ _ hi hj)).eqSymm
  refine Prf.eqTrans ?_ (reduced_output_at _ _ _ _ _ norm).eqSymm
  exact congrInst2 g ((extend_table_at projectBody _ _ _ _ _ _ hi hj).eqTrans
    (project_body _ _ _)).eqSymm (.eqRefl _)

theorem returned_projection (f g u : PTm 2) (p q F I P T d Q b m E A B Λ r M W H x y v Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le one F) (hP : Γ ⊢[PRAAx] lt P (pw p F))
    (perm : Γ ⊢[PRAAx] routes A B Q r) (res : Γ ⊢[PRAAx] gramRoutes p F P T Q b m E A r M W H)
    (lin : Γ ⊢[PRAAx] linearReduction g p F p I y)
    (norm : Γ ⊢[PRAAx] reducedOutput g p I y)
    (ret : Γ ⊢[PRAAx] residueReturn f g p F I x y)
    (sum : Γ ⊢[PRAAx] jetMap f (wordLength d (volume Q b m)) x Z ≐
      weightedSum u q F (wordLength d (volume Q b m)) H W v)
    (rows : Γ ⊢[PRAAx] extendedRows projectBody u p F P T d (volume Q b m) E
      Λ r M H (pairT p F) v) :
    Γ ⊢[PRAAx] projectJet p I (wordLength d (volume Q b m)) Z ≐
      projectedCoupling p d Q b m E A (returnedTable g p F d r y Λ) I r := by
  let L := volume Q b m
  let N := wordLength d L
  let w := FiniteSeries.familyData p F P T N L M (variableTable p F d L) E Λ r d
  have lift := returned_linear_table g p F I d r y Λ norm
  have proj := project_linear q F p F (le_trans Common.one_le_two hp.andE₁) hq hd (le_refl _)
  have eq := additive_map_weighted projectBody u formSeriesBody q F p F (pairT p F) N H W v w
    proj.andE₁ proj.andE₂ rows
  refine (return_extended_sum f g _ _ _ _ _ N Z ret).eqSymm.eqTrans ?_
  refine (jet_map_congr g N y ((jet_map_congr projectBody N (pairT p F) sum).eqTrans eq)).eqTrans ?_
  exact linear_resolution g p F I P T d Q b m E A B Λ _ r M W H y hp hi hF hP perm res lin lift

#print axioms returned_linear_table
#print axioms returned_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
