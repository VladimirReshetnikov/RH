import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectAtom

/-! Passing from an auxiliary truncated algebra to a smaller width.
The two projections of a coupling atom retain the same occurrences and
reduce its coefficient to the same initial segment. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shrink_hom (p F I : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le I F) :
    Γ ⊢[PRAAx] coeffHom projectBody p F zero zero p I zero zero (pairT p I) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  exact projection_hom _ _ _ _ _ _ _ hp.andE₁ hp.andE₁ (dvd_self' (Common.pos_of_one_le pos))
    hi hF (pw_one_le pos F) (MonicProjection.low_zero_word _ _ _ pos)

theorem shrink_scalar (p F I V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] le I F) :
    Γ ⊢[PRAAx] scalarVector p I one (scalarVector p F one V) ≐ scalarVector p I one V := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hp,hF] using [subst_scalarVector,subst_entry]
  refine (project_at _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hj).eqSymm)
  exact rem_eq_of_eq_rem (Common.pos_of_one_le hp) (project_at _ _ _ _ (lt_of_lt_of_le hj hF))

theorem projected_atom_list (p d Q b m T B e j F V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] projectedAtom p d Q b m T e j F V ≐
      degreeList d (volume Q b m) p F (poweredGammaWords p d Q b m T e j)
        (scalarVector p F one V) (couplingDegree p e j) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  exact (coupling_atom_power p d Q b m T B e j p F zero zero _ hp perm hp.andE₁ hF
    (pw_one_le pos F)).eqSymm.eqTrans (degree_list_atom _ _ _ _ _ _ _ _ _ _ _ _ hp perm pos)

theorem shrink_atom (p d Q b m T B e j F I V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (perm : Γ ⊢[PRAAx] siteMap T B Q) (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le I F) :
    Γ ⊢[PRAAx] projectJet p I (wordLength d (volume Q b m)) (projectedAtom p d Q b m T e j F V) ≐
      projectedAtom p d Q b m T e j I V := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have hom := shrink_hom p F I hp hi hF
  refine (jet_map_congr projectBody _ _ (projected_atom_list _ _ _ _ _ _ _ _ _ _ _ hp perm
    (le_trans hi hF))).eqTrans ?_
  refine (project_degree_list _ _ _ _ _ _ _ _ _ _ _ pos pos (dvd_self' (Common.pos_of_one_le pos))
    hF hom).eqTrans ?_
  ipra_rw [shrink_scalar _ _ _ _ pos hF] using [subst_degreeList]
  exact (projected_atom_list _ _ _ _ _ _ _ _ _ _ _ hp perm hi).eqSymm

#print axioms shrink_hom
#print axioms shrink_scalar
#print axioms projected_atom_list
#print axioms shrink_atom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
