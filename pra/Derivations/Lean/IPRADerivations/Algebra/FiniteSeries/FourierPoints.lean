import IPRADerivations.Algebra.FiniteSeries.SeparatedPowers
import IPRADerivations.Foundations.OppositeResidues

/-! # One root and distinct residue labels give all character points -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.Foundations.OppositeResidues

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def distinctResidue (m t K j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶ neg (Syn.shift j ≐ var 0) ⟶
    neg (rem (entry (Syn.shift K) (Syn.shift j)) (Syn.shift m) ≐
      rem (entry (Syn.shift K) (var 0)) (Syn.shift m)))
omit [Coefficients] in
ipra_subst distinctResidue [neg,rem,subst_entry,Syn.subst_shift,Syn.shift_subst]

def distinctResidues (m t K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    distinctResidue (Syn.shift m) (Syn.shift t) (Syn.shift K) (var 0))
omit [Coefficients] in
ipra_subst distinctResidues [subst_distinctResidue,Syn.subst_shift,Syn.shift_subst]

theorem fourier_point (p F R S Z m t K j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hm : Γ ⊢[PRAAx] le one m) (root : Γ ⊢[PRAAx] separatedPowers p F R S Z m)
    (hj : Γ ⊢[PRAAx] lt j t) (inj : Γ ⊢[PRAAx] distinctResidue m t K j) :
    Γ ⊢[PRAAx] characterPoint p F R S t m (pointTable p F R S t Z K)
      (pointTable p F R S t Z (oppositeTable m t K)) j := by
  unfold distinctResidue at inj
  refine .andI ?_ ?_
  · refine (point_product _ _ _ _ _ _ _ _ _ _ hp hF hR hj hj).eqTrans ?_
    refine (root_power_rem _ _ _ _ _ _ _ root.andE₁).eqTrans ?_
    exact (coeff_power_congr _ _ _ _ (.eqRefl _) (same_residue _ _ _ _ hm hj)).eqTrans
      (coeff_power_zero _ _ _ _ _)
  · ipra_enter [hv,ne] with [hp,hF,hR,hm,root,hj] using [pw,subst_separatedPowers]
    ipra_scope v sh Δ shifting [p,F,R,S,Z,m,t,K,j]
    have neq := other_residue _ _ _ _ _ hm hj ((inj.allOpen.wk2.impE hv).impE ne)
    have eq := point_product p' F' R' S' t' Z' K' (oppositeTable m' t' K') j' v hp hF hR hj hv
    ipra_rw [eq] using [subst_separatedRoot]
    exact separated_power _ _ _ _ _ _ _ hp hF hR hm root neq

theorem fourier_points (p F R S Z m t K : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hm : Γ ⊢[PRAAx] le one m) (root : Γ ⊢[PRAAx] separatedPowers p F R S Z m)
    (inj : Γ ⊢[PRAAx] distinctResidues m t K) :
    Γ ⊢[PRAAx] characterPoints p F R S t m (pointTable p F R S t Z K)
      (pointTable p F R S t Z (oppositeTable m t K)) := by
  unfold characterPoints
  unfold distinctResidues at inj
  ipra_enter [hj] with [hp,hF,hR,hm,root] using [pw,subst_separatedPowers,subst_pointTable,subst_oppositeTable]
  exact fourier_point _ _ _ _ _ _ _ _ _ hp hF hR hm root hj (inj.allOpen.wk.impE hj)

#print axioms fourier_point
#print axioms fourier_points

end LeanProofs.IPRA.Algebra.FiniteSeries
