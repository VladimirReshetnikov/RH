import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianMinorFamilyDimensions
import IPRADerivations.Core.PairedData

/-! # Separate profiles for a rectangular family of minors

At a given summand j and row i the left factors see only (j,x),
and the right factors see only (i,x). Their leading products can be
computed independently before forming any mixed minor. -/

set_option autoImplicit false
set_option maxHeartbeats 764000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open LeanProofs.IPRA.PairedSum (sndB right_data_at)
open GaussianRationalFiniteProduct (product_congr_bounded product_index_congr)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fromLeft (A : PTm 2) : PTm 2 :=
  inst2 A (var 0) (pairT (fstT (var 1)) (sndT (sndT (var 1))))

def profile (A N : PTm 2) (K : PTm 1) : PTm 2 :=
  leading A (sndB N) (inst1 K (var 1)) (pairT (var 0) (var 1))

theorem profile_at (A N : PTm 2) (K : PTm 1) (j x : PTm n) :
    inst2 (profile A N K) j x = leading A (sndB N) (inst1 K x) (pairT j x) := by
  simp only [inst2,profile,subst_leading,subst_inst1,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem left_at (A : PTm 2) (j i x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (fromLeft A) t (datum j i x) ≐ inst2 A t (pairT j x) := by
  ipra_eval! [fromLeft,datum,subst_inst2,subst_pairT]

private theorem det_congr {A B N M : PTm n}
    (rows : Γ ⊢[PRAAx] A ≐ B) (sizes : Γ ⊢[PRAAx] N ≐ M) :
    Γ ⊢[PRAAx] scalarDet A N ≐ scalarDet B M := by
  ipra_congr_app scalarDet [rows,sizes]

private theorem profile_of (F A N : PTm 2) (K : PTm 1) (j i r x : PTm n)
    (read : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (t : PTm m) (σ : Fin n → PTm m),
      Δ ⊢[PRAAx] inst2 F t (datum (Syn.subst σ j) (Syn.subst σ i) (Syn.subst σ x)) ≐
        inst2 A t (pairT (Syn.subst σ r) (Syn.subst σ x))) :
    Γ ⊢[PRAAx] leading F (shared N) (inst1 (count K) (datum j i x)) (datum j i x) ≐
      inst2 (profile A N K) r x := by
  rw [profile_at]
  refine (product_index_congr _ (count_at K j i x) (.eqRefl _)).eqTrans
    (product_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_ht]
  ipra_scope t sh Δ shifting [j,i,r,x]
  have rows : Δ ⊢[PRAAx] inst2 F t (datum j' i' x') ≐ inst2 A t (pairT r' x') :=
    read t (fun k => var k.succ)
  have sizes : Δ ⊢[PRAAx] inst2 (shared N) t (datum j' i' x') ≐ inst2 (sndB N) t (pairT r' x') :=
    (shared_at N j' i' x' t).eqTrans (right_data_at N r' x' t).eqSymm
  simp only [inst2,subst_scalarDet]
  exact det_congr rows sizes

theorem left_profile (A N : PTm 2) (K : PTm 1) (j i x : PTm n) :
    Γ ⊢[PRAAx] leading (fromLeft A) (shared N) (inst1 (count K) (datum j i x)) (datum j i x) ≐
      inst2 (profile A N K) j x := by
  refine profile_of _ _ _ _ _ _ _ _ ?_
  intro m Δ t σ
  exact left_at _ _ _ _ _

theorem right_profile (B N : PTm 2) (K : PTm 1) (j i x : PTm n) :
    Γ ⊢[PRAAx] leading (sndB B) (shared N) (inst1 (count K) (datum j i x)) (datum j i x) ≐
      inst2 (profile B N K) i x := by
  refine profile_of _ _ _ _ _ _ _ _ ?_
  intro m Δ t σ
  exact right_data_at B (Syn.subst σ j) (pairT (Syn.subst σ i) (Syn.subst σ x)) t

#print axioms profile_at
#print axioms left_at
#print axioms left_profile
#print axioms right_profile

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
