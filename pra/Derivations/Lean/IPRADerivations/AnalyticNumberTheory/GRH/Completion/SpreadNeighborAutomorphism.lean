import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGroup

/-! Install the actual finite automorphism lookup in an atlas. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAutomorphism

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same)
open SpreadNeighborAtlas
open SpreadNeighborRelative (relative)
open SpreadNeighborAnchor (search subst_search)
open SpreadNeighborGroup (complete locate)
open SpreadNeighborIsometries (Matrices identified)
open SpreadNeighborLattice (isometry)
open SpreadNeighborMatched (link)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def index (U : Matrices) (A : Atlas) (N d e x : PTm n) :=
  search U.symmetry (inst2 A.ambientOrder (owner e) x) (pairT (owner e) x)
    (rightMap (inst2 U.inverse e x) (inst2 U.map d x) N N N)

def install (U : Matrices) (A : Atlas) (size : PTm 1) : Atlas := { A with
  relative := index U A (inst1 size (sndT (var 1))) (var 0) (fstT (var 1)) (sndT (var 1)) }

ipra_subst index [subst_owner,subst_search,subst_rightMap]

theorem relative_at (U : Matrices) (A : Atlas) (size : PTm 1) (N d e x : PTm n)
    (hN : Γ ⊢[PRAAx] inst1 size x ≐ N) :
    Γ ⊢[PRAAx] relative (install U A size) d e x ≐ index U A N d e x := by
  simp only [relative,install,inst2,subst_index,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,subst_fstT,subst_sndT]
  ipra_rw* [fst_pair,snd_pair,hN] using [subst_index,subst_inst1]

private theorem matrix_equal {X Y : PTm n} (N : PTm n) (e : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] same X Y N N := by
  ipra_rw [e] using [SpreadMatrixTrace.subst_same]
  unfold same
  ipra_enter [hi]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj]
  exact .eqRefl _

theorem member {U : Matrices} {A : Atlas} {T : PTm 2} {size : PTm 1} {M N x d e : PTm n}
    {Y : PTm n} (hN : Γ ⊢[PRAAx] inst1 size x ≐ N)
    (h : Γ ⊢[PRAAx] complete U A T M N x)
    (hd : Γ ⊢[PRAAx] live A d x) (he : Γ ⊢[PRAAx] live A e x)
    (a : Γ ⊢[PRAAx] isometry T M N (pairT (owner d) x) (pairT (owner e) x)
      (rightMap (inst2 U.inverse e x) (inst2 U.map d x) N N N) Y) :
    Γ ⊢[PRAAx] link U (install U A size) N d e x := by
  have g := locate h hd.andE₁ he.andE₁ a
  have r := relative_at U A size N d e x hN
  refine .andI g.andE₁ (.andI (lt_congr r.eqSymm (.eqRefl _) g.andE₂.andE₁) ?_)
  exact matrix_equal N (g.andE₂.andE₂.eqSymm.eqTrans
    (congrInst2 U.symmetry r.eqSymm (.eqRefl _)))

#print axioms member

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAutomorphism
