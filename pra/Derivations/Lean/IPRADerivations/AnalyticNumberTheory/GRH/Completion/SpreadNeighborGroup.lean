import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLattice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMatched

/-! Finite class and group tables for integral isometries.

The hypothesis separates any two ambient representatives and lists
the automorphisms of each one. It refers to arbitrary products of
square rational matrices so that the table stores a canonical code
of each product. The index of a transition is computed by bounded
search, with no index supplied by the marked charts themselves. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGroup

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadNeighborAtlas (Atlas count subst_count owner subst_owner)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborLattice (isometry subst_isometry)
open SpreadNeighborAnchor (search subst_search test test_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def occurs (S : PTm 2) (B x X : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift B) ⋏ inst2 S (var 0) (Syn.shift x) ≐ Syn.shift X)

def classifies (U : Matrices) (A : Atlas) (T : PTm 2) (M N x s t X Y : PTm n) :=
  lt s (count A x) ⟶ lt t (count A x) ⟶ isometry T M N (pairT s x) (pairT t x) X Y ⟶
    (t ≐ s) ⋏ occurs U.symmetry (inst2 A.ambientOrder t x) (pairT t x) X

def products (U : Matrices) (A : Atlas) (T : PTm 2) (M N x s t P : PTm n) :=
  Fm.all (classifies U A T (Syn.shift M) (Syn.shift N) (Syn.shift x)
    (Syn.shift s) (Syn.shift t) (rightMap (fstT (Syn.shift P)) (sndT (Syn.shift P))
      (Syn.shift N) (Syn.shift N) (Syn.shift N)) (var 0))

def complete (U : Matrices) (A : Atlas) (T : PTm 2) (M N x : PTm n) :=
  Fm.all (Fm.all (products U A T (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift N))
    (Syn.shift (Syn.shift x)) (fstT (Syn.shift (var 0))) (sndT (Syn.shift (var 0))) (var 0)))

ipra_subst occurs [Syn.subst_shift,Syn.shift_subst]
ipra_subst classifies [subst_isometry,subst_count,subst_occurs]
ipra_subst products [Syn.subst_shift,Syn.shift_subst,subst_classifies,subst_rightMap]
ipra_subst complete [Syn.subst_shift,Syn.shift_subst,subst_products]

theorem lookup {S : PTm 2} {B x X : PTm n} (h : Γ ⊢[PRAAx] occurs S B x X) :
    Γ ⊢[PRAAx] lt (search S B x X) B ⋏ inst2 S (search S B x X) x ≐ X := by
  ipra_obtain ⟨hd,e⟩ := h using [subst_search]
  have zeroTest := ((test_at (Γ := _) S _ _ _).eqTrans
    (congrMonus (.eqRefl one) (eqb_of_eq e))).eqTrans (monus_self _)
  have s := Search.search_found (f := test S) zeroTest hd
  exact .andI s.andE₁ (Common.eq_of_eqb_compl_zero ((test_at S _ _ _).eqSymm.eqTrans s.andE₂.andE₁))

variable {U : Matrices} {A : Atlas} {T : PTm 2} {M N x s t K F Y : PTm n}

theorem at_product (h : Γ ⊢[PRAAx] complete U A T M N x) (s t K F Y : PTm n) :
    Γ ⊢[PRAAx] classifies U A T M N x s t (rightMap K F N N N) Y := by
  have r : Γ ⊢[PRAAx] products U A T M N x (fstT (pairT s t)) (sndT (pairT s t)) (pairT K F) := by
    ipra_elims h at [pairT s t, pairT K F] using [complete,subst_products]
  ipra_rw [fst_pair,snd_pair] at r using [subst_products]
  have v : Γ ⊢[PRAAx] classifies U A T M N x s t
      (rightMap (fstT (pairT K F)) (sndT (pairT K F)) N N N) Y := by
    ipra_elim r at Y using [products,subst_classifies,subst_rightMap]
  ipra_rw [fst_pair,snd_pair] at v using [subst_classifies,subst_rightMap]
  exact v

theorem locate (h : Γ ⊢[PRAAx] complete U A T M N x)
    (hs : Γ ⊢[PRAAx] lt s (count A x)) (ht : Γ ⊢[PRAAx] lt t (count A x))
    (e : Γ ⊢[PRAAx] isometry T M N (pairT s x) (pairT t x) (rightMap K F N N N) Y) :
    let X := rightMap K F N N N
    let g := search U.symmetry (inst2 A.ambientOrder t x) (pairT t x) X
    Γ ⊢[PRAAx] (t ≐ s) ⋏ lt g (inst2 A.ambientOrder s x) ⋏ inst2 U.symmetry g (pairT t x) ≐ X := by
  have a := (((at_product h s t K F Y).impE hs).impE ht).impE e
  have r := lookup a.andE₂
  exact .andI a.andE₁ (.andI (lt_congr (.eqRefl _) (congrInst2 _ a.andE₁ (.eqRefl _)) r.andE₁) r.andE₂)

#print axioms locate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGroup
