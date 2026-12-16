import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurFrameCount
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurBuckets

/-! # Count separated frames in a rectangular coordinate box

Test separation only for terms in the same coset with the same
lattice displacement. A frame may occur more than once. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag addr frame W V K : PTm 2} {N J L R z a h x v y D B i t l r : PTm n}

variable {C F : PTm 2} {e c u δ radix j : PTm n}

def near (C : PTm 2) (c e δ i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift e) ⟶
    lt (inst2 C (var 0) (pairT (Syn.shift i) (Syn.shift c)))
      (inst2 C (var 0) (pairT (Syn.shift j) (Syn.shift c))+Syn.shift δ))

def separatesAt (tag addr F C : PTm 2) (N z a u c e δ i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 tag (var 0) (Syn.shift z) ≐ inst2 tag (Syn.shift i) (Syn.shift z) ⟶
    inst2 addr (var 0) (Syn.shift a) ≐ inst2 addr (Syn.shift i) (Syn.shift a) ⟶
    near C (Syn.shift c) (Syn.shift e) (Syn.shift δ) (var 0) (Syn.shift i) ⟶
    near C (Syn.shift c) (Syn.shift e) (Syn.shift δ) (Syn.shift i) (var 0) ⟶
    inst2 F (var 0) (Syn.shift u) ≐ inst2 F (Syn.shift i) (Syn.shift u))

def separates (tag addr F C : PTm 2) (N z a u c e δ : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ separatesAt tag addr F C
    (Syn.shift N) (Syn.shift z) (Syn.shift a) (Syn.shift u) (Syn.shift c)
    (Syn.shift e) (Syn.shift δ) (var 0))

ipra_subst near [Syn.subst_shift,Syn.shift_subst]
ipra_subst separatesAt [Syn.subst_shift,Syn.shift_subst,subst_near]
ipra_subst separates [Syn.subst_shift,Syn.shift_subst,subst_separatesAt]

theorem separate (s : Γ ⊢[PRAAx] separates tag addr F C N z a u c e δ)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ht : Γ ⊢[PRAAx] inst2 tag j z ≐ inst2 tag i z)
    (ha : Γ ⊢[PRAAx] inst2 addr j a ≐ inst2 addr i a)
    (p : Γ ⊢[PRAAx] near C c e δ j i) (q : Γ ⊢[PRAAx] near C c e δ i j) :
    Γ ⊢[PRAAx] inst2 F j u ≐ inst2 F i u := by
  have row : Γ ⊢[PRAAx] separatesAt tag addr F C N z a u c e δ i := by
    ipra_elim s at i with [hi] using [separates,subst_separatesAt]
  ipra_elim row at j with [hj,ht,ha,p,q] using [separatesAt,subst_near,subst_inst2]

theorem frame_refines (hd : Γ ⊢[PRAAx] le one δ) (box : Γ ⊢[PRAAx] inside C N c e radix δ)
    (s : Γ ⊢[PRAAx] separates tag addr F C N z a u c e δ) :
    Γ ⊢[PRAAx] refines tag addr (frameCode C) F N z a (data c e radix δ) u := by
  unfold refines
  ipra_enter [hi] with [hd,box,s] using [subst_inside,subst_separates,subst_refinesAt,subst_data]
  unfold refinesAt
  ipra_enter [hj,ht,ha,hf] with [hd,box,s,hi] using [subst_inside,subst_separates,subst_inst2,subst_data]
  exact separate s hi hj ht ha (frame_close_all hd box hj hi hf) (frame_close_all hd box hi hj hf.eqSymm)

theorem cells (J L : PTm n) (hd : Γ ⊢[PRAAx] le one δ) (box : Γ ⊢[PRAAx] inside C N c e radix δ)
    (s : Γ ⊢[PRAAx] separates tag addr F C N z a u c e δ)
    (p : Γ ⊢[PRAAx] shares tag addr F W V K N z a u x v y D B) :
    Γ ⊢[PRAAx] bounded tag addr W K N J L z a x y D (pw radix e*B) :=
  frame_count J L (frame_covers hd box) (frame_refines hd box s) p

#print axioms cells

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
