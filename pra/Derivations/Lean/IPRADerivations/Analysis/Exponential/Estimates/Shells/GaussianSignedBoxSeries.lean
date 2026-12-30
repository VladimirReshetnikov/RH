import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianEnergyInverse
import IPRADerivations.Combinatorics.SignedBoxShell

/-! # Signed Gaussian series indexed by the boundary of a box

The address program sees the ordinal within the shell, the radius and a
fixed parameter. A support program selects the nonzero terms. The shell counter supplies the growth bound for rank
2H, independently of the dimension K of the measured vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianSignedBoxSeries

open_ipra

open LeanProofs.IPRA.Combinatorics.SignedBoxShell (size size_le subst_size)
open GaussianEnergyShell (threshold subst_threshold vector subst_vector)
open GaussianOrderedTimeShell (rank)
open GaussianSignedShell (data invertible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def base (H K p B : PTm n) :=
  pairT (threshold (two*H) B) (pairT (two*H) (pairT H (pairT K p)))

def len (E : PTm 3) : PTm 2 :=
  let q := sndT (sndT (var 1))
  size E (fstT q) (var 0) (sndT (sndT q))
def width : PTm 2 := fstT (sndT (sndT (sndT (sndT (var 1)))))
def address (a : PTm 3) : PTm 2 :=
  inst3 a (var 0) (fstT (var 1)) (sndT (sndT (sndT (sndT (sndT (var 1))))))

def nameF (E : PTm 3) (S : PTm 3) (f : PR 2) (u : PTm 2) (a : PTm 3) :=
  GaussianEnergyShell.nameF S f u (len E) width (address a)

def entries (E : PTm 3) (f : PR 2) (u : PTm 2) (a : PTm 3) (r H K p B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (size E H r p)) ⟶ vector f u (Syn.shift K)
    (inst3 a (var 0) (Syn.shift r) (Syn.shift p)) (Syn.shift r)
    (Syn.shift (base H K p B)) (Syn.shift B))

def family (E : PTm 3) (f : PR 2) (u : PTm 2) (a : PTm 3) (H K p B : PTm n) : Fm PTm n :=
  .all (entries E f u a (var 0) (Syn.shift H) (Syn.shift K) (Syn.shift p) (Syn.shift B))

ipra_subst base [subst_threshold,two]
ipra_subst entries [Syn.subst_up_shift,subst_size,subst_base,subst_vector,subst_inst3]
ipra_subst family [Syn.shift_subst,Syn.subst_shift,subst_entries]

theorem rank_at (H K p B : PTm n) :
    Γ ⊢[PRAAx] rank (base H K p B) ≐ two*H := by
  unfold rank
  ipra_pair_simp using [base]

theorem cutoff (H K p B : PTm n) :
    Γ ⊢[PRAAx] le (threshold (rank (base H K p B)) B) (fstT (base H K p B)) := by
  ipra_rw [rank_at] using [subst_threshold]
  exact le_congr (.eqRefl _) (fst_pair (threshold (two*H) B) (pairT (two*H) (pairT H (pairT K p)))).eqSymm (le_refl _)

theorem len_at (E : PTm 3) (r H K p B : PTm n) :
    Γ ⊢[PRAAx] inst2 (len E) r (base H K p B) ≐ size E H r p := by
  ipra_eval [len,base,subst_size]

theorem width_at (i r H K p B : PTm n) :
    Γ ⊢[PRAAx] inst2 width i (pairT r (base H K p B)) ≐ K := by
  ipra_eval [width,base]

theorem address_at (a : PTm 3) (i r H K p B : PTm n) :
    Γ ⊢[PRAAx] inst2 (address a) i (pairT r (base H K p B)) ≐ inst3 a i r p := by
  ipra_eval! [address,base,subst_inst3]

theorem row (E : PTm 3) (f : PR 2) (u : PTm 2) (a : PTm 3) (r H K p B : PTm n)
    (h : Γ ⊢[PRAAx] entries E f u a r H K p B) :
    Γ ⊢[PRAAx] GaussianEnergyShell.row f u (len E) width (address a) r (base H K p B) B := by
  refine .andI ?_ (.impI ?_)
  · ipra_rw [len_at] using [GaussianEnergyShell.subst_vectors]
    ipra_enter [hi] using [subst_base,subst_size]
    ipra_rw [width_at,address_at] using [subst_vector]
    have e := h.allOpen
    simp only [Syn.shift,subst_base,subst_size] at e
    exact e.wk.impE hi
  · ipra_rw [len_at,rank_at] using [pw,GaussianOrderedTimeShell.subst_rank,subst_size]
    exact size_le E H r p

theorem input (E : PTm 3) (f : PR 2) (u : PTm 2) (a : PTm 3) (H K p B : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] family E f u a H K p B) :
    Γ ⊢[PRAAx] GaussianEnergyShell.input f u (len E) width (address a) (base H K p B) B := by
  refine .andI hb (.andI (cutoff H K p B) ?_)
  ipra_enter using [subst_base]
  exact row E f u a _ _ _ _ _ h.allOpen

theorem inverse (E : PTm 3) (S : PTm 3) (f : PR 2) (u : PTm 2) (a : PTm 3) (H K p B : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] family E f u a H K p B) :
    Γ ⊢[PRAAx] invertible (nameF E S f u a) (data (base H K p B)) :=
  GaussianEnergyShell.inverse S f u (len E) width (address a) _ B (input E f u a H K p B hb h)

#print axioms cutoff
#print axioms row
#print axioms input
#print axioms inverse

end LeanProofs.IPRA.Analysis.GaussianSignedBoxSeries
