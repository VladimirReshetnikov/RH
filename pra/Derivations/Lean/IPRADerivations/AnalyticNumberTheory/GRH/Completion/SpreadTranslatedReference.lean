import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyStack

/-! The common reference table uses the identity translate and the
empty history. A squared-norm comparison of actual Gaussian products
supplies the corresponding integer covariance inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open RationalArgmin (rationalLE subst_rationalLE)
open SpreadGramEntries (Coordinates)
open SpreadGramCovariance (compare data normBody subst_data)
open SpreadGreedyStack (target subst_target)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translate (T : PTm 3) (L d g y : PTm n) := table T L d (pairT g y)

ipra_subst translate

def panel (X : Coordinates) (T : PTm 3) (G L d x y R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    clears X (translate T (Syn.shift L) (Syn.shift d) (var 0) (Syn.shift y))
      (Syn.shift L) (Syn.shift d) (var 0) (Syn.shift x) (Syn.shift R))

ipra_subst panel [Syn.subst_shift,Syn.shift_subst]

theorem panel_at (X : Coordinates) (T : PTm 3) (G L d x y R g : PTm n)
    (h : Γ ⊢[PRAAx] panel X T G L d x y R) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] clears X (translate T L d g y) L d g x R := by
  ipra_elim h at g with [hg] using [panel,subst_translate,subst_clears]

def correlation (T : PTm 3) (L d g i h j y : PTm n) :=
  qnormSq (productAt (translate T L d g y) (translate T L d h y) L d i j)

def dominated (T : PTm 3) (p : PTm 2) (L d g i h j y : PTm n) :=
  rationalLE (correlation T L d g i h j y)
    (correlation T L d zero i (inst2 p h (pairT g y)) j y)

ipra_subst correlation
ipra_subst dominated

def reference (X : Coordinates) : PTm 2 :=
  let y := var 1
  inst2 (normBody X) (var 0) (data (succ (fstT y)) (fstT (sndT y)) (target y) (pairT zero y))

theorem reference_at (X : Coordinates) (G L d i h j y : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hL : Γ ⊢[PRAAx] target y ≐ L)
    (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) :
    Γ ⊢[PRAAx] inst2 (reference X) (i*(G*d)+(h*d+j)) y ≐
      inst2 (normBody X) (index G d zero i h j) (data G d L (pairT zero y)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i*(G*d)+(h*d+j),y] (reference X) ≐ _
  simp only [reference,subst_inst2,subst_data,subst_target,subst_fstT,subst_sndT,subst_pairT,
    PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold index
  ipra_rw [zero_mul,zero_add,hG,hL,hd] using [subst_data]

theorem one_cell (X : Coordinates) (T : PTm 3) (p : PTm 2) (G L d g i h j x y R : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hL : Γ ⊢[PRAAx] target y ≐ L)
    (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hR : Γ ⊢[PRAAx] le one R)
    (now : Γ ⊢[PRAAx] panel X T G L d x y R)
    (ref : Γ ⊢[PRAAx] panel X T G L d (pairT zero y) y R)
    (hg : Γ ⊢[PRAAx] lt g G) (hi : Γ ⊢[PRAAx] lt i d)
    (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j d)
    (hp : Γ ⊢[PRAAx] lt (inst2 p h (pairT g y)) G)
    (e : Γ ⊢[PRAAx] dominated T p L d g i h j y) :
    Γ ⊢[PRAAx] compare X (reference X) p g i h j G d L x y := by
  have h0 : Γ ⊢[PRAAx] lt zero G := le_trans (Common.one_le_succ g) hg
  exact le_congr (.eqRefl _) (reference_at X G L d i _ j y hG hL hd).eqSymm
    (compare_norm X _ _ _ _ L G d g h zero _ x (pairT zero y) R i j
      (panel_at _ _ _ _ _ _ _ _ _ now hg) (panel_at _ _ _ _ _ _ _ _ _ now hh)
      (panel_at _ _ _ _ _ _ _ _ _ ref h0) (panel_at _ _ _ _ _ _ _ _ _ ref hp)
      hR hi hj hh hp e)

#print axioms one_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedTable
