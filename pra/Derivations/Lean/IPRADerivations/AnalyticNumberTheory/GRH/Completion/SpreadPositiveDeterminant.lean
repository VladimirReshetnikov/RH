import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveOrbit

/-! Weighted singular-matrix estimate for the Gaussian panel.
The upper bound uses the exact reference moment, in the order
used by the existing moment payment. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveOrbit

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadPositiveVector (columns payload subst_payload)
open SpreadPositiveWeight (coefficient)
open SpreadTranslatedTable (reference)
open SpreadTranslatedUnitary (action recorded subst_action subst_recorded)
open SpreadResidueOrbit (mass)
open SpreadResidueAxes (query off subst_off)
open SpreadResidueMean (array)
open SpreadResidueCount (regular total)
open SpreadResidueSingular (rank_drop)
open SpreadResidueDeterminant (line tests subst_line)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def away (C : Coordinates) (p D X Y : PTm 2) (G N q y z H b v : PTm n) :=
  neg (zero ≐ b) ⟶ neg (zero ≐ v) ⟶
    orbit p D X Y G N q y (query b v z) ⋏
    le (mass (coefficient C) X G y (query b v z)) H ⋏
    le (mass (coefficient C) Y G y (query b v z)) H

def slice (C : Coordinates) (p D X Y K : PTm 2) (G M N q y z H b : PTm n) : Fm PTm n :=
  regular (array D X Y) K G M q (pairT b z) ⋏
    .all (lt (var 0) (Syn.shift M) ⟶ away C p D X Y (Syn.shift G)
      (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift z) (Syn.shift H) (Syn.shift b) (var 0))

def residue (C : Coordinates) (p D X Y K : PTm 2) (G M N q y z H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ slice C p D X Y K
    (Syn.shift G) (Syn.shift M) (Syn.shift N) (Syn.shift q) (Syn.shift y)
    (Syn.shift z) (Syn.shift H) (var 0))

ipra_subst away
ipra_subst slice [Syn.subst_shift,Syn.shift_subst]
ipra_subst residue [Syn.subst_shift,Syn.shift_subst]

variable (C : Coordinates) (T : PTm 3) (p inv U D X Y K : PTm 2)
  (G L d y R M N q z H : PTm n)
  (r : Γ ⊢[PRAAx] recorded C T G L d y R)
  (a : Γ ⊢[PRAAx] action T p inv U G L d y)
  (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le one d)

include r a hL hd

theorem slice_at (b : PTm n) (e : Γ ⊢[PRAAx] slice C p D X Y K G M N q y z H b) :
    Γ ⊢[PRAAx] line (columns C) p (coefficient C) D X Y K G M N q (size L)
      (payload L d (pairT zero y)) y z H b := by
  refine .andI e.andE₁ ?_
  ipra_enter [hv] with [r,a,hL,hd] using
    [subst_off,subst_size,subst_payload,subst_recorded,subst_action]
  refine .impI (.impI ?_)
  have f := e.andE₂.allOpen.wk.impE hv
  have h := (f.wk.wk.impE Prf.hyp0.wk).impE Prf.hyp0
  exact .andI (certify C T p inv U D X Y _ _ _ _ _ _ _ _ r.wk.wk a.wk.wk hL.wk.wk hd.wk.wk h.andE₁)
    h.andE₂

theorem verified (e : Γ ⊢[PRAAx] residue C p D X Y K G M N q y z H) :
    Γ ⊢[PRAAx] tests (columns C) p (coefficient C) D X Y K G M N q (size L)
      (payload L d (pairT zero y)) y z H := by
  unfold tests
  ipra_enter [hb] with [r,a,hL,hd] using
    [subst_line,subst_size,subst_payload,subst_recorded,subst_action]
  exact slice_at C T p inv U D X Y K _ _ _ _ _ _ _ _ _ _ r a hL hd _ (e.allOpen.wk.impE hb)

theorem singular_mass (bad : PTm 2) (B : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le two q)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le N (B*B))
    (e : Γ ⊢[PRAAx] residue C p D X Y K G M N q y z H)
    (drop : Γ ⊢[PRAAx] rank_drop K bad G M q z) :
    Γ ⊢[PRAAx] le (q*total (coefficient C) bad G y z)
      (two*ap2 (sumF (reference C)) (d*(G*d)) y + M*(B*H)) := by
  have hG := le_congr (.eqRefl _) r.andE₁ (Common.one_le_succ _)
  have hS : Γ ⊢[PRAAx] le one (size L) := by unfold size; ipra_le! with [hL]
  have t := SpreadPositiveWeight.total C G d y r.andE₁ r.andE₂.andE₂.andE₁
  refine le_congr (.eqRefl _) (congrAdd (congrMul (.eqRefl _) t) (.eqRefl _)) ?_
  exact SpreadResidueDeterminant.singular_mass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hG hM hq hS hB hN (SpreadPositiveInteger.permutations _ _ _ _ _ _ _ _ a)
    (verified C T p inv U D X Y K _ _ _ _ _ _ _ _ _ _ r a hL hd e) drop

#print axioms singular_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveOrbit
