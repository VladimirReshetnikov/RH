import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMinorUnion

/-! The non-open mass costs at most one part in b⁴ of the mass of
the maximizing fixer. This is the proper-fixer case, at a place
where both types of vector extension are available. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerClosed

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadPositiveWeight (coefficient)
open SpreadPositiveOrbit (size)
open SpreadMinorBudget (admissible subst_admissible field reserve dimensions charge)
open SpreadFixerTests (packet verified)
open SpreadFixerTranslation (extend permute)
open SpreadFixerChoice (mass subst_mass)
open SpreadFixerExtension (peak subst_peak)
open SpreadFixerOrbit (weight program subst_program)
open SpreadMinorUnion (paid covers)
open SpreadResidueSingular (rank_drop)
open SpreadResidueCount (total subst_total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minor (p f rank a e D X Y K bad : PTm 2) (I G q r y z i u l : PTm n) :=
  packet p f rank a e D X Y K I G (pw q l) (pw q r) q y z i (pairT l u) ⋏
    rank_drop K bad G (pw q l) q (pairT l u)

def family (p f rank a e D X Y K bad : PTm 2) (I G q m r y z i u : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ minor p f rank a e D X Y K bad
    (Syn.shift I) (Syn.shift G) (Syn.shift q) (Syn.shift r)
    (Syn.shift y) (Syn.shift z) (Syn.shift i) (Syn.shift u) (var 0))

ipra_subst minor
ipra_subst family [Syn.subst_shift,Syn.shift_subst]

variable (C : Coordinates) (T : PTm 3) (p inv U f c rank a e D X Y K bad : PTm 2)
  (I G L d y R z i J b k m r q u : PTm n)
  (prog : Γ ⊢[PRAAx] program C T p inv U f c G L d y R (pairT i z) J)
  (adm : Γ ⊢[PRAAx] admissible b q k m r)
  (sel : Γ ⊢[PRAAx] i ≐ peak (coefficient C) f rank I G b k y z)

include prog adm sel

theorem leading (l : PTm n) (hl : Γ ⊢[PRAAx] lt l m)
    (h : Γ ⊢[PRAAx] minor p f rank a e D X Y K bad I G q r y z i u l) :
    Γ ⊢[PRAAx] le (pw b (num 10)*total (weight C f) bad G (pairT y (pairT i z)) (pairT l u))
      (num 3*mass (coefficient C) f G y z i) := by
  have hG := le_congr (.eqRefl _) prog.andE₁.andE₁ (Common.one_le_succ _)
  have hJ := prog.andE₂.andE₂.andE₂.andE₂.andE₁
  have hL := prog.andE₂.andE₂.andE₁
  have hS : Γ ⊢[PRAAx] le one (size L) := by unfold size; ipra_le! with [hL]
  have hq := field _ _ _ _ _ adm
  have dim := dimensions _ _ _ _ _ _ adm hl
  have tr := permute p inv G y (pairT i z)
    (SpreadPositiveInteger.permutations _ _ _ _ _ _ _ _ prog.andE₂.andE₁)
  have t := verified C T p inv U f c rank a e D X Y K I G L d y R z i J b k _ _ _ _
    prog hq.andE₁ sel h.andE₁
  refine charge _ _ _ _ _ _ _ _ adm hl ?_
  exact SpreadResidueDeterminant.singular_mass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hG (pw_one_le (le_trans Common.one_le_two hq.andE₂) l) hq.andE₂
    (Common.one_le_mul _ _ hJ hS) dim.andE₁ dim.andE₂.andE₁ tr t h.andE₂

theorem bound (closed : PTm 2)
    (h : Γ ⊢[PRAAx] family p f rank a e D X Y K bad I G q m r y z i u)
    (cov : Γ ⊢[PRAAx] covers bad closed G m u) :
    Γ ⊢[PRAAx] le (pw b (num 4)*total (weight C f) closed G (pairT y (pairT i z)) u)
      (mass (coefficient C) f G y z i) := by
  refine SpreadMinorUnion.union _ _ _ _ _ _ _ _ _ _ _ _ adm cov ?_
  unfold paid
  ipra_enter [hl] with [prog,adm,sel] using
    [subst_total,subst_mass,subst_program,subst_admissible,subst_peak]
  exact leading C T p inv U f c rank a e D X Y K bad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    prog adm sel _ hl (h.allOpen.wk.impE hl)

#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerClosed
