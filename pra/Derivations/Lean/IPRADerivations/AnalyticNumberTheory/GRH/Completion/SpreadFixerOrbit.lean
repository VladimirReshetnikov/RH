import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveInteger
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadFixerGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerTranslation

/-! Apply the positive-type restriction to residue orbits. The
masked coefficient is a product with the fixer indicator. The
residue labels still use the original translation program. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerOrbit

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadTranslatedUnitary (action recorded subst_action subst_recorded)
open SpreadPositiveWeight (coefficient)
open SpreadPositiveVector (columns)
open SpreadPositiveGram (tensor dot subst_dot)
open SpreadFixerGram (basis cosets masked subst_cosets)
open SpreadFixerTranslation (extend extend_at relabel)
open SpreadPositiveOrbit (size orbit row compatible subst_row subst_compatible)
open SpreadResidueOrbit (certified atRow subst_atRow subst_relation)
open SpreadResidueCount (restrict)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def values (C : Coordinates) (c : PTm 2) := tensor (columns C) (basis c)

def data (L d y u : PTm n) :=
  SpreadFixerGram.payload (size L) (SpreadPositiveVector.payload L d (pairT zero y)) u

def weight (C : Coordinates) (f : PTm 2) := restrict (coefficient C) f

def program (C : Coordinates) (T : PTm 3) (p inv U f c : PTm 2) (G L d y R u J : PTm n) :=
  recorded C T G L d y R ⋏ action T p inv U G L d y ⋏
    le one L ⋏ le one d ⋏ le one J ⋏ cosets p f c G J y u

ipra_subst data
ipra_subst program

theorem read (C : Coordinates) (T : PTm 3) (p inv U f c : PTm 2) (G L d y R u J g h : PTm n)
    (a : Γ ⊢[PRAAx] program C T p inv U f c G L d y R u J)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] ZT.eq (dot (values C c) (values C c) (J*size L) g h (data L d y u) (data L d y u))
      (ZT.ofNat (inst2 (weight C f) (inst2 (extend p) h (pairT g (pairT y u))) (pairT y u))) := by
  unfold program at a
  ipra_rcases a as ⟨panel,act,hL,hd,_hJ,cos⟩
  have hs : Γ ⊢[PRAAx] le one (size L) := by unfold size; ipra_le! with [hL]
  ipra_rw [extend_at p] using [ZT.subst_eq,ZT.subst_ofNat,subst_dot,subst_data,SpreadPositiveOrbit.subst_size]
  exact masked (columns C) (coefficient C) p f c _ _ _ _ _ _ _ _ hs cos hg hh
    (SpreadPositiveInteger.gram C T p inv U G L d y R g h panel act hL hd hg hh)

private theorem live (p D X Y : PTm 2) (G N q y z g h : PTm n)
    (b : Γ ⊢[PRAAx] row p D X Y G N q y z g) (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] compatible D X Y N q z g h (inst2 p h (pairT g y)) := by
  ipra_elim b at h with [hh] using [row,subst_compatible]

theorem certificate (C : Coordinates) (T : PTm 3) (p inv U f c D X Y : PTm 2)
    (G L d y R u J N q z : PTm n)
    (a : Γ ⊢[PRAAx] program C T p inv U f c G L d y R u J)
    (o : Γ ⊢[PRAAx] orbit p D X Y G N q y z) :
    Γ ⊢[PRAAx] certified (values C c) (extend p) (weight C f) D X Y G N q (J*size L)
      (data L d y u) (pairT y u) z := by
  have e := relabel p D X Y _ _ _ _ _ u o
  unfold certified
  ipra_enter [hg] with [a] using [subst_atRow,subst_data,SpreadPositiveOrbit.subst_size,subst_program]
  have b := e.allOpen.wk.impE hg
  unfold atRow
  ipra_enter [hh] with [a,hg,b] using
    [subst_relation,subst_data,SpreadPositiveOrbit.subst_size,subst_program,subst_row]
  exact .andI (read C T p inv U f c _ _ _ _ _ _ _ _ _ a hg hh)
    (live _ _ _ _ _ _ _ _ _ _ _ b hh)

#print axioms certificate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerOrbit
