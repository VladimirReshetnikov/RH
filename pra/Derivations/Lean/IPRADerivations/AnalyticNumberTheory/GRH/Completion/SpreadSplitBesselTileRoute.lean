import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTileUnit

/-! Read the class count and width from the free data of the
split-prime block action. The same two programs work at every
dimension and for every chosen address. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

def layout (C L w : PTm n) := pairT C (pairT L w)
def classCount (u : PTm n) := fstT (sndT (sndT u))
def classWidth (u : PTm n) := fstT (sndT (sndT (sndT u)))

ipra_subst layout
ipra_subst classCount
ipra_subst classWidth

def route (P : PTm 2) : PTm 2 :=
  inst2 P (quo (var 0) (classWidth (sndT (var 1)))) (var 1)

def translates (P M : PTm 2) : PTm 2 :=
  tiles P M (classCount (var 1)) (classWidth (var 1)) (pairT (var 0) (var 1))

theorem layout_at (p N s C L w : PTm n) :
    let u := blockData p N s (layout C L w)
    Γ ⊢[PRAAx] (classCount u ≐ C) ⋏ (classWidth u ≐ L) := by
  dsimp only [blockData,layout,classCount,classWidth]
  ipra_rw [snd_pair,snd_pair,fst_pair,snd_pair,fst_pair]
  exact .andI (.eqRefl _) (.eqRefl _)

theorem route_at (P : PTm 2) (j i u L : PTm n) (e : Γ ⊢[PRAAx] classWidth u ≐ L) :
    Γ ⊢[PRAAx] inst2 (route P) j (pairT i u) ≐ inst2 P (quo j L) (pairT i u) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT i u] (route P) ≐ _
  simp only [route,subst_inst2,quo,subst_ap2,subst_classWidth,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair,e] using [subst_classWidth]

theorem translates_at (P M : PTm 2) (i u C L : PTm n)
    (c : Γ ⊢[PRAAx] classCount u ≐ C) (l : Γ ⊢[PRAAx] classWidth u ≐ L) :
    Γ ⊢[PRAAx] inst2 (translates P M) i u ≐ tiles P M C L (pairT i u) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,u] (translates P M) ≐ _
  simp only [translates,subst_tiles,subst_classCount,subst_classWidth,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [c,l] using [subst_tiles]

#print axioms layout_at
#print axioms route_at
#print axioms translates_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
