import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCatalogImage

/-! A sufficient test for the marked maps, using one ordinary list check outside the mark binder, at each adjacent rank. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborIntegral (integral)
open SpreadNeighborTraceReduction (level)
open SpreadNeighborRankWeights.Program (kept)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (tB eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection (nB)
variable (Y : Family) (X W : PTm 1) (J : Program) (H : PTm 2)

open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborAtlas (owner live bound)
variable (T₀ : Tables) (W₀ : Matrices)

variable (seed : PTm 1) (F G : PTm 2) (E : PTm 1)

def columnMaps (i x : PTm n) :=
  let B := equipped Y (level X) J seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := B.connect.install.finalTables
  Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
    B.markedMap T.matrices F G E (var 0) (Syn.shift z) (Syn.shift y) ⋏
    columns Y T (B.chosenMaps F G E) (Syn.shift i) (var 0) (Syn.shift x))

theorem maps_of_lists (i x : PTm n) (e : Y.split = schedule X (wide Y W))
    (old : Γ ⊢[PRAAx] listReady Y X W (equipped Y (level X) J seed) H (pairT i x))
    (new : Γ ⊢[PRAAx] listReady Y X W (equipped Y (level X) J seed) H (pairT (succ i) x))
    (h : Γ ⊢[PRAAx] columnMaps Y X J seed F G E i x) :
    Γ ⊢[PRAAx] reducedMaps Y (level X) J H seed F G E i x := by
  ipra_enter [hb,hl] with [old,new] using [subst_listReady,
    SpreadNeighborAtlas.subst_bound,SpreadNeighborAtlas.subst_live]
  have g := h.allOpen
  simp only [Syn.shift,subst_pairT,PTm.subst_succ] at g
  have u := (g.wk.wk.impE hb).impE hl
  exact .andI u.andE₁ (from_lists Y X W _ H _ _ _ _ _ e old new u.andE₂)

#print axioms maps_of_lists

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
