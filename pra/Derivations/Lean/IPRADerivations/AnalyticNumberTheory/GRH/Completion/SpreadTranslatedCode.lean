import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedArray
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedCovariance

/-! A pair of integer coefficient programs for the entire raw
translate family. The programs ignore the history and read the
dimensions of the family from the original greedy datum. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedArray

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (represents_congr)
open GaussianRootAlgebra (equal_of_values subst_equal)
open ComplexLogarithmRemainder (re im code subst_code eval_re_code eval_im_code)
open FiniteGramEnergy (entry)
open SpreadGramEntries (Coordinates)
open SpreadGramCovariance (covariance)
open SpreadGreedyStack (target subst_target)
open SpreadTranslatedTable (panel clears row translate subst_translate reference invariance covariance_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sample (T : PTm 3) (i k x : PTm n) :=
  let y := sndT x
  scaled T (succ (fstT y)) (target y) (fstT (sndT y)) y i k

ipra_subst sample

def coordinates (T : PTm 3) : Coordinates :=
  let q := sample T (var 0) (var 1) (var 2)
  ⟨⟨(re q).pos,(re q).neg⟩,⟨(im q).pos,(im q).neg⟩⟩

private theorem fields (T : PTm 3) (i k x : PTm n) :
    entry (coordinates T).re i k x = re (sample T i k x) ∧
    entry (coordinates T).im i k x = im (sample T i k x) := by
  change ZT.subst ![i,k,x] (re (sample T (var 0) (var 1) (var 2))) = _ ∧
    ZT.subst ![i,k,x] (im (sample T (var 0) (var 1) (var 2))) = _
  simp [re,im,ZT.subst]

variable (T : PTm 3) (G L d y : PTm n)
  (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hL : Γ ⊢[PRAAx] target y ≐ L)
  (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)

include hG hL hd

theorem at_index (w g i j : PTm n) (hg : Γ ⊢[PRAAx] lt g G)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] GaussianRationalHorner.represents
      (GaussianPolynomialDeterminantTerms.cell (translate T L d g y) i j)
      (SpreadTranslatedTable.value (coordinates T) i (g*d+j) (pairT w y)) (cost T G L d y) := by
  unfold SpreadTranslatedTable.value
  rw [(fields T _ _ _).1,(fields T _ _ _).2]
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (read T G L d y g i j hg hi hj)
  have h : Γ ⊢[PRAAx] sample T i (g*d+j) (pairT w y) ≐ scaled T G L d y i (g*d+j) := by
    dsimp only [sample]
    ipra_rw [snd_pair w y,hG,hL,hd] using [subst_scaled,subst_target]
  ipra_rw [h] using [subst_equal,subst_code]
  apply equal_of_values <;> simp only [eval_re_code,eval_im_code]

theorem block (w g : PTm n) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] clears (coordinates T) (translate T L d g y) L d g (pairT w y) (cost T G L d y) := by
  unfold clears
  ipra_enter [hi] with [hG,hL,hd,hg] using [subst_translate,subst_target,subst_cost]
  unfold row
  ipra_enter [hj] with [hG,hL,hd,hg,hi] using [subst_translate,subst_target,subst_cost]
  exact at_index T _ _ _ _ hG hL hd (Syn.shift (Syn.shift w)) _ _ _ hg hi hj

theorem all_blocks (w : PTm n) :
    Γ ⊢[PRAAx] panel (coordinates T) T G L d (pairT w y) y (cost T G L d y) := by
  unfold panel
  ipra_enter [hg] with [hG,hL,hd] using [subst_target,subst_cost]
  exact block T _ _ _ _ hG hL hd (Syn.shift w) _ hg

theorem comparison (p inv : PTm 2) (w : PTm n) (e : Γ ⊢[PRAAx] invariance T p inv G L d y) :
    let X := coordinates T
    Γ ⊢[PRAAx] covariance X (reference X) p inv G d L (pairT w y) y :=
  covariance_at _ _ _ _ _ _ _ _ _ _ hG hL hd (funded T G L d y)
    (all_blocks T G L d y hG hL hd w) (all_blocks T G L d y hG hL hd zero) e

#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedArray
