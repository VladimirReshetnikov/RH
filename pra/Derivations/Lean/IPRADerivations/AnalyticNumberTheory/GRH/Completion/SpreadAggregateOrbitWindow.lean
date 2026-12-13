import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitDeviation

/-! For each history, use the actual block at the requested translate to bound its projected mass. No action on the translate indices is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankRowBound (rank_le_rows)
open SpreadRealTrace (window_bound)
open SpreadAmbientPreimage (on_frame stack_orthogonal)
open SpreadProjectorGram (window)
open SpreadProjectionPairing (of_frame)
open SpreadTranslatedTable (subst_translate)
open SpreadTranslateStack (preimage)
open SpreadActionTests (scale subst_scale)
open SpreadGreedyStack (target domain score rankBody subst_target subst_domain)
open SpreadTranslatedArray (coordinates cost funded block)
open SpreadStackProjector (coefficients projection paid)
open SpreadPrefixOrbit (score_at shape_rank fixed_matrix numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (v d m y A h : PTm n)
  (tv : Γ ⊢[PRAAx] target y ≐ v) (td : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
  (tm : Γ ⊢[PRAAx] domain y ≐ m)
  (hv : Γ ⊢[PRAAx] le one v) (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m d)
  (hh : Γ ⊢[PRAAx] le one (h+h))

include tv td tm hv hm hd hh

theorem at_block (c g : PTm n)
    (hg : Γ ⊢[PRAAx] lt g (succ (fstT y)))
    (a : Γ ⊢[PRAAx] blocks T (succ (fstT y)) v d y A (h+h)) :
    let G := succ (fstT y)
    let D := inst2 (SpreadStackProjector.scale T) c y
    let B := cost T G v d y*cost T G v d y*(h+h)
    Γ ⊢[PRAAx] zle (ZT.ofNat (D*(A*B*inst2 (score T) g (pairT c y))))
      (window (coefficients T) (coordinates T) v (G*d) g d (pairT c y) + ZT.ofNat (D*(d*B))) := by
  intro G D B
  have pr := projection T c v m (G*d) y tv tm
  have tr := block T G v d y (.eqRefl _) tv td c g hg
  have pos := (paid T c v m (G*d) y tv tm hv).andE₁
  have hf := shape_rank T v d m y c g hd
  have cap : Γ ⊢[PRAAx] le (preimage T c g v m y) d :=
    le_congr hf.andE₂ (.eqRefl _) (rank_le_rows _ _ _)
  have e : Γ ⊢[PRAAx] error (SpreadTranslatedTable.translate T v d g y) v d A (h+h) := by
    ipra_elim a at g with [hg] using [blocks,subst_error,subst_translate]
  have low := lower_of_error (SpreadTranslatedTable.translate T v d g y) v d A h _ _ hh e cap hf
  ipra_rw [score_at T v m y c g tv tm]
  exact window_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pr tr hv pos (funded _ _ _ _ _)
    (stack_orthogonal _ _ _ _ _) (of_frame _ _ _ hf.andE₁ hf.andE₂)
    (fixed_matrix T v d m y c g hm hd) low

theorem windows (c : PTm n)
    (a : Γ ⊢[PRAAx] blocks T (succ (fstT y)) v d y A (h+h)) :
    Γ ⊢[PRAAx] SpreadProjectorGram.near (coefficients T) (coordinates T) (score T)
      v (succ (fstT y)) d A (scale T v d y (h+h)) (inst2 (SpreadStackProjector.scale T) c y)
      (pairT c y) := by
  unfold SpreadProjectorGram.near
  ipra_enter [hg] with [tv,td,tm,hv,hm,hd,hh,a] using [subst_target,subst_domain,subst_scale,subst_blocks]
  exact at_block T _ _ _ _ (Syn.shift A) (Syn.shift h) tv td tm hv hm hd hh (Syn.shift c) _ hg a

#print axioms at_block
#print axioms windows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit
