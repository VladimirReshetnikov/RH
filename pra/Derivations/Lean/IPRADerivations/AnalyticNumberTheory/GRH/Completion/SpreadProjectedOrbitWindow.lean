import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitLoss

/-! At each translate, apply the retained near-isometry to its own lifted preimage. The projection on target columns need not respect the translation law. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankRowBound (rank_le_rows)
open SpreadRealTrace (window_bound)
open SpreadAmbientPreimage (on_frame stack_orthogonal)
open SpreadProjectionPairing (of_frame)
open SpreadTranslateStack (preimage)
open SpreadActionTests (scale subst_scale)
open SpreadGreedyStack (target domain score subst_target subst_domain)
open SpreadTranslatedArray (coordinates funded block)
open SpreadStackProjector (coefficients projection paid)
open SpreadPrefixOrbit (score_at shape_rank fixed_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem windows (T : PTm 3) (v d m y A H c : PTm n)
    (tv : Γ ⊢[PRAAx] target y ≐ v) (td : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (tm : Γ ⊢[PRAAx] domain y ≐ m)
    (hv : Γ ⊢[PRAAx] le one v) (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m d)
    (a : Γ ⊢[PRAAx] near T (succ (fstT y)) v d y A H) :
    Γ ⊢[PRAAx] SpreadProjectorGram.near (coefficients T) (coordinates T) (score T)
      v (succ (fstT y)) d A (scale T v d y H) (inst2 (SpreadStackProjector.scale T) c y)
      (pairT c y) := by
  unfold SpreadProjectorGram.near
  ipra_enter [hg] with [tv,td,tm,hv,hm,hd] using [subst_target,subst_domain,subst_scale]
  ipra_scope g sh Δ shifting [v,d,m,y,c]
  let G := succ (fstT y')
  have pr := projection T c' v' m' (G*d') y' tv tm
  have tr := block T G v' d' y' (.eqRefl _) tv td c' g hg
  have pos := (paid T c' v' m' (G*d') y' tv tm hv).andE₁
  have hf := shape_rank T v' d' m' y' c' g hd
  have cap : Δ ⊢[PRAAx] le (preimage T c' g v' m' y') d' :=
    le_congr hf.andE₂ (.eqRefl _) (rank_le_rows _ _ _)
  have gate : Δ ⊢[PRAAx] lt g (Syn.shift (succ (fstT y))) := by
    simp only [Syn.shift,PTm.subst_succ,subst_fstT]
    exact hg
  have low := on_frame _ _ _ _ _ _ (a.allOpen.wk.impE gate) cap hf
  ipra_rw [score_at T v' m' y' c' g tv tm]
  exact window_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pr tr hv pos (funded _ _ _ _ _)
    (stack_orthogonal _ _ _ _ _) (of_frame _ _ _ hf.andE₁ hf.andE₂)
    (fixed_matrix T v' d' m' y' c' g hm hd) low

#print axioms windows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
