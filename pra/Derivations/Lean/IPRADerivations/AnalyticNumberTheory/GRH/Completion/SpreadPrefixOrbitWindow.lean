import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPrefixOrbitProjection

/-! From one near-isometry at the identity, bound the projected mass of every actual prefix score. No hypothesis is imposed on the history. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalMetric (subst_qsub)
open GaussianPositiveRealArithmetic (subst_positive)
open SpreadMatrixTrace (post trace_eq)
open SpreadOrthogonalProjector (projector gram)
open SpreadGreedyStack (target domain score)
open SpreadTranslateStack (preimage)
open SpreadTranslatedTable (translate)
open SpreadTranslatedUnitary (action gram_at)
open SpreadRealTrace (lower window_bound)
open SpreadAmbientPreimage (first on_frame stack_orthogonal)
open SpreadTranslatedArray (coordinates cost block funded)
open SpreadStackProjector (coefficients scale tableAt projection paid)
open SpreadProjectorGram (window)
open SpreadProjectionPairing (of_frame)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (p inv U : PTm 2)
  (v d m y h g A H : PTm n)

theorem on_preimage (G : PTm n)
    (hd : Γ ⊢[PRAAx] le m d) (hg : Γ ⊢[PRAAx] lt g G)
    (act : Γ ⊢[PRAAx] action T p inv U G v d y)
    (iso : Γ ⊢[PRAAx] first T v d y A H) :
    let k := preimage T h g v m y
    let Q := projector (basis T v d m y h g) d k
    Γ ⊢[PRAAx] lower (gram (translate T v d g y) v d) Q d k A H := by
  intro k Q
  have hf := shape_rank T v d m y h g hd
  have cap : Γ ⊢[PRAAx] le k d := le_congr hf.andE₂ (.eqRefl _) (rank_le_rows _ _ _)
  have low := on_frame _ _ _ _ _ _ iso cap hf
  have moved := trace_eq (post Q d (gram_at T p inv U _ _ _ _ _ act hg))
  unfold lower
  ipra_rw [moved] using [subst_positive,subst_qsub]
  exact low

theorem at_translate
    (tv : Γ ⊢[PRAAx] target y ≐ v) (td : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (tm : Γ ⊢[PRAAx] domain y ≐ m)
    (hv : Γ ⊢[PRAAx] le one v) (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m d)
    (hg : Γ ⊢[PRAAx] lt g (succ (fstT y)))
    (act : Γ ⊢[PRAAx] action T p inv U (succ (fstT y)) v d y)
    (iso : Γ ⊢[PRAAx] first T v d y A H) :
    let G := succ (fstT y)
    let R := cost T G v d y
    let D := inst2 (scale T) h y
    let B := R*R*H
    Γ ⊢[PRAAx] zle (ZT.ofNat (D*(A*B*inst2 (score T) g (pairT h y))))
      (window (coefficients T) (coordinates T) v (G*d) g d (pairT h y) + ZT.ofNat (D*(d*B))) := by
  intro G R D B
  have pr := projection T h v m (G*d) y tv tm
  have tr := block T G v d y (.eqRefl _) tv td h g hg
  have pos := (paid T h v m (G*d) y tv tm hv).andE₁
  have hf := shape_rank T v d m y h g hd
  ipra_rw [score_at T v m y h g tv tm]
  exact window_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pr tr hv pos (funded _ _ _ _ _)
    (stack_orthogonal _ _ _ _ _) (of_frame _ _ _ hf.andE₁ hf.andE₂)
    (fixed_matrix T v d m y h g hm hd) (on_preimage T p inv U v d m y h g A H G hd hg act iso)

#print axioms on_preimage
#print axioms at_translate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit
