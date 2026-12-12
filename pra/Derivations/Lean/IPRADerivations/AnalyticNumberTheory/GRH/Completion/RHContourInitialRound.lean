import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialChart

/-! Uniform denominator for the initial disk. Rounding both rational
coordinates down preserves the closed right strip and costs at most
two units of the chosen grid, independent of the input code. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialRound

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (eval_re_code eval_im_code normSq_eval)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (ofGaussian_represents represents_congr represents_rescale)
open GaussianRationalMetric (bounded bounded_difference_iff distanceBounded)
open GaussianRootAlgebra (equal_refl re_sub im_sub re_scale im_scale)
open GridCoverNearest (floor_bounds)
open RetainedHorizontalContourGeometry (point)
open RHContourInitialChart (a b j s exact_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

theorem physical (x y D B : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (lo : Γ ⊢[PRAAx] le (two*D) x)
    (hi : Γ ⊢[PRAAx] le x (num 3*D)) (iy : Γ ⊢[PRAAx] le y (two*D)) :
    let A := quo (B*x) D
    let J := quo (B*y) D
    Γ ⊢[PRAAx] le (two*B) A ⋏ le A (num 3*B) ⋏ le J (two*B) ⋏
      distanceBounded (point x D y (D*one)) (point A B J (B*one)) two B := by
  intro A J
  ipra_rcases floor_bounds (B*x) D hD as ⟨xl,xh⟩
  ipra_rcases floor_bounds (B*y) D hD as ⟨yl,yh⟩
  refine .andI (Division.le_quo_of_mul_le (Common.pos_of_one_le hD) ?_)
    (.andI (Common.mul_cancel_le hD ?_) (.andI (Common.mul_cancel_le hD ?_) ?_))
  · ipra_le 𝔞 B*sl lo
  · ipra_le sl xl+𝔞 B*sl hi
  · ipra_le sl yl+𝔞 B*sl iy
  unfold point
  refine (bounded_difference_iff _ _ _ _ (D*B) two B (Common.one_le_mul _ _ hD hB) hB
    (represents_rescale _ _ _ B (ofGaussian_represents _ _ hD))
    (represents_congr (.eqRefl _) (equal_refl _) (mul_comm B D)
      (represents_rescale _ _ _ D (ofGaussian_represents _ _ hB)))).iffMpr ?_
  ipra_le 𝔞 B*𝔞 B*(sl xh*(𝔞 D+sl xl)+sl yh*(𝔞 D+sl yl)+2*𝔞 D*𝔞 D) using
    (simp only [normSq_eval,re_sub,im_sub,re_scale,im_scale,eval_re_code,eval_im_code,ZT.toZ_ofNat]
     simp only [ZT.toZ]
     ipra_simps
     ring)

variable (W E D v B : PTm n)

def column := quo (B*a W E D v) (b W E D v)
def row := quo (B*j W E D v) (b W E D v)

ipra_subst column
ipra_subst row

theorem rounded_vertex (hW : Γ ⊢[PRAAx] le two W) (hE : Γ ⊢[PRAAx] le one E)
    (hD : Γ ⊢[PRAAx] le one D) (room : Γ ⊢[PRAAx] le (num 128) (E*D))
    (hv : Γ ⊢[PRAAx] bounded v (num 64) one) (hB : Γ ⊢[PRAAx] le one B) :
    let A := column W E D v B
    let J := row W E D v B
    Γ ⊢[PRAAx] le (two*B) A ⋏ le A (num 3*B) ⋏ le J (two*B) ⋏
      distanceBounded (s W E D v) (point A B J (B*one)) two B := by
  ipra_rcases exact_vertex W E D v hW hE hD room hv as ⟨e,hb,lo,hi,iy⟩
  ipra_rcases physical _ _ _ _ hb hB lo hi iy as ⟨hlo,hhi,hj,near⟩
  exact .andI hlo (.andI hhi (.andI hj (distance_congr e.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) near)))

#print axioms physical
#print axioms rounded_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialRound
