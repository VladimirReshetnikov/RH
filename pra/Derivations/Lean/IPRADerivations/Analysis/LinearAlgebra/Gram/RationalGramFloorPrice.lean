import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramLogBound
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.Foundations.SignedFloor

/-! # Two Gram column bounds at different logarithmic scales

Use the first rate at scale W and the second at scale D. Two units
of the first rate suffice for rounding down at scale D and reserving
one numerator unit per short column. The bounds can be negative. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalGramLogBound

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_bounds)
open LeanProofs.IPRA.IntOrder (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramMixedHadamard
  (shortColumns auxiliaryColumns)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalGramBound (ratio)
open RationalGramDiagonal (positiveWeights certified)
open RationalGramFrame (framed)
open RationalLogarithmRate (under under_scaled)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockPrice (e v r W K : PTm n) (N β : ZT n) :=
  ZT.ofNat (e*r)*(zfloor N W+ZT.ofNat K-ZT.ofNat one)+ZT.ofNat (e*monus v r)*β

private theorem short_floor (a b W D K : PTm n) (N α : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] le one W)
    (left : Γ ⊢[PRAAx] under a b W α)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat D*(α+ZT.ofNat (two*W))) (N+ZT.ofNat (W*K))) :
    Γ ⊢[PRAAx] under a b D (zfloor N W+ZT.ofNat K-ZT.ofNat one) := by
  apply under_scaled hw hd left
  ipra_zle zsl fit + zsl (zfloor_bounds N W hw).andE₂ + 2*𝔞 W*sl hd + 1

theorem certified_floor (w : PTm 2) (L Y e v r p a b c f W D K : PTm n) (N α β : ZT n)
    (he : Γ ⊢[PRAAx] le one e) (hv : Γ ⊢[PRAAx] le one v) (hr : Γ ⊢[PRAAx] le r v)
    (hd : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] le one W)
    (pos : Γ ⊢[PRAAx] positiveWeights w (e*v) p)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L (e*v)))
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y (e*v)))
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L (e*v) (e*v)) Y (e*v) (e*v))
      (e*v) (e*r) p (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L (e*v) (e*v)) Y (e*v) (e*v))
      (e*v) (e*v) (e*r) p (ratio c f))
    (left : Γ ⊢[PRAAx] under a b W α) (right : Γ ⊢[PRAAx] under c f D β)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat D*(α+ZT.ofNat (two*W))) (N+ZT.ofNat (W*K))) :
    let Q := determinant (gramMatrix (certified w L (e*v) p) Y (e*v)) (e*v)
    let γ := blockPrice e v r W K N β
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ ⋏
      zle (ZT.ofNat W*(γ+ZT.ofNat (e*r)))
        (ZT.ofNat (e*r)*N+ZT.ofNat W*(ZT.ofNat e*(ZT.ofNat (r*K)+ZT.ofNat (monus v r)*β))) := by
  intro Q γ
  have eq : Γ ⊢[PRAAx] e*v ≐ e*r+e*monus v r :=
    (congrMul (.eqRefl e) (eq_add_of_le hr)).eqTrans (by ipra_ring)
  have sub := (congrMonus eq (.eqRefl (e*r))).eqTrans (add_monus' _ _)
  have row := short_floor a b W D K N α hd hw left fit
  have h := certified_under w L Y (e*v) (e*r) p a b c f D _ β γ
    (Common.one_le_mul _ _ he hv) hd (mul_le_mul_left e hr) pos hL hY short aux row right (by
      ipra_rw [sub] using [ZT.subst_zle,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
      exact IntOrder.zle_refl _)
  refine .andI h.andE₁ (.andI h.andE₂ ?_)
  ipra_zle [γ,blockPrice] 𝔞 (e*r)*zsl (zfloor_bounds N W hw).andE₁

#print axioms certified_floor

end LeanProofs.IPRA.Analysis.RationalGramLogBound
