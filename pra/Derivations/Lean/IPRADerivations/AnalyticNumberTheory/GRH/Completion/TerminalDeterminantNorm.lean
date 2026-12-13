import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCorrections

/-! Use a rational norm raised to any power. Local tests stop after the original denominator, even though the product formula is applied at the larger support of the power. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signed_rational_height)
open Primes (prime)
open RationalPrimeValuation (nonzero value)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedPrice (capsAt)
open TerminalEmbeddingSource (outside)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalPlaceCeiling (top bottom)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf)
open TerminalSignedHeight (support)
open TerminalSourceGain (copiesAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localBounds (a R : ZB) (q S N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (a.val (var 0) (Syn.shift x))
      (R.val (var 0) (Syn.shift x)+ZT.ofNat (Syn.shift S)*value (var 0) (Syn.shift q)))

theorem extend (a R : ZB) (q S N C x : PTm n)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf q) N)
    (h : Γ ⊢[PRAAx] localBounds a R q S N x) :
    Γ ⊢[PRAAx] TerminalCorrectedGain.tests a R one q S one N C x := by
  unfold TerminalCorrectedGain.tests
  ipra_enter [_hi,hp] with [cover] using [subst_denominatorOf]
  ipra_scope p sh Δ shifting [q,N,x]
  ipra_split
  · refine .impI ?_
    have b := (h.allOpen.wk.wk.wk.impE Prf.hyp0).impE hp.wk
    simp only [scalarAt,one,PTm.subst_succ,PTm.subst_zero]
    change _ ⊢[PRAAx] zle (-(ZT.ofNat (Syn.shift S)*value p q'))
      (ZT.ofNat one*(R.val p x'-ZT.ofNat one*a.val p x'))
    refine zle_of_comb (zsl b) ?_ (nn_zsl b)
    ipra_close
  · exact .impI (outside p q' hp.wk (le_trans cover.wk Prf.hyp0))

def powerBound (q S D : PTm 1) (u : ZT 1) :=
  le (pw (bottom D one u) one*zabs (numeratorOf (power q S)))
    (pw (top D one u) one*denominatorOf (power q S))

theorem of_norm {Δ : List (Fm PTm 1)} (z : SourceData) (R : ZB)
    (r q S N D : PTm 1) (u : ZT 1)
    (cover : Δ ⊢[PRAAx] lt (denominatorOf q) N)
    (nz : Δ ⊢[PRAAx] nonzero q)
    (finite : Δ ⊢[PRAAx] localBounds (copiesAt z r) R q S N (var 0))
    (arch : Δ ⊢[PRAAx] powerBound q S D u) :
    let C := support q S N
    Δ ⊢[PRAAx] product (capsAt z R r one N C) C D u := by
  intro C
  have all := extend (copiesAt z r) R q S N C (var 0) cover finite
  have signed := TerminalCorrectedGain.signed (copiesAt z r) R one q S one N C (var 0)
    (le_add_left _ _) all
  exact signed_rational_height q (capsAt z R r one N C) C S one (pw (top D one u) one)
    (pw (bottom D one u) one) nz (le_add_right _ _) signed arch

#print axioms extend
#print axioms of_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
