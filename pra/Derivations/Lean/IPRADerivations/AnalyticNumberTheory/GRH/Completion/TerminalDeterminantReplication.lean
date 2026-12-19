import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantNormTest

/-! Rescale the original local estimates by the field degree and the common clearing factor. Repetition of the norm absorbs both denominators without extracting any root. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalGainCopies (copies copies_at)
open TerminalGainPrice (at_shift)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

variable {Γ : List (Fm PTm 1)}

theorem replicate (z : SourceData) (R : ZB) (q P h r N K Z : PTm 1)
    (finite : Γ ⊢[PRAAx] TerminalCorrectedGain.tests (copiesAt z r) R P q P h N N (var 0)) :
    Γ ⊢[PRAAx] localBounds (copiesAt z (K*(Z*(P*h*r)))) (copies R (K*Z*h))
      q (K*Z*P) N (var 0) := by
  unfold localBounds
  ipra_enter [hi,hp]
  have b := ((finite.allOpen.wk.wk.impE hi).impE hp).andE₁.impE hi
  unfold copiesAt at b ⊢
  refine zle_of_comb (𝔞 (Syn.shift K*Syn.shift Z)*zsl b) ?_ (by znn)
  simp only [zsl_def,ZT.toZ_neg,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,copies_at,at_shift,
    ZT.toZ_ofNat,Q.mk_mul,map_mul,Syn.shift,PTm.subst_mul,Syn.subst_var,Fin.succ_zero_eq_one]
  ipra_close

theorem width_covers (K Z P h r v : PTm 1)
    (fit : Γ ⊢[PRAAx] le (K*v) ((K+one)*r)) :
    Γ ⊢[PRAAx] le (K*Z*P*h*v) ((K+one)*(Z*(P*h*r))) := by
  ipra_le 𝔞 (Z*P*h)*sl fit

#print axioms replicate
#print axioms width_covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
