import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantNormTest

/-! Rescale the original local estimates by the field degree and the common clearing factor. Repetition of the norm absorbs both denominators without extracting any root. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainCopies (copies)
open TerminalGainFold (weighted)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

variable {Γ : List (Fm PTm 1)}

private theorem repeat_at {Γ' : List (Fm PTm 2)} (a : ZB) (c : PTm 1) (p x : PTm 2) :
    ZT.toZ Γ' ((copies a c).val p x) =
      ZT.toZ Γ' (ZT.ofNat (scalarAt c x)*a.val p x) := by
  have e : inst2 (scalarAt c (var 1)) p x = scalarAt c x := by
    simp only [inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  simp only [copies,weighted,ZB.toZ_val,inst2_mul,e,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

private theorem shifted (x : PTm 1) : scalarAt x (var 1 : PTm 2) = Syn.shift x := by
  change scalarAt x (Syn.subst (fun i => var i.succ) (var 0 : PTm 1)) = Syn.shift x
  rw [← subst_scalarAt,at_variable]
  rfl

theorem replicate (z : SourceData) (R : ZB) (q P h r N K Z : PTm 1)
    (finite : Γ ⊢[PRAAx] TerminalCorrectedGain.tests (copiesAt z r) R P q P h N N (var 0)) :
    Γ ⊢[PRAAx] localBounds (copiesAt z (K*(Z*(P*h*r)))) (copies R (K*Z*h))
      q (K*Z*P) N (var 0) := by
  unfold localBounds
  ipra_enter [hi,hp]
  have b := ((finite.allOpen.wk.wk.impE hi).impE hp).andE₁.impE hi
  unfold copiesAt at b ⊢
  refine zle_of_comb (𝔞 (Syn.shift K*Syn.shift Z)*zsl b) ?_ (by znn)
  simp only [zsl_def,ZT.toZ_neg,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,repeat_at,shifted,
    ZT.toZ_ofNat,Q.mk_mul,map_mul,Syn.shift,PTm.subst_mul,Syn.subst_var,Fin.succ_zero_eq_one]
  ipra_close

theorem width_covers (K Z P h r v : PTm 1)
    (fit : Γ ⊢[PRAAx] le (K*v) ((K+one)*r)) :
    Γ ⊢[PRAAx] le (K*Z*P*h*v) ((K+one)*(Z*(P*h*r))) := by
  ipra_le 𝔞 (Z*P*h)*sl fit

#print axioms replicate
#print axioms width_covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
