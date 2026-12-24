import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceSum

/-! # The difference equations commute with finite signed sums

Taking the differences before summing leaves the degree bound
unchanged, independently of the number of products. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumDifference (sum_step)
open RowVariation (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem term_step (A B C : ZT 2) (d j i r y : PTm n) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] ZT.eq ((terms A B C).val r (parameters d j (succ i) y))
      ((terms A B C).val r (parameters d j i y) +
        ZT.natLit 1 * (terms A B C).val r (parameters d (succ j) i y)) := by
  ipra_zlc [summand] term_at A B C d j (succ i) r y -
    term_at A B C d j i r y - term_at A B C d (succ j) i r y +
    ZT.toZ Γ (entry C r y) * step A B d d j i (pairT r y) hj

theorem total_step (A B C : ZT 2) (d R j i y : PTm n) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] ZT.eq (total A B C d R j (succ i) y)
      (total A B C d R j i y + total A B C d R (succ j) i y) := by
  let f := terms A B C
  have h := sum_step (Γ := Γ) f f f R (parameters d j (succ i) y) (parameters d j i y)
    (parameters d (succ j) i y) (ZT.natLit 1) (.allImpI (by
      simp only [Syn.shift,subst_parameters,ConciseIPRA.PTm.subst_succ,ZT.subst_natLit]
      refine term_step _ _ _ _ _ _ _ _ (.wk ?_)
      simpa only [Fm.shift,subst_le] using hj.shift))
  apply ZT.derive
  simpa only [ZT.toZ_natLit,Nat.cast_one,_root_.one_mul,ZT.toZ_add,total] using h

private theorem term_constant (A B C : ZT 2) (d i r y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((terms A B C).val r (parameters d d i y))
      ((terms A B C).val r (parameters d d (succ i) y)) := by
  ipra_zlc [summand] term_at A B C d d i r y - term_at A B C d d (succ i) r y +
    ZT.toZ Γ (entry C r y) * constant_top A B d d i (pairT r y) (le_refl _)

theorem total_constant (A B C : ZT 2) (d R i y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (total A B C d R d i y) (total A B C d R d (succ i) y) := by
  refine ZT.derive (ZB.toZ_sum_congr _ _ _ _ _ (.allImpI ?_))
  simp only [Syn.shift,subst_parameters,ConciseIPRA.PTm.subst_succ]
  exact term_constant _ _ _ _ _ _ _

#print axioms total_step
#print axioms total_constant

end LeanProofs.IPRA.Analysis.AffineDifference
