import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNearIsometry

/-! Sum one matrix relation first over a product row and then over
the diagonal. The three sums can have different parameter codes. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero subst_qadd subst_qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def relation (b h x y z : PTm n) := (qadd x (qmul h y) ≐ qmul b z)

ipra_subst relation

private theorem expand (x y u v h : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd x u) (qmul h (qadd y v)) ≐ qadd (qadd x (qmul h y)) (qadd u (qmul h v)) := by
  ipra_gauss_eq

private theorem join (b h x y z u v w : PTm n)
    (e : Γ ⊢[PRAAx] relation b h x y z) (f : Γ ⊢[PRAAx] relation b h u v w) :
    Γ ⊢[PRAAx] relation b h (qadd x u) (qadd y v) (qadd z w) := by
  unfold relation at *
  refine (expand x y u v h).eqTrans ((qadd_congr e f).eqTrans ?_)
  ipra_gauss_eq

theorem total (t u v : PTm 2) (b h x y z N : PTm n)
    (e : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ relation (Syn.shift b) (Syn.shift h)
      (inst2 t (var 0) (Syn.shift x)) (inst2 u (var 0) (Syn.shift y)) (inst2 v (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] relation b h (sum t N x) (sum u N y) (sum v N z) := by
  ipra_binduct_upto N using [subst_relation,subst_sum]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero,GaussianRationalFiniteSum.sum_zero,
      GaussianRationalFiniteSum.sum_zero] using [subst_relation]
    unfold relation
    ipra_gauss_eq
  · ipra_step [ih,hi] using [subst_relation,subst_sum]
    ipra_rw [GaussianRationalFiniteSum.sum_succ,GaussianRationalFiniteSum.sum_succ,
      GaussianRationalFiniteSum.sum_succ] using [subst_relation]
    exact join _ _ _ _ _ _ _ _ ih (e.allOpen.wk2.impE hi)

theorem times (b h x y z w : PTm n) (e : Γ ⊢[PRAAx] relation b h x y z) :
    Γ ⊢[PRAAx] relation b h (qmul x w) (qmul y w) (qmul z w) := by
  unfold relation at *
  refine Prf.eqTrans ?_ ((qmul_congr e (.eqRefl w)).eqTrans ?_) <;> ipra_gauss_eq

#print axioms total
#print axioms times

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
