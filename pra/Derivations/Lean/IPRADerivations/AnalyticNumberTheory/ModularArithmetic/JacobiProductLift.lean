import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerExponent
import IPRADerivations.Combinatorics.BinomialMoments

/-! # Separating the lifted Jacobi product

For N = q^(k−1)e the N-th power of a product modulo q can be
evaluated before reduction, modulo q^k. Each column then contributes
its companion power times the same binomial moment. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open LeanProofs.IPRA.Analysis.PowerSums (Bq inst2_B)
open LeanProofs.IPRA.Combinatorics
open LeanProofs.IPRA.Combinatorics.BinomialMoments (weights weights_at moment subst_moment)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def companionPowers : PTm 2 :=
  pw (companion (fstT (var 1)) (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))

theorem companion_at (q j N s : PTm n) :
    Γ ⊢[PRAAx] inst2 companionPowers s (data q j N) ≐ pw (companion q j s) N := by
  ipra_eval [companionPowers,data,pw,subst_companion]

def companionTotal (q j N : PTm n) :=
  ap2 (sumF (shiftBody (shiftBody companionPowers))) (monus q two) (data q j N)
ipra_subst companionTotal [subst_ap2,subst_data]

private theorem argument_power (q j N a : PTm n) :
    Γ ⊢[PRAAx] pw (argument q j a) N ≐
      inst2 weights a (BinomialMoments.data (j*N) N (pred q)) := by
  unfold argument
  exact (pw_mul_bases _ _ _).eqTrans
    ((congrMul (pw_pow _ _ _) (.eqRefl _)).eqTrans (weights_at _ _ _ _).eqSymm)

private theorem lifted_entry (j e s a : PTm n) {q k : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le one k) :
    let N := liftExponent q k e
    Γ ⊢[PRAAx] rem (inst2 (colB (factors Bq)) a (pairT s (data q j N))) (pw q k) ≐
      rem (pw (companion q j s) N * inst2 weights a (BinomialMoments.data (j*N) N (pred q))) (pw q k) := by
  intro N
  refine (rem_of_eq (product_at Bq q j N a s)).eqTrans ?_
  rw [inst2_B]
  refine (lift_congr e hq hk (Division.rem_idempotent (Common.pos_of_two_le hq))).eqTrans ?_
  exact rem_of_eq ((pw_mul_bases _ _ _).eqTrans
    ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (argument_power q j N a))))

private theorem lifted_column (j e s : PTm n) {q k : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le one k) :
    let N := liftExponent q k e
    Γ ⊢[PRAAx] rem (inst2 (pB (factors Bq)) s (pairT q (data q j N))) (pw q k) ≐
      rem (moment q (j*N) N (pred q) * inst2 companionPowers s (data q j N)) (pw q k) := by
  intro N
  refine (rem_of_eq (pB_at _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (rem_of_eq ((PairedSum.sum_scale weights q (pw (companion q j s) N)
    (BinomialMoments.data (j*N) N (pred q))).eqTrans ((mul_comm _ _).eqTrans
      (congrMul (.eqRefl _) (companion_at q j N s).eqSymm))))
  refine rem_sum_congr _ _ (Common.pos_pw (Common.pos_of_two_le hq) k) ?_
  unfold N
  ipra_enter [_ha] with [hq,hk] using
    [subst_pairT,subst_data,BinomialMoments.subst_data,subst_liftExponent,subst_companion,pw,subst_ap2]
  exact (lifted_entry _ _ _ _ hq hk).eqTrans (rem_of_eq (PairedSum.scale_at _ _ _ _).eqSymm)

theorem lifted_product (j e : PTm n) {q k : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] rem (productTotal Bq q j (liftExponent q k e)) (pw q k) ≐
      rem (moment q (j * liftExponent q k e) (liftExponent q k e) (pred q) *
        companionTotal q j (liftExponent q k e)) (pw q k) := by
  unfold productTotal companionTotal
  refine Prf.eqTrans ?_ (rem_of_eq (PairedSum.sum_scale _ _ _ _))
  refine rem_sum_congr _ _ (Common.pos_pw (Common.pos_of_two_le hq) k) ?_
  ipra_enter [_hs] with [hq,hk] using
    [subst_pairT,subst_data,subst_liftExponent,subst_moment,pw,subst_ap2]
  refine Prf.eqTrans ?_ (rem_of_eq (PairedSum.scale_at _ _ _ _).eqSymm)
  simp only [inst2_shiftBody]
  exact lifted_column _ _ _ hq hk

#print axioms companion_at
#print axioms subst_companionTotal
#print axioms lifted_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
