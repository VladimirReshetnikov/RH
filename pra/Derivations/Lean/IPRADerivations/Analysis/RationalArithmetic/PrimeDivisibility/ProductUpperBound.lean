import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductRatios
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SignedBlocks
import IPRADerivations.Core.LinearCombination
import IPRADerivations.Foundations.SignedFloorQuotient

/-! # A common fractional upper bound on valuations of rational factors

Sum signed valuations before taking the integer part. Individual
factors need not be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SignedFloor (le_zfloor zfloor_le_quo)
open SignedBlocks (subst_zle)
open RationalPrimeValuation (value subst_value nonzero)
open RationalScalarDeterminantGaussianEmbedding (product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {p N d L x : PTm n}

def bounded (f : PTm 2) (p N x d L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    zle (ZT.ofNat (Syn.shift d) * value (Syn.shift p) (inst2 f (var 0) (Syn.shift x)))
      (ZT.ofNat (Syn.shift L)))

ipra_subst bounded [subst_zle,ZT.subst_mul,ZT.subst_ofNat,subst_value,subst_inst2,
  Syn.shift_subst,Syn.subst_shift]

theorem bounded_total (h : Γ ⊢[PRAAx] bounded f p N x d L) :
    Γ ⊢[PRAAx] zle (ZT.ofNat d * total f p N x) (ZT.ofNat (N*L)) := by
  ipra_induct_upto N using [subst_zle,ZT.subst_mul,ZT.subst_ofNat,subst_total]
  · refine zle_of_comb 0 ?_ (by znn)
    ipra_close [total,ZB.toZ_sum_zero]
  ipra_step [ih,hi] using [subst_zle,ZT.subst_mul,ZT.subst_ofNat,subst_total]
  have term := h.allOpen.wk.wk.impE hi
  simp only [InductTactics.ztShift,ZT.subst_ofNat,Syn.shift] at ih term ⊢
  refine zle_of_comb (zsl ih + zsl term) ?_ (by znn)
  simp only [zsl_def,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_eq (total_succ f _ _ _),
    ZT.toZ_add,Q.mk_mul,Q.mk_succ,map_add,map_mul,map_one]
  ring

theorem total_quo (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] bounded f p N x d L) :
    Γ ⊢[PRAAx] zle (total f p N x) (ZT.ofNat (quo (N*L) d)) := by
  have low := le_zfloor _ _ _ hd (bounded_total h)
  have up : Γ ⊢[PRAAx] zle (Foundations.SignedFloor.zfloor (ZT.ofNat (N*L)) d)
      (ZT.ofNat (quo (N*L) d)) := zfloor_le_quo _ _ hd
  ipra_zle zsl low + zsl up

theorem value_product_quo (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (reg : Γ ⊢[PRAAx] regular f N x) (h : Γ ⊢[PRAAx] bounded f p N x d L) :
    Γ ⊢[PRAAx] nonzero (product f N x) ⋏
      zle (value p (product f N x)) (ZT.ofNat (quo (N*L) d)) := by
  have t := value_product hp reg
  refine .andI t.andE₁ ?_
  ipra_zle zsl (total_quo hd h) with -ZT.toZ_eq t.andE₂

#print axioms bounded_total
#print axioms total_quo
#print axioms value_product_quo

end LeanProofs.IPRA.Analysis.RationalProductValues
