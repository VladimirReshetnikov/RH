import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductRatios
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SignedBlocks

/-! # A common multiplier for a sum of signed local charges

Each individual ratio can have its own compensating multiplier.
The sum of their prime valuations is exactly the correction needed to
bound the unadjusted sum. No positivity of the individual charges is used. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide subst_divide)
open RationalFiniteProduct (product)
open RationalPrimeValuation (value subst_value value_multiply value_eq_congr)
open RationalPrimeValuationOrder (nonzero_divide)
open SignedBlocks (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g h : PTm 2} {R : ZB} {p N S x y u z i : PTm n}

def charges (f g h : PTm 2) (R : ZB) (p N S x y u z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    zle (-(ZT.ofNat (Syn.shift S)*value (Syn.shift p)
      (multiply (divide (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))
        (inst2 h (var 0) (Syn.shift u))))) (R.val (var 0) (Syn.shift z)))

ipra_subst charges [Syn.subst_shift,Syn.shift_subst,subst_zle,ZT.subst_neg,ZT.subst_mul,
  ZT.subst_ofNat,subst_value,subst_multiply,subst_divide,subst_inst2,ZB.subst_val]

private theorem charge_step (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
    (hh : Γ ⊢[PRAAx] regular h N u) (hi : Γ ⊢[PRAAx] lt i N)
    (pt : Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p
      (multiply (divide (inst2 f i x) (inst2 g i y)) (inst2 h i u)))) (R.val i z))
    (ih : Γ ⊢[PRAAx] zle (-(ZT.ofNat S*total (quotients f g) p i (pairT x y)))
      (R.sum i z + ZT.ofNat S*total h p i u)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*total (quotients f g) p (succ i) (pairT x y)))
      (R.sum (succ i) z + ZT.ofNat S*total h p (succ i) u) := by
  have d := nonzero_divide (regular_at hf hi) (regular_at hg hi)
  have v := value_multiply _ _ _ hp d (regular_at hh hi)
  have e := value_eq_congr (.eqRefl p) (quotients_at (Γ := Γ) f g i x y)
  ipra_zle [ZB.toZ_sum_succ] zsl ih + zsl pt with
    𝔞 S * (ZT.toZ_eq (total_succ (quotients f g) p i (pairT x y)) +
      ZT.toZ_eq (total_succ h p i u) + ZT.toZ_eq e - ZT.toZ_eq v.andE₂)

theorem weighted_ratios (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
    (hh : Γ ⊢[PRAAx] regular h N u) (cost : Γ ⊢[PRAAx] charges f g h R p N S x y u z) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*total (quotients f g) p N (pairT x y)))
      (R.sum N z + ZT.ofNat S*total h p N u) := by
  ipra_induct_upto N using [subst_zle,ZT.subst_neg,ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat,
    subst_total,subst_pairT,ZB.subst_sum]
  · ipra_zle [total, ZB.toZ_sum_zero] 0
  · ipra_step [ih,hi] with [hp,hf,hg,hh] using [subst_zle,ZT.subst_neg,ZT.subst_mul,
      ZT.subst_add,ZT.subst_ofNat,subst_total,subst_pairT,ZB.subst_sum,subst_regular,subst_prime]
    have pt := cost.allOpen.wk.wk.impE hi
    simp only [InductTactics.ztShift,ZT.subst_ofNat,Syn.shift] at hp hf hg hh hi ih pt ⊢
    exact charge_step (R := R) (z := Syn.shift z) (S := Syn.shift S) hp hf hg hh hi pt ih

/-- Express the charge bound in terms of the valuations of the three products. -/
theorem weighted_product_values (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
    (hh : Γ ⊢[PRAAx] regular h N u) (cost : Γ ⊢[PRAAx] charges f g h R p N S x y u z) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * (value p (product f N x) - value p (product g N y)
      + value p (product h N u)))) (R.sum N z) := by
  ipra_zle zsl (weighted_ratios hp hf hg hh cost) with
    𝔞 S * (ZT.toZ_eq (value_product hp hf).andE₂ - ZT.toZ_eq (value_product hp hg).andE₂ +
      ZT.toZ_eq (value_product hp hh).andE₂ - ZT.toZ_eq (total_quotients hp hf hg))

#print axioms weighted_ratios
#print axioms weighted_product_values

end LeanProofs.IPRA.Analysis.RationalProductValues
