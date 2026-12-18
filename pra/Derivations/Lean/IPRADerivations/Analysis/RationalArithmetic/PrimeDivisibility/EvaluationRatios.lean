import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.WeightedRatios
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral
import IPRADerivations.Foundations.SignedFloor
import IPRADerivations.Core.AlgebraTactics

/-! # Recovering a denominator bound from two evaluations

The valuation difference of two evaluations controls a positive
power of a rational ratio. The evaluations themselves can have a
common ramification index E. After the comparison, discreteness of
the rational valuation removes an error of less than one.
-/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.SignedFloor (le_zfloor zfloor_le_of_lt_succ)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SignedBlocks (subst_zle)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalFactorialIntegral (value_natCode)
open RationalPrimeValuation (nonzero value value_multiply subst_value)
open RationalPrimeValuationOrder (value_divide)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i E T δ B p f g H : PTm n} {x y r : ZT n}

theorem discrete_bound (hi : Γ ⊢[PRAAx] le one i)
    (hE : Γ ⊢[PRAAx] le one E) (small : Γ ⊢[PRAAx] lt δ T)
    (eval : Γ ⊢[PRAAx] zle (ZT.ofNat (E*i)*r) (x-y))
    (cap : Γ ⊢[PRAAx] zle (ZT.ofNat T*(x-y)) (ZT.ofNat E*ZT.ofNat (T*B+δ))) :
    Γ ⊢[PRAAx] zle r (ZT.ofNat B) := by
  have den := Common.one_le_mul _ _ hE (le_trans (Common.one_le_succ δ) small)
  have lo := le_zfloor (ZT.ofNat i*r) (ZT.ofNat T*(x-y)) (E*T) den
    (by ipra_zle 𝔞 T*zsl eval)
  have up := zfloor_le_of_lt_succ (ZT.ofNat T*(x-y)) (ZT.ofNat B) (E*T) den
    (by ipra_zle zsl cap + 𝔞 E*sl small + sl hE)
  apply AlgebraTactics.zt_mul_le_cancel_nat_left hi
  ipra_zle zsl lo + zsl up + 𝔞 B*sl hi

theorem ratio_bound (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] nonzero f) (hg : Γ ⊢[PRAAx] nonzero g)
    (hi : Γ ⊢[PRAAx] le one i) (hE : Γ ⊢[PRAAx] le one E) (small : Γ ⊢[PRAAx] lt δ T)
    (eval : Γ ⊢[PRAAx] ZT.eq (x-y) (ZT.ofNat (E*i)*value p (divide g f)))
    (cap : Γ ⊢[PRAAx] zle (ZT.ofNat T*(x-y)) (ZT.ofNat E*ZT.ofNat (T*B+δ))) :
    Γ ⊢[PRAAx] zle (value p g - value p f) (ZT.ofNat B) := by
  apply discrete_bound hi hE small _ cap
  have v := value_divide _ _ _ hp hg hf
  ipra_zle 0 with ZT.toZ_eq eval + 𝔞 (E*i)*ZT.toZ_eq v.andE₂

theorem cleared_charge (S : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] nonzero f) (hg : Γ ⊢[PRAAx] nonzero g)
    (hH : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le B (val p H))
    (h : Γ ⊢[PRAAx] zle (value p g - value p f) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (multiply (divide f g) (natCode H)))) (ZT.ofNat zero) := by
  have a := value_natCode p H hp hH
  have v := value_divide _ _ _ hp hf hg
  have w := value_multiply _ _ _ hp v.andE₁ a.andE₁
  ipra_zle 𝔞 S*(zsl h + sl hB) with 𝔞 S*(ZT.toZ_eq w.andE₂ + ZT.toZ_eq v.andE₂ +
    ZT.toZ_eq a.andE₂)

variable {F G : PTm 2} {N X Y : PTm n}

def capped (F G : PTm 2) (p B N X Y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    zle (value (Syn.shift p) (inst2 G (var 0) (Syn.shift Y)) -
      value (Syn.shift p) (inst2 F (var 0) (Syn.shift X))) (ZT.ofNat (Syn.shift B)))

ipra_subst capped [Syn.shift_subst,Syn.subst_shift,subst_zle,ZT.subst_sub,ZT.subst_ofNat,
  subst_value,subst_inst2]

theorem charges_of_capped (S z : PTm n) (u : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (hf : Γ ⊢[PRAAx] regular F N X) (hg : Γ ⊢[PRAAx] regular G N Y)
    (hB : Γ ⊢[PRAAx] le B (val p H)) (h : Γ ⊢[PRAAx] capped F G p B N X Y) :
    Γ ⊢[PRAAx] charges F G (natCode (var 1)) ⟨u,u⟩ p N S X Y H z := by
  unfold charges
  ipra_enter [hi] with [hp,hH,hf,hg,hB] using [subst_prime,subst_regular,
    val]
  have a := h.allOpen.wk.impE hi
  have c := cleared_charge (Syn.shift S) hp (regular_at hf hi) (regular_at hg hi) hH hB a
  rw [show ∀ i z : PTm (n+1), inst2 (natCode (var 1)) i z = natCode z from
    fun i z => by simp only [inst2,subst_natCode,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]]
  refine zle_of_comb (zsl c) ?_ (nn_zsl c)
  ipra_close [ZB.toZ_val,Syn.shift]

#print axioms charges_of_capped
#print axioms discrete_bound
#print axioms ratio_bound
#print axioms cleared_charge

end LeanProofs.IPRA.Analysis.RationalProductValues
