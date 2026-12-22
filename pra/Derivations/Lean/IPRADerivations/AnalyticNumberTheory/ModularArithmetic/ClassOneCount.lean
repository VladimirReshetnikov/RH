import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueMasks
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SumTactics
import IPRADerivations.Foundations.SingleIndexSums
import IPRADerivations.Foundations.SumFlatten
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! One residue in each block of length `q ≥ 2` reduces to one.
Restricting the count to units gives an upper bound. It stays exact
if every representative of the class is a unit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ClassOneCount

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one coprime_pow_right)
open LeanProofs.IPRA.Foundations.SingleIndexSums (single_sum)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open LeanProofs.IPRA.Foundations.SumFlatten (flB inst2_flB flatten)
open ResidueMasks (classOneMask unitMask subst_classOneMask subst_unitMask)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawBody : PTm 2 := classOneMask (var 1) (var 0)

theorem raw_at (q τ : PTm n) : inst2 rawBody τ q = classOneMask q τ := by
  simp only [rawBody,inst2,subst_classOneMask,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def body : PTm 2 := unitMask (sndT (var 1)) (var 0)*classOneMask (fstT (var 1)) (var 0)

theorem body_at (q Q τ : PTm n) :
    Γ ⊢[PRAAx] inst2 body τ (pairT q Q) ≐ unitMask Q τ*classOneMask q τ := by
  ipra_eval [body,subst_unitMask,subst_classOneMask]

private def slot : PTm 3 := eqb (var 1) one

private theorem slot_at (k r z : PTm n) : inst3 slot k r z = eqb r one := by
  simp only [slot,inst3,subst_eqb,Syn.subst_var,PTm.subst_succ,PTm.subst_zero,one,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem slot_sum (q k : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] inst2 (oB slot) k (pairT q zero) ≐ one := by
  refine (oB_at slot k q zero).eqTrans ?_
  refine single_sum (rowB slot) q one one (pairT k zero) hq ?_
  ipra_enter [_inside]
  rw [inst2_rowB,slot_at]
  exact (eqb_comm _ _).eqTrans (Common.mul_one_right _).eqSymm

theorem raw_count (q c : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] ap2 (sumF rawBody) (c*q) q ≐ c := by
  have raw := sum_congr_bounded (Γ := Γ) rawBody (flB slot) q (pairT q zero) (c*q) (by
    ipra_enter [_inside] with [hq]
    rw [raw_at,inst2_flB,slot_at]
    let q' := Syn.shift q
    have oneRead := (Division.div_mod_of_lt (Common.pos_of_two_le hq) hq).andE₂
    exact Common.congrEqb (congrAp2 remF (.eqRefl _) (fst_pair q' zero).eqSymm) oneRead)
  refine raw.eqTrans ((flatten slot (x := zero) (Common.pos_of_two_le hq) c).eqTrans ?_)
  refine (sum_const_of (oB slot) c one (pairT q zero) ?_).eqTrans (Common.mul_one_right c)
  ipra_enter [_inside] with [hq]
  exact slot_sum (Syn.shift q) (var 0) hq

/-- Requiring a unit can only decrease the count. -/
theorem class_count_le (q D c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] D ≐ c*q) :
    Γ ⊢[PRAAx] le (ap2 (sumF body) D (pairT q D)) c := by
  have raw := (congrAp2 (sumF rawBody) read (.eqRefl q)).eqTrans (raw_count q c hq)
  refine le_congr (.eqRefl _) raw ?_
  apply sum_le_params
  ipra_enter [_hi]
  ipra_rw [body_at]
  rw [raw_at]
  exact le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ (Common.eqb_le_one _ _))

/-- Congruence to one implies coprimality with every divisor of a power
of the modulus, including at moduli zero and one. -/
theorem unit_of_power (j q Q k : PTm n) (div : Γ ⊢[PRAAx] dvd Q (pw q k)) :
    Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j Q ≐ one := by
  ipra_enter [h] with [div]
  have unit := (Gcd.gcd_rem j q).eqSymm.eqTrans ((Gcd.congrGcd h (.eqRefl q)).eqTrans
    ((Gcd.gcd_rem one q).eqTrans (Gcd.coprime_symm (coprime_one q))))
  exact Gcd.coprime_divisors (coprime_pow_right unit k) (dvd_refl j) div

theorem count (q Q c : PTm n) (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] Q ≐ c*q)
    (units : Γ ⊢[PRAAx] .all ((rem (var 0) (Syn.shift q) ≐ rem one (Syn.shift q)) ⟶
      gcd (var 0) (Syn.shift Q) ≐ one)) :
    Γ ⊢[PRAAx] ap2 (sumF body) Q (pairT q Q) ≐ c := by
  have replace := sum_congr_bounded (Γ := Γ) body rawBody (pairT q Q) q Q (by
    ipra_enter [_inside]
    rw [raw_at]
    let i : PTm (n+1) := var 0
    let q' := Syn.shift q
    let Q' := Syn.shift Q
    refine (body_at q' Q' i).eqTrans ?_
    refine .orE (eq_or_ne (rem i q') (rem one q')) ?_ ?_
    · ipra_branch matchClass
      have unit := (units.allOpen.wk.wk).impE matchClass
      exact (congrMul (eqb_of_eq unit) (.eqRefl _)).eqTrans (one_mul _)
    · ipra_branch other
      have vanish := eqb_of_ne other
      exact (mul_eq_zero_of_right vanish).eqTrans vanish.eqSymm)
  exact replace.eqTrans ((congrAp2 (sumF rawBody) read (.eqRefl q)).eqTrans (raw_count q c hq))

#print axioms raw_count
#print axioms class_count_le
#print axioms unit_of_power
#print axioms count

end LeanProofs.IPRA.AnalyticNumberTheory.ClassOneCount
