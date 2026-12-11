import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedCharacterUnitExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCyclicCharacter

/-! If a retained character is trivial on the unit kernel of reduction,
its exponents are constant on the fibers and divide by the totient ratio. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterReductionKernel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeModulus (cop_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (euler_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd rem_down)
open ChangedLevelExponentPacketBounds (totient_scale)
open ChangedLevelUnitProducts (unit_project)
open GeneratedExponentTables (count)
open RawExponentTableProgram (totientT)
open RetainedCharacterUnitExponent
  (exponent exponent_reduce exponent_residue exponent_lt exponent_product exponent_power subst_exponent)
open RetainedCyclicCharacter (lift_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every unit of `Q` reducing to the identity modulo `m` has exponent zero. -/
def kernelTrivial (Q o m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶ gcd (var 0) (Syn.shift Q) ≐ one ⟶
    rem (var 0) (Syn.shift m) ≐ rem one (Syn.shift m) ⟶
      exponent (Syn.shift Q) (Syn.shift o) (var 0) ≐ zero)

theorem subst_kernelTrivial {k : ℕ} (σ : Fin n → PTm k) (Q o m : PTm n) :
    (kernelTrivial Q o m).subst σ = kernelTrivial (Syn.subst σ Q) (Syn.subst σ o) (Syn.subst σ m) := by
  simp only [kernelTrivial, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_gcd',
    subst_exponent, Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst, rem, subst_ap2,
    one, PTm.subst_zero, PTm.subst_succ]

theorem kernel_at (Q o m u : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ht : Γ ⊢[PRAAx] kernelTrivial Q o m)
    (hu : Γ ⊢[PRAAx] gcd u Q ≐ one) (hr : Γ ⊢[PRAAx] rem u m ≐ rem one m) :
    Γ ⊢[PRAAx] exponent Q o u ≐ zero := by
  let r := rem u Q
  have live := rem_lt' hQ u
  have unit := (gcd_rem hQ u).eqTrans hu
  have reduced := (remdvd (x := u) hm hQ hmQ).eqTrans hr
  have rule : Γ ⊢[PRAAx] lt r Q ⟶ gcd r Q ≐ one ⟶ rem r m ≐ rem one m ⟶ exponent Q o r ≐ zero := by
    simpa only [kernelTrivial, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_gcd', subst_exponent,
      rem, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, one, PTm.subst_succ,
      PTm.subst_zero] using ht.allE r
  exact (exponent_reduce Q o u hQ).eqSymm.eqTrans (((rule.impE live).impE unit).impE reduced)

/-- Equal reductions of units have equal original exponents. -/
theorem exponent_fiber (Q o m u v : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ht : Γ ⊢[PRAAx] kernelTrivial Q o m) (hu : Γ ⊢[PRAAx] gcd u Q ≐ one)
    (hv : Γ ⊢[PRAAx] gcd v Q ≐ one) (same : Γ ⊢[PRAAx] rem u m ≐ rem v m) :
    Γ ⊢[PRAAx] exponent Q o u ≐ exponent Q o v := by
  let H := totientT Q
  let z := pw v (pred H)
  have hH : Γ ⊢[PRAAx] H ≐ succ (pred H) := phi_pos hQ
  have hz : Γ ⊢[PRAAx] gcd z Q ≐ one := (exponent_power Q o v (pred H) hQ ho hv).andE₁
  have inv : Γ ⊢[PRAAx] rem (z*v) Q ≐ rem one Q :=
    (congrAp2 remF ((pw_succ v (pred H)).eqSymm.eqTrans
      (congrAp2 powF hH.eqSymm (.eqRefl v))) (.eqRefl Q)).eqTrans (euler_at hv hQ)
  have reduced : Γ ⊢[PRAAx] rem (u*z) m ≐ rem one m :=
    (rem_mul_congr2 hm same (.eqRefl (rem z m))).eqTrans
      (rem_down hm hQ hmQ ((congrAp2 remF (mul_comm v z) (.eqRefl Q)).eqTrans inv))
  have unit := cop_mul hQ hu hz
  have zeroExp := kernel_at Q o m (u*z) hQ hm hmQ ht unit reduced
  have back : Γ ⊢[PRAAx] rem ((u*z)*v) Q ≐ rem u Q :=
    (congrAp2 remF (mul_assoc u z v) (.eqRefl Q)).eqTrans
      ((rem_mul_congr2 hQ (.eqRefl (rem u Q)) inv).eqTrans
        (congrAp2 remF (Common.mul_one_right u) (.eqRefl Q)))
  have compact := (exponent_product Q o (u*z) v hQ ho unit hv).eqTrans
    ((congrAp2 remF ((congrAdd zeroExp (.eqRefl _)).eqTrans (zero_add _)) (.eqRefl H)).eqTrans
      (rem_small hH (exponent_lt Q o v hQ ho hv)))
  exact (exponent_residue Q o ((u*z)*v) u back).eqSymm.eqTrans compact

/-- The exponent of any unit is the exact totient-ratio multiple of a
reduced exponent at the divisor's order. -/
theorem exponent_quotient (Q o m u : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ht : Γ ⊢[PRAAx] kernelTrivial Q o m) (hu : Γ ⊢[PRAAx] gcd u Q ≐ one) :
    let v := quo (totientT Q) (totientT m)
    let e := exponent Q o u
    Γ ⊢[PRAAx] lt (quo e v) (totientT m) ⋏ (v*quo e v ≐ e) := by
  intro v e
  let h := totientT m
  let H := totientT Q
  have small : Γ ⊢[PRAAx] gcd u m ≐ one :=
    (gcd_rem hm u).eqSymm.eqTrans (unit_project hm hmQ hu)
  have pow := exponent_power Q o u h hQ ho hu
  have zeroExp := kernel_at Q o m (pw u h) hQ hm hmQ ht pow.andE₁ (euler_at small hm)
  have killed : Γ ⊢[PRAAx] rem (h*e) H ≐ zero :=
    (congrAp2 remF (mul_comm h e) (.eqRefl H)).eqTrans (pow.andE₂.eqSymm.eqTrans zeroExp)
  have scale := totient_scale m Q hm hQ hmQ
  have hv := Common.pos_of_one_le scale.andE₁
  have swap : Γ ⊢[PRAAx] H ≐ v*h := scale.andE₂.eqTrans (mul_comm _ _)
  have qRead := Division.quo_eq_mul hv swap
  have killed' := (congrAp2 remF (congrMul qRead (.eqRefl e)) (.eqRefl H)).eqTrans killed
  have read := lift_exponent H v e (Common.one_le_of_pos (phi_pos hQ)) scale.andE₁
    (dvd_of_eq' hv swap) (exponent_lt Q o u hQ ho hu) killed'
  exact .andI (lt_congr (.eqRefl _) qRead read.andE₁) read.andE₂

#print axioms exponent_fiber
#print axioms exponent_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterReductionKernel
