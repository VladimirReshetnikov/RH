import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronPrimeCutoff
import IPRADerivations.Foundations.SeparatedCount
import IPRADerivations.Foundations.FilteredEnumeration

/-! The original proper prime powers inject into the rectangle of
possible prime bases and exponents below the finite cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronProperPowerCount

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrSg)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.SeparatedCount (sep_count)
open LeanProofs.IPRA.Signum (sg sg_zero)
open RetainedPerronPrimeCutoff (properPowerBit proper_power_support)
open RetainedPrimePowerCoefficients (base exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def supportBody : PTm 2 := properPowerBit (var 0)

theorem support_body_at (j L : PTm n) : inst2 supportBody j L = properPowerBit j := by
  simp [inst2,supportBody]

def address (j L : PTm n) : PTm n := succ L*base j+exponent j

ipra_subst address

private def addressBody : PTm 2 := address (var 0) (var 1)

private theorem address_body_at (j L : PTm n) : inst2 addressBody j L = address j L := by
  simp [inst2,addressBody]

/-- The proper power at an actual retained index has bounded base and
exponent, without any dependence on the character or coefficient clock. -/
theorem proper_power_rectangular_bounds (j Y r L : PTm n)
    (hY : Γ ⊢[PRAAx] le j Y) (hr : Γ ⊢[PRAAx] lt Y (succ r*succ r))
    (hL : Γ ⊢[PRAAx] lt Y (pw two (succ L)))
    (hk : Γ ⊢[PRAAx] neg (properPowerBit j ≐ zero)) :
    Γ ⊢[PRAAx] le (base j) r ⋏ le (exponent j) L ⋏ (pw (base j) (exponent j) ≐ j) := by
  have support := proper_power_support j hk
  have b := support.andE₁.andE₁; have b1 := le_trans Common.one_le_two b
  have p := support.andE₂.andE₂; have pY := le_congr p.eqSymm (.eqRefl _) hY
  refine .andI (.orE (lt_or_le r (base j)) ?_ Prf.hyp0) (.andI (.orE (lt_or_le L (exponent j)) ?_ Prf.hyp0) p)
  · have sq : (lt r (base j) :: Γ) ⊢[PRAAx] le (base j*base j) (pw (base j) (exponent j)) :=
      le_congr (Common.pw_two (base j)) (.eqRefl _) (pw_le_pw_exp b1.wk support.andE₂.andE₁.wk)
    exact le_lt_absurd _ (le_trans (Common.mul_le_mul Prf.hyp0 Prf.hyp0) (le_trans sq pY.wk)) hr.wk
  · exact le_lt_absurd _ (le_trans (pw_le_pw (succ L) b.wk) (le_trans (pw_le_pw_exp b1.wk Prf.hyp0) pY.wk)) hL.wk

private theorem address_bounded (j r L : PTm n)
    (hb : Γ ⊢[PRAAx] le (base j) r) (he : Γ ⊢[PRAAx] le (exponent j) L) :
    Γ ⊢[PRAAx] le (address j L) (succ r*succ L) := by
  dsimp only [address]; ipra_le (𝔞 L + 1) * sl hb + sl he + 1

private theorem address_injective (i j L : PTm n)
    (hi : Γ ⊢[PRAAx] le (exponent i) L ⋏ (pw (base i) (exponent i) ≐ i))
    (hj : Γ ⊢[PRAAx] le (exponent j) L ⋏ (pw (base j) (exponent j) ≐ j))
    (h : Γ ⊢[PRAAx] address i L ≐ address j L) :
    Γ ⊢[PRAAx] i ≐ j := by
  have pair := euclid_unique h (Order.lt_succ_of_le hi.andE₁) (Order.lt_succ_of_le hj.andE₁)
  exact hi.andE₂.eqSymm.eqTrans ((congrAp2 powF pair.andE₂ pair.andE₁).eqTrans hj.andE₂)

private theorem kept (j L : PTm n) (h : Γ ⊢[PRAAx] sg (inst2 supportBody j L) ≐ one) :
    Γ ⊢[PRAAx] neg (properPowerBit j ≐ zero) := by
  rw [support_body_at] at h
  exact .impI (succ_ne_zero (h.wk.eqSymm.eqTrans ((congrSg Prf.hyp0).eqTrans sg_zero)))

private theorem apart (a b : PTm n) (h : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] le (a+one) b ⋎ le (b+one) a :=
  (lt_or_le a b).orE (.orI₁ (le_congr (succ_eq_add_one a) (.eqRefl _) Prf.hyp0))
    ((lt_or_le b a).orE (.orI₂ (le_congr (succ_eq_add_one b) (.eqRefl _) Prf.hyp0))
      (.botE _ (.impE h.wk.wk (le_antisymm Prf.hyp0 Prf.hyp1))))

/-- Count the actual retained proper-power rows using the bounded
mixed-radix address, not a count of all indices below the cutoff. -/
theorem proper_power_count (Y r L : PTm n)
    (hr : Γ ⊢[PRAAx] lt Y (succ r*succ r))
    (hL : Γ ⊢[PRAAx] lt Y (pw two (succ L))) :
    Γ ⊢[PRAAx] le (rank supportBody (succ Y) L) (succ (succ r*succ L)) := by
  let R := succ r*succ L
  have count := sep_count (Γ := Γ) addressBody supportBody
    (N := succ Y) (a := zero) (s := one) (lam := R) (y := L) (Common.pos_of_one_le (le_refl one)) ?_ ?_
  · exact le_congr (.eqRefl _) (congrSucc
      (div_mod_unique (Γ := Γ) (z := R) (K' := zero) (q := R) (r := zero) (by ipra_ring) (le_refl one)).andE₁) count
  · intro Δ i j incl hij hj
    let sh₂ (u : PTm n) := Syn.shift (Syn.shift u)
    have hY : Δ ⊢[PRAAx] le j (sh₂ Y) := Order.le_of_lt_succ (by simpa only [sh₂,Syn.shift,PTm.subst_succ] using hj)
    have hr' : Δ ⊢[PRAAx] lt (sh₂ Y) (succ (sh₂ r)*succ (sh₂ r)) := by simpa [sh₂,Fm.shift,Syn.shift] using hr.shift.shift.weaken incl
    have hL' : Δ ⊢[PRAAx] lt (sh₂ Y) (pw two (succ (sh₂ L))) := by simpa [sh₂,Fm.shift,Syn.shift] using hL.shift.shift.weaken incl
    simp only [Syn.shift,PTm.subst_zero,PTm.subst_succ,address_body_at]
    refine .impI (.impI ?_)
    let Θ := (sg (inst2 supportBody j (sh₂ L)) ≐ one) :: (sg (inst2 supportBody i (sh₂ L)) ≐ one) :: Δ
    have bi := proper_power_rectangular_bounds (Γ := Θ) i (sh₂ Y) (sh₂ r) (sh₂ L)
      (le_trans (le_of_lt hij.wk.wk) hY.wk.wk) hr'.wk.wk hL'.wk.wk (kept i (sh₂ L) Prf.hyp1)
    have bj := proper_power_rectangular_bounds (Γ := Θ) j (sh₂ Y) (sh₂ r) (sh₂ L)
      hY.wk.wk hr'.wk.wk hL'.wk.wk (kept j (sh₂ L) Prf.hyp0)
    exact .andI (.andI (zero_le _) (zero_le _)) (apart _ _ (.impI (lt_irrefl i _
      (lt_congr (.eqRefl _) (address_injective i j (sh₂ L) bi.andE₂.wk bj.andE₂.wk Prf.hyp0).eqSymm hij.wk.wk.wk))))
  · intro Δ i incl hi
    have hr' : Δ ⊢[PRAAx] lt (Syn.shift Y) (succ (Syn.shift r)*succ (Syn.shift r)) := by simpa [Fm.shift,Syn.shift] using hr.shift.weaken incl
    have hL' : Δ ⊢[PRAAx] lt (Syn.shift Y) (pw two (succ (Syn.shift L))) := by simpa [Fm.shift,Syn.shift] using hL.shift.weaken incl
    have hY : Δ ⊢[PRAAx] le i (Syn.shift Y) := Order.le_of_lt_succ (by simpa [Syn.shift] using hi)
    simp only [R,Syn.shift,PTm.subst_zero,PTm.subst_succ,PTm.subst_mul,address_body_at]
    refine .impI ?_
    have b := proper_power_rectangular_bounds i (Syn.shift Y) (Syn.shift r) (Syn.shift L)
      hY.wk hr'.wk hL'.wk (kept i (Syn.shift L) Prf.hyp0)
    exact .andI (zero_le _) (le_congr (.eqRefl _) (zero_add _).eqSymm
      (address_bounded i (Syn.shift r) (Syn.shift L) b.andE₁ b.andE₂.andE₁))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronProperPowerCount
