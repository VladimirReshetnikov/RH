import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingMomentRetiming
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient

/-!
# The principal Euler prefix of a power level is the prefix of the base

The principal Euler prefix `eulerPrefix q l K p a b u v den X k` is the sum over `1 ≤ t ≤ X` of
`(log t)^k·Λ(t)·t^(-s)` restricted to `gcd(t, q) = 1`. The level enters through that restriction
only, and an integer is coprime to `M^e`, `e ≥ 1`, if and only if it is coprime to `M`.

* `coprime_bit_power`: `[gcd(t, M^e) = 1] = [gcd(t, M) = 1]` for `t ≥ 1` and `e ≥ 1`.
* `unit_sample_level`: the principal sample of the level `M^e` at `t ≥ 1` is that of the level `M`.
* `euler_prefix_level`: `eulerPrefix (M^e) … = eulerPrefix M …`, an equation between terms.

Hence every estimate for the principal column of the tower of levels `M^e` is an estimate at the
fixed level `M`; no uniformity in the exponent `e` is needed for it.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalLevel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_greatest' gcd_dvd' eq_one_of_dvd_one
  dvd_mul')
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open GaussianDominantPairAlgebra (radius_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open RetainedVaryingEulerLogCutoff (orderData subst_orderData)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalRightVaryingConvolution (data subst_data eulerOrderBody weighted_euler_body_at)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrincipalTaylorCommonHead (unitSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **Coprimality to a power.** For `t ≥ 1` and `e ≥ 1` the bit of `gcd(t, M^e) = 1` is the bit of
`gcd(t, M) = 1`. -/
theorem coprime_bit_power (t M e : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] eqb (gcd t (pw M e)) one ≐ eqb (gcd t M) one := by
  let g := gcd t M
  have tPos := Common.pos_of_one_le ht
  refine .orE (eq_or_ne g one) ?_ ?_
  · have h : ((g ≐ one)::Γ) ⊢[PRAAx] g ≐ one := Prf.hyp0
    exact (eqb_of_eq (coprime_pow tPos.wk h e)).eqTrans (eqb_of_eq h).eqSymm
  · let Δ := neg (g ≐ one)::Γ
    have hne : Δ ⊢[PRAAx] neg (g ≐ one) := Prf.hyp0
    have gPos : Γ ⊢[PRAAx] g ≐ succ (pred g) := Foundations.ChineseRemainder.gcd_pos tPos
    have parts := gcd_dvd' (Γ := Γ) (b := M) tPos
    have power : Γ ⊢[PRAAx] M*pw M (pred e) ≐ pw M e :=
      ((mul_comm _ _).eqTrans (pw_succ M (pred e)).eqSymm).eqTrans
        (congrAp2 powF (Common.pos_of_one_le he).eqSymm (.eqRefl M))
    have gPower : Γ ⊢[PRAAx] dvd g (pw M e) :=
      dvd_congr power (dvd_mul' gPos (pw M (pred e)) parts.andE₂)
    have common : Γ ⊢[PRAAx] dvd g (gcd t (pw M e)) := gcd_greatest' gPos parts.andE₁ gPower
    have hne' : Δ ⊢[PRAAx] neg (gcd t (pw M e) ≐ one) :=
      .impI (.impE hne.wk (eq_one_of_dvd_one gPos.wk.wk (dvd_congr Prf.hyp0 common.wk.wk)))
    exact (eqb_of_ne hne').eqTrans (eqb_of_ne hne).eqSymm

/-- The principal sample of the level `M^e` is the principal sample of the level `M`. -/
theorem unit_sample_level (t M e : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] unitSample (pw M e) t ≐ unitSample M t :=
  radius_congr (coprime_bit_power t M e ht he) (.eqRefl one)

/-- **The principal Euler prefix depends on the base only.** -/
theorem euler_prefix_level (M e l K p a b u v den X k : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] eulerPrefix (pw M e) l K p a b u v den X k ≐
      eulerPrefix M l K p a b u v den X k := by
  unfold eulerPrefix
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_orderData,subst_data,PTm.subst_zero,pw,subst_ap2]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let t := succ i
  let Δ := lt i (sh X)::Γ.map Fm.shift
  have he' : Δ ⊢[PRAAx] le one (sh e) := (Order.shift_one_le he).wk
  have row : Δ ⊢[PRAAx]
      unitDirichletRow (pw (sh M) (sh e)) (sh K) (sh p) t (sh a) (sh b) (sh u) (sh v) (sh den) ≐
        unitDirichletRow (sh M) (sh K) (sh p) t (sh a) (sh b) (sh u) (sh v) (sh den) :=
    qmul_congr (unit_sample_level t (sh M) (sh e) (Common.one_le_succ i) he') (.eqRefl _)
  rw [inst2_shiftBody,inst2_shiftBody]
  exact (weighted_euler_body_at (Γ := Δ) (pw (sh M) (sh e)) (sh l) (sh K) (sh p) (sh a) (sh b)
    (sh u) (sh v) (sh den) (sh k) zero t).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) row)).eqTrans
        (weighted_euler_body_at (Γ := Δ) (sh M) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v)
          (sh den) (sh k) zero t).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalLevel
