import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealCharacterKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterTable
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.Smooth
import IPRADerivations.Foundations.CrtCoprime

/-! Equality of generated real character digits on the fibers of (M^k 	o M^2). -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowReductionFiber

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (euler_at gcd_remainder_left pos_of_cop)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi coprime_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Smooth (pw_dvd_exp)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (one_lt_four)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)
open LeanProofs.IPRA.Foundations.CrtCoprime (rem_down remdvd)
open ChangedLevelExponentPacketValidity (digitMul_units source_product_at source_support_at)
open ChangedLevelUnitProducts (unit_project)
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open GeneratedRealCharacterTable (digit digit_zero_of_nonunit exponent_bound subst_digit)
open PrimeWindowRealCharacterKernel (kernel_digit)
open RawCharacterVerifier (nonzeroT)
open RawExponentTableProgram (totientT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

private theorem conductor_two_le (M : PTm n) (hM : Γ ⊢[PRAAx] le one M) (h4 : Γ ⊢[PRAAx] dvd four M) :
    Γ ⊢[PRAAx] le two M :=
  le_trans one_lt_four (dvd_le' (Common.pos_of_two_le one_lt_four) h4 (Common.pos_of_one_le hM))

private theorem square_two_le (M : PTm n) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] le two (M*M) :=
  le_trans hM (le_congr (one_mul M) (.eqRefl _) (mul_le_mul_right M (le_of_lt hM)))

private theorem quotient_divides (M k : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hk : Γ ⊢[PRAAx] le two k) :
    Γ ⊢[PRAAx] dvd (M*M) (pw M k) :=
  dvd_congr_left (Common.pw_two M) (pw_dvd_exp hM hk)

private theorem inverse_product (P b : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (hb : Γ ⊢[PRAAx] gcd b P ≐ one) :
    Γ ⊢[PRAAx] rem (b*pw b (pred (phi P))) P ≐ rem one P := by
  have e : Γ ⊢[PRAAx] b*pw b (pred (phi P)) ≐ pw b (phi P) :=
    (mul_comm _ _).eqTrans ((pw_succ _ _).eqSymm.eqTrans (congrAp2 powF (phi_pos hP).eqSymm (.eqRefl _)))
  exact (congrAp2 remF e (.eqRefl P)).eqTrans (euler_at hb hP)

private theorem kernel_factor (Q P a b : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) (hdiv : Γ ⊢[PRAAx] dvd Q P)
    (ha : Γ ⊢[PRAAx] lt a P) (hb : Γ ⊢[PRAAx] gcd b P ≐ one)
    (same : Γ ⊢[PRAAx] rem a Q ≐ rem b Q) :
    let t := rem (a*pw b (pred (phi P))) P
    Γ ⊢[PRAAx] rem t Q ≐ one ⋏ rem (t*b) P ≐ a := by
  let v := pw b (pred (phi P))
  let t := rem (a*v) P
  have hQpos := Common.pos_of_two_le hQ
  have hbInv := inverse_product P b hP hb
  have small : Γ ⊢[PRAAx] rem t Q ≐ one :=
    (remdvd hQpos hP hdiv).eqTrans ((rem_mul_right_congr v hQpos same).eqTrans
      ((rem_down hQpos hP hdiv hbInv).eqTrans (rem_small hQpos hQ)))
  have multiply : Γ ⊢[PRAAx] rem (t*b) P ≐ rem ((a*v)*b) P :=
    rem_mul_right_congr b hP (Division.rem_idempotent hP)
  have regroup : Γ ⊢[PRAAx] (a*v)*b ≐ (b*v)*a := by
    dsimp only [v]
    ipra_ring
  have recover : Γ ⊢[PRAAx] rem (t*b) P ≐ a :=
    multiply.eqTrans ((congrAp2 remF regroup (.eqRefl P)).eqTrans
      ((rem_mul_right_congr a hP hbInv).eqTrans
        ((congrAp2 remF (one_mul a) (.eqRefl P)).eqTrans (Division.div_mod_of_lt hP ha).andE₂)))
  exact .andI small recover

private theorem digit_congr {q o r t : PTm n} (h : Γ ⊢[PRAAx] r ≐ t) :
    Γ ⊢[PRAAx] digit q o r ≐ digit q o t := by
  ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl _, .eqRefl _, h] using [subst_digit]

private theorem unit_digit (M k o a b : PTm n) (hM : Γ ⊢[PRAAx] le one M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (ha : Γ ⊢[PRAAx] lt a (pw M k)) (hb : Γ ⊢[PRAAx] lt b (pw M k))
    (hbu : Γ ⊢[PRAAx] gcd b (pw M k) ≐ one)
    (same : Γ ⊢[PRAAx] rem a (M*M) ≐ rem b (M*M)) :
    Γ ⊢[PRAAx] digit (pw M k) o a ≐ digit (pw M k) o b := by
  let P := pw M k
  let H := totientT P
  let v := pw b (pred (phi P))
  let t := rem (a*v) P
  let d := digit P o b
  let e := monus d one
  have hP := Common.pos_of_one_le (pw_one_le hM k)
  have factor := kernel_factor (M*M) P a b (square_two_le M (conductor_two_le M hM h4)) hP
    (quotient_divides M k (Common.pos_of_one_le hM) hk) ha hbu same
  have ht : Γ ⊢[PRAAx] lt t P := (div_mod_at (x := a*v) hP).andE₂
  have hdt : Γ ⊢[PRAAx] digit P o t ≐ one :=
    (digit_congr (Division.rem_idempotent hP).eqSymm).eqTrans (kernel_digit M k o t hM h4 (le_of_lt hk) ho hSquare factor.andE₁)
  have bt : Γ ⊢[PRAAx] nonzeroT (digit P o t) ≐ one := Common.eqb_compl_one_of_ne
    (.impI (succ_ne_zero' _ (hdt.wk.eqSymm.eqTrans Prf.hyp0)))
  have bb : Γ ⊢[PRAAx] nonzeroT d ≐ one := (source_support_at P o b ho hb).eqTrans (eqb_of_eq hbu)
  have digits : Γ ⊢[PRAAx] digit P o a ≐ succ (rem (monus (digit P o t) one+e) H) :=
    (digit_congr factor.andE₂).eqSymm.eqTrans
      ((source_product_at P o t b ho ht hb).eqTrans (digitMul_units H _ _ bt bb))
  have he : Γ ⊢[PRAAx] lt e H := exponent_bound P o b hP ho hb
  have reduced : Γ ⊢[PRAAx] rem (monus (digit P o t) one+e) H ≐ e :=
    (congrAp2 remF ((congrAdd ((congrMonus hdt (.eqRefl _)).eqTrans (monus_self one)) (.eqRefl e)).eqTrans
      (zero_add e)) (.eqRefl H)).eqTrans ((Division.div_mod_of_lt (phi_pos hP) he).andE₂)
  have dp : Γ ⊢[PRAAx] d ≐ succ (pred d) := (zero_or_succ d).orE
    (.botE _ (succ_ne_zero' _ (bb.wk.eqSymm.eqTrans (Common.eqb_compl_zero_of_eq Prf.hyp0)))) Prf.hyp0
  have dec : Γ ⊢[PRAAx] succ e ≐ d :=
    (congrSucc ((congrMonus dp (.eqRefl one)).eqTrans
      ((succ_monus_succ (pred d) zero).eqTrans (monus_zero _)))).eqTrans dp.eqSymm
  exact digits.eqTrans ((congrSucc reduced).eqTrans dec)

private theorem same_fiber_unit (M k a b : PTm n) (hM : Γ ⊢[PRAAx] le two M) (hk : Γ ⊢[PRAAx] le two k)
    (ha : Γ ⊢[PRAAx] gcd a (pw M k) ≐ one) (same : Γ ⊢[PRAAx] rem a (M*M) ≐ rem b (M*M)) :
    Γ ⊢[PRAAx] gcd b (pw M k) ≐ one := by
  let Q := M*M
  have hMpos := Common.pos_of_two_le hM
  have hQ2 := square_two_le M hM
  have hQ := Common.pos_of_two_le hQ2
  have aQ := unit_project hQ (quotient_divides M k hMpos hk) ha
  have bQ : Γ ⊢[PRAAx] gcd b Q ≐ one :=
    (gcd_remainder_left hQ b).eqSymm.eqTrans ((congrGcd same.eqSymm (.eqRefl Q)).eqTrans aQ)
  exact coprime_pow (pos_of_cop hQ2 bQ) (cop_left hMpos bQ) k

/-- The actual generated exponent digit takes the same value on any two
bounded representatives with the same reduction modulo (M^2). -/
theorem fiber_digit (M k o a b : PTm n) (hM : Γ ⊢[PRAAx] le one M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (ha : Γ ⊢[PRAAx] lt a (pw M k)) (hb : Γ ⊢[PRAAx] lt b (pw M k))
    (same : Γ ⊢[PRAAx] rem a (M*M) ≐ rem b (M*M)) :
    Γ ⊢[PRAAx] digit (pw M k) o a ≐ digit (pw M k) o b := by
  let P := pw M k
  refine .orE (eq_or_ne (gcd b P) one) (unit_digit M k o a b hM.wk h4.wk hk.wk ho.wk hSquare.wk ha.wk hb.wk Prf.hyp0 same.wk) ?_
  let Δ := neg (gcd b P ≐ one) :: Γ
  have bnu : Δ ⊢[PRAAx] neg (gcd b P ≐ one) := Prf.hyp0
  have anu : Δ ⊢[PRAAx] neg (gcd a P ≐ one) :=
    .impI (.impE bnu.wk (same_fiber_unit M k a b (conductor_two_le M hM h4).wk.wk hk.wk.wk Prf.hyp0 same.wk.wk))
  have az := digit_zero_of_nonunit P o a ho.wk ha.wk anu
  have bz := digit_zero_of_nonunit P o b ho.wk hb.wk bnu
  exact az.eqTrans bz.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowReductionFiber
