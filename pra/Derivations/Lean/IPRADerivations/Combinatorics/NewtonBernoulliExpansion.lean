import IPRADerivations.Combinatorics.BinomialLinear
import IPRADerivations.Combinatorics.NewtonBernoulliDifference

/-! # Pointwise identities for the Newton expansion on a progression

Multiplication by a+iN takes the sum of the degree-k terms to the
degree-(k+1) sum. At each positive index the difference is a difference
of adjacent boundary terms. The initial term cancels the first boundary,
and the upper boundary vanishes past the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (zero_ne_one')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open BinomialLinear (sign subst_sign sign_zero sign_succ ff_gb)
open Vandermonde (gb gb_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The falling factorial gives the recurrence on both sides of the guard. -/
theorem gb_mul (i j : PTm n) :
    Γ ⊢[PRAAx] i * gb i j ≐ j * gb i j + succ j * gb i (succ j) := by
  apply Common.mul_cancel_eq (fact_pos j)
  ipra_lc natEq (StirlingPowers.ff_mul (Γ := Γ) i j) +
    (𝔞 j - 𝔞 i) * natEq (ff_gb (Γ := Γ) i j) +
    natEq (ff_gb (Γ := Γ) i (succ j)) +
    𝔞 (gb i (succ j)) * natEq (fact_succ (Γ := Γ) j zero)

def signedRow (N k a j : PTm n) : ZT n := ⟨row zero N k a j, row one N k a j⟩
ipra_subst signedRow [ZT.subst,subst_row]

def S (N k a i j : PTm n) :=
  sign j * ZT.ofNat (gb i j) * signedRow N k a j

def flux (N k a i j : PTm n) :=
  sign j * ZT.ofNat (succ j * N * gb i (succ j)) * signedRow N k a j

ipra_subst [S,flux] [subst_sign,gb,Stirling.gle,Binomial.binom,Binomial.bden,fact,subst_signedRow]

private theorem row_at_zero (p N k a : PTm n) :
    Γ ⊢[PRAAx] row p N k a zero ≐ eqb zero p * pw a k := by
  refine (sum_singleton cellBody (pairT (parameters p N k a) zero)).eqTrans
    ((cell_at p N k a zero zero).eqTrans ?_)
  have base : Γ ⊢[PRAAx] a + zero*N ≐ a := by ipra_ring
  exact (congrMul (congrMul (Common.congrEqb par_zero (.eqRefl p))
    (congrAp2 powF (.eqRefl k) base)) (BinomialIdentities.binom_zero' zero)).eqTrans
      (Common.mul_one_right _)

theorem signedRow_zero (N k a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (signedRow N k a zero) (ZT.ofNat (pw a k)) := by
  have even : Γ ⊢[PRAAx] eqb (zero : PTm n) zero ≐ one := eqb_of_eq (.eqRefl _)
  have odd : Γ ⊢[PRAAx] eqb (zero : PTm n) one ≐ zero := eqb_of_ne zero_ne_one'
  ipra_lc [signedRow] natEq (row_at_zero (Γ := Γ) zero N k a) -
    natEq (row_at_zero (Γ := Γ) one N k a) + 𝔞 (pw a k) * (natEq even - natEq odd)

theorem signedRow_step (N k a j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (signedRow N (succ k) a (succ j) +
      ZT.ofNat (succ j * N) * signedRow N k a j)
      (ZT.ofNat (a + succ j * N) * signedRow N k a (succ j)) := by
  ipra_lc [signedRow] natEq (row_step (Γ := Γ) zero N k a j) -
    natEq (row_step (Γ := Γ) one N k a j)

theorem S_zero (N k a i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (S N k a i zero) (ZT.ofNat (pw a k)) := by
  ipra_lc [S] 𝔞 (gb i zero) * ZT.toZ Γ (signedRow N k a zero) * ZT.toZ_eq (sign_zero (Γ := Γ)) +
    ZT.toZ Γ (signedRow N k a zero) * natEq (gb_zero (Γ := Γ) i) +
    ZT.toZ_eq (signedRow_zero (Γ := Γ) N k a)

theorem flux_zero (N k a i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (flux N k a i zero) (ZT.ofNat (i*N) * S N k a i zero) := by
  ipra_lc [S,flux] -ZT.toZ Γ (sign zero) * 𝔞 N * ZT.toZ Γ (signedRow N k a zero) *
    natEq (gb_mul (Γ := Γ) i zero)

/-- The first term absorbs the lower boundary of the telescoping sum. -/
theorem S_start (N k a i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (S N (succ k) a i zero - ZT.ofNat (a+i*N) * S N k a i zero)
      (-(flux N k a i zero)) := by
  ipra_lc ZT.toZ_eq (S_zero (Γ := Γ) N (succ k) a i) -
    𝔞 a * ZT.toZ_eq (S_zero (Γ := Γ) N k a i) + natEq (pw_succ (Γ := Γ) a k) +
    ZT.toZ_eq (flux_zero (Γ := Γ) N k a i)

/-- Raising the degree once gives the difference of adjacent boundary terms. -/
theorem S_step (N k a i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (S N (succ k) a i (succ j) - ZT.ofNat (a+i*N) * S N k a i (succ j))
      (flux N k a i j - flux N k a i (succ j)) := by
  ipra_lc [S,flux]
    ZT.toZ Γ (sign (succ j)) * 𝔞 (gb i (succ j)) * ZT.toZ_eq (signedRow_step (Γ := Γ) N k a j) -
    ZT.toZ Γ (sign (succ j)) * 𝔞 N * ZT.toZ Γ (signedRow N k a (succ j)) *
      natEq (gb_mul (Γ := Γ) i (succ j)) -
    𝔞 (succ j * N * gb i (succ j)) * ZT.toZ Γ (signedRow N k a j) *
      ZT.toZ_eq (sign_succ (Γ := Γ) j)

theorem signedRow_cancel (N a : PTm n) {k j : PTm n} (h : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] ZT.eq (signedRow N k a j) (ZT.ofNat zero) := by
  ipra_lc [signedRow] natEq (row_cancel N a h)

theorem S_cancel (N a i : PTm n) {k j : PTm n} (h : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] ZT.eq (S N k a i j) (ZT.ofNat zero) := by
  ipra_lc [S] ZT.toZ Γ (sign j) * 𝔞 (gb i j) * ZT.toZ_eq (signedRow_cancel N a h)

theorem flux_cancel (N a i : PTm n) {k j : PTm n} (h : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] ZT.eq (flux N k a i j) (ZT.ofNat zero) := by
  ipra_lc [flux] ZT.toZ Γ (sign j) * 𝔞 (succ j * N * gb i (succ j)) * ZT.toZ_eq (signedRow_cancel N a h)

#print axioms gb_mul
#print axioms signedRow_zero
#print axioms signedRow_step
#print axioms S_zero
#print axioms flux_zero
#print axioms S_start
#print axioms S_step
#print axioms signedRow_cancel
#print axioms S_cancel
#print axioms flux_cancel

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
