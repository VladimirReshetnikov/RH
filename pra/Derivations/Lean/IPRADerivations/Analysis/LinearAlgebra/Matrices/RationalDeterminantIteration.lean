import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarDiagonal
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! Multiply a local scalar diagonal by the rational matrix S times.
The determinant picks up S copies of the original valuation. The test
for integrality of the resulting entries suffices for a signed bound
without a factorization of the matrix over a local field. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantIteration

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalArgmin (rationalEq_congr)
open RationalDeterminantPrimeIntegral (determinant_integral denominator_valuation_zero)
open RationalMatrixProductDeterminant (product determinant_product subst_product)
open RationalMonicPlaceIntegralCertificate (denominatorBit denominator_bit_sound)
open RationalPrimeValuation (ratio value nonzero value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarDiagonal (diagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def next : PTm 3 := product (var 1) (fstT (sndT (var 2))) (sndT (sndT (var 2)))

def iterate (A m x S : PTm n) :=
  ap2 (rec2 (fstT (var 0)) next) S (pairT (diagonal x m) (pairT A m))
ipra_subst iterate

theorem start (A m x : PTm n) :
    Γ ⊢[PRAAx] iterate A m x zero ≐ diagonal x m := by
  refine (rec2_zero (fstT (var 0)) next (pairT (diagonal x m) (pairT A m))).eqTrans ?_
  simp only [subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

theorem advance (A m x S : PTm n) :
    Γ ⊢[PRAAx] iterate A m x (succ S) ≐ product (iterate A m x S) A m := by
  have h := snd_pair (Γ := Γ) (diagonal x m) (pairT A m)
  refine (rec2_succ (fstT (var 0)) next S (pairT (diagonal x m) (pairT A m))).eqTrans ?_
  ipra_congr (product (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl (iterate A m x S),h.fstE,h.sndE] using [next,iterate,subst_product]

def invariant (A m p a b S : PTm n) :=
  let y := determinant (iterate A m (ratio p a b) S) m
  nonzero y ⋏ ZT.eq (value p y) (ZT.ofNat m*⟨a,b⟩+ZT.ofNat S*value p (determinant A m))
private theorem subst_signed {k : ℕ} (σ : Fin n → PTm k) (a b : PTm n) :
    ZT.subst σ ⟨a,b⟩ = ⟨Syn.subst σ a,Syn.subst σ b⟩ := rfl

ipra_subst invariant [subst_signed]

private theorem det_congr {A B : PTm n} (m : PTm n) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] determinant A m ≐ determinant B m := by
  ipra_congr (determinant (var 0) (var 1) : PTm 2) with [h,.eqRefl m]

private theorem step (A m p a b S : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m)) (h : Γ ⊢[PRAAx] invariant A m p a b S) :
    Γ ⊢[PRAAx] invariant A m p a b (succ S) := by
  let X := iterate A m (ratio p a b) S
  have multiplied := value_multiply p (determinant X m) (determinant A m) hp h.andE₁ hn
  have e := rationalEq_congr (Γ := Γ) (det_congr m (advance A m (ratio p a b) S)).eqSymm (.eqRefl _)
    (determinant_product X A m)
  have actual := congr_value _ _ _ hp multiplied.andE₁ e
  refine .andI actual.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq actual.andE₂,ZT.toZ_eq multiplied.andE₂,ZT.toZ_add,ZT.toZ_eq h.andE₂]
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem valuations (A m p a b S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] invariant A m p a b S := by
  ipra_induct_upto S (by exact ⟨le_QF _ _,trivial⟩)
  · have base := RationalScalarDiagonal.valuation p m a b hp
    have e := det_congr (Γ := Γ) m (start A m (ratio p a b))
    have v := congr_value p _ _ hp base.andE₁ (rationalEq_congr e.eqSymm (.eqRefl _) (.eqRefl _))
    refine .andI v.andE₁ (ZT.derive ?_)
    rw [ZT.toZ_eq v.andE₂,ZT.toZ_eq base.andE₂]
    simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  · ipra_step [ih,_hlt] with [hp,hn] using [Fermat.subst_prime]
    exact step _ _ _ _ _ _ hp hn ih

def test (A m p a b S : PTm n) :=
  denominatorBit p (iterate A m (ratio p a b) S) m ≐ one

theorem sound (A m p a b S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (h : Γ ⊢[PRAAx] test A m p a b S) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (determinant A m))) (ZT.ofNat m*⟨a,b⟩) := by
  let X := iterate A m (ratio p a b) S
  let v := value p (determinant X m)
  have hv := denominator_valuation_zero p (determinant X m) hp
    (determinant_integral p X m hp (denominator_bit_sound _ _ _ h))
  have integral : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v := by
    change Γ ⊢[PRAAx] le (zero+v.neg) (v.pos+zero)
    exact le_congr ((zero_add _).eqTrans hv).eqSymm (.eqRefl _) (zero_le _)
  have e := ZT.toZ_eq (valuations A m p a b S hp hn).andE₂
  apply zle_of_toZ (PolynomialBisection.slack (ZT.ofNat zero) v)
  have ord := zle_toZ integral
  unfold PolynomialBisection.slack
  simp only [ZT.toZ_neg,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_zero,map_zero] at e ord ⊢
  linear_combination ord + e

#print axioms valuations
#print axioms sound

end LeanProofs.IPRA.Analysis.RationalDeterminantIteration
