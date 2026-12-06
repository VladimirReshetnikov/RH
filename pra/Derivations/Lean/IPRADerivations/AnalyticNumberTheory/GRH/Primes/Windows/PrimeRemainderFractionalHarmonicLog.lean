import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalValueBounds

/-! At a fractional cutoff whose denominator divides the harmonic
mesh, the original factorial-cleared log increases by at most one
inverse cutoff up to the enclosing integer ceiling. -/

set_option autoImplicit false
set_option maxHeartbeats 575000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFractionalHarmonicLog

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB S_at_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open PrimeRemainderHarmonicBound (logNum)
open RationalValueBounds (positive_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fractionalLog (a b m F : PTm n) : PTm n := monus (S (a*m) F) (S (b*m) F)

private def suffixLaw (A F r : PTm n) : Fm PTm n :=
  le (A*monus (S (A+r) F) (S A F)) (r*F)
ipra_subst suffixLaw [S]

/-- Bound each finite harmonic suffix by its length times the inverse
of its initial endpoint, for the actual integer quotient weights. -/
theorem harmonic_suffix_bound (A F r : PTm n) :
    Γ ⊢[PRAAx] le (A*monus (S (A+r) F) (S A F)) (r*F) := by
  have all : Γ ⊢[PRAAx] .all (suffixLaw (Syn.shift A) (Syn.shift F) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_suffixLaw]
    · unfold suffixLaw
      have same := congrAp2 (Γ := Γ) (sumF hB) (add_zero A) (.eqRefl F)
      have none := (congrMonus same (.eqRefl _)).eqTrans (monus_self (S A F))
      exact le_congr ((congrMul (.eqRefl A) none).eqTrans (mul_zero A)).eqSymm
        (zero_mul F).eqSymm (le_refl zero)
    · let a := Syn.shift A
      let f := Syn.shift F
      let i : PTm (n+1) := var 0
      let Δ := suffixLaw a f i :: Γ.map Fm.shift
      let e := monus (S (a+i) f) (S a f)
      let q := quo f (succ (a+i))
      have start : Δ ⊢[PRAAx] S (a+i) f ≐ S a f+e := eq_add_of_le (S_mono f (le_add_right a i))
      have read : Δ ⊢[PRAAx] S (a+succ i) f ≐ S (a+i) f+q :=
        (congrAp2 (sumF hB) (add_succ a i) (.eqRefl f)).eqTrans (S_at_succ (a+i) f)
      have next : Δ ⊢[PRAAx] monus (S (a+succ i) f) (S a f) ≐ e+q :=
        Common.monus_of_eq (read.eqTrans ((congrAdd start (.eqRefl q)).eqTrans (add_assoc _ _ _)))
      have term : Δ ⊢[PRAAx] le (a*q) f :=
        le_trans (mul_le_mul_right q (le_trans (le_add_right a i) (le_succ_self (a+i))))
          (Division.mul_quo_le (.eqRefl (succ (a+i))))
      have old : Δ ⊢[PRAAx] le (a*e) (i*f) := Prf.hyp0
      exact le_congr ((congrMul (.eqRefl a) next).eqTrans (mul_add a e q)).eqSymm
        (succ_mul i f).eqSymm (add_le_add₂ old term)
  change Γ ⊢[PRAAx] suffixLaw A F r
  ipra_simpa_inst [subst_suffixLaw] using all.allE r

/-- For `1≤a/b≤k≤a/b+1`, compare the literal log at a/b with the
ordinary integer log at k, using original mesh `b*m`. The missing
log charge is bounded by `b/a` on the same factorial denominator. -/
theorem fractional_log_against_ceiling (a b m F k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] le b a)
    (upper : Γ ⊢[PRAAx] le a (k*b)) (gap : Γ ⊢[PRAAx] le (k*b) (a+b)) :
    Γ ⊢[PRAAx] le (a*logNum (b*m) F k) (a*fractionalLog a b m F+b*F) := by
  let M := b*m
  let A := a*m
  let N := M*k
  let K := monus N A
  let d := monus (S N F) (S A F)
  let e := fractionalLog a b m F
  have hM : Γ ⊢[PRAAx] le M A := mul_le_mul_right m ha
  have hA : Γ ⊢[PRAAx] le A N :=
    le_congr (.eqRefl _) (by dsimp only [M,N]; ipra_ring) (mul_le_mul_right m upper)
  have hN : Γ ⊢[PRAAx] le N (A+M) :=
    le_congr (by dsimp only [N,M]; ipra_ring) (by dsimp only [A,M]; ipra_ring) (mul_le_mul_right m gap)
  have hK : Γ ⊢[PRAAx] le K M := Order.monus_le_of_le_add hN
  have address : Γ ⊢[PRAAx] N ≐ A+K := eq_add_of_le hA
  have top : Γ ⊢[PRAAx] S N F ≐ S A F+d := eq_add_of_le (S_mono F hA)
  have base : Γ ⊢[PRAAx] S A F ≐ S M F+e := eq_add_of_le (S_mono F hM)
  have join : Γ ⊢[PRAAx] logNum M F k ≐ e+d :=
    Common.monus_of_eq (top.eqTrans ((congrAdd base (.eqRefl d)).eqTrans (add_assoc _ _ _)))
  have diff : Γ ⊢[PRAAx] le (A*d) (M*F) := by
    have moved := congrAp2 (sumF hB) address.eqSymm (.eqRefl F)
    exact le_trans (le_congr (congrMul (.eqRefl A) (congrMonus moved (.eqRefl _))) (.eqRefl _)
      (harmonic_suffix_bound A F K)) (mul_le_mul_right F hK)
  have pay : Γ ⊢[PRAAx] le (a*d) (b*F) := by
    exact positive_cancel hm (le_congr (by dsimp only [A]; ipra_ring) (by dsimp only [M]; ipra_ring) diff)
  exact le_congr ((congrMul (.eqRefl a) join).eqTrans (mul_add a e d)).eqSymm (.eqRefl _)
    (add_le_add_left (a*e) pay)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFractionalHarmonicLog
