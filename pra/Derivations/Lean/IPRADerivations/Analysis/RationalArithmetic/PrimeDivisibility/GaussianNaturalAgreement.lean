import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNatural
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NegativeAgreement

/-! # Natural representatives of Gaussian congruences

The real-axis embedding of a natural number is integral at every prime.
We can therefore multiply two representatives before or after embedding. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianNatural (visibleNat visible_congr visible_mul)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qone)
open RationalGaussianEmbedding (embed_negative embed_one negative_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem q_integral_natural (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (visibleNat a) :=
  q_integral_embed hp (nat_integral p a hp)

theorem q_agree_natural {p k x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] rem x (pw p k) ≐ rem y (pw p k)) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat x) (visibleNat y) :=
  q_agree_embed hp (natural_agreement hp h)

theorem visible_remainder (p k t z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hz : Γ ⊢[PRAAx] z ≐ rem t (pw p k)) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat z) (visibleNat t) :=
  q_agree_congr (visible_congr hz.eqSymm) (.eqRefl _) (q_agree_embed hp (agree_remainder p k t hp))

theorem q_agree_natural_qmul {p k a b x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] qAgrees p k (visibleNat a) x)
    (hb : Γ ⊢[PRAAx] qAgrees p k (visibleNat b) y) :
    Γ ⊢[PRAAx] qAgrees p k (qmul (visibleNat a) (visibleNat b)) (qmul x y) :=
  q_agree_mul hp (q_integral_natural p a hp) (q_integral_natural p b hp) ha hb

theorem q_agree_natural_mul {p k a b x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] qAgrees p k (visibleNat a) x)
    (hb : Γ ⊢[PRAAx] qAgrees p k (visibleNat b) y) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (a*b)) (qmul x y) :=
  q_agree_congr (visible_mul a b).eqSymm (.eqRefl _) (q_agree_natural_qmul hp ha hb)

/-- The natural representative of −1 also works at precision zero. -/
theorem q_agree_negative_one (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (monus (pw p k) one)) (qnegative qone) := by
  have e : Γ ⊢[PRAAx] pred (pw p k) * one ≐ monus (pw p k) one :=
    (Common.mul_one_right _).eqTrans
      ((monus_succ _ zero).eqTrans (congrPred (monus_zero _))).eqSymm
  exact q_agree_congr (visible_congr e) ((embed_negative _).eqTrans (negative_congr embed_one))
    (q_agree_embed hp (reverse_agreement hp (negative_natural p k one hp)))

#print axioms q_integral_natural
#print axioms q_agree_natural
#print axioms visible_remainder
#print axioms q_agree_natural_qmul
#print axioms q_agree_natural_mul
#print axioms q_agree_negative_one

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
