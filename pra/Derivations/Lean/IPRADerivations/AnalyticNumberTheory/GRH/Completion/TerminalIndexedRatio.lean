import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedLattice

/-! Successive signed charges act by the actual ratio of prime
powers. The one-time loss v is retained unchanged at each step. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedRatio

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open Primes (prime)
open RationalArithmetic (multiply multiply_guard)
open RationalFiniteSum (canonical_equal)
open RationalGaussianEmbedding (embed embed_congr embed_multiply)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalPrimeValuation (ratio)
open RationalRepresentations (represents_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add (p a b c d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (ratio p a b) (ratio p c d) ≐ ratio p (a+c) (b+d) := by
  have h := le_trans (le_succ_self one) hp.andE₁
  have prod := represents_multiply (ratio p a b) (ratio p c d) (ZT.ofNat (pw p a))
    (ZT.ofNat (pw p c)) _ _ (normalize_preserves_value _ _ (pw_one_le h b))
    (normalize_preserves_value _ _ (pw_one_le h d))
  have hd := pw_one_le h (b+d)
  apply canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (normalize_well_formed _ _ hd) prod
    (normalize_preserves_value _ _ hd) (Common.one_le_mul _ _ (pw_one_le h b) (pw_one_le h d)) hd
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,natEq (pw_add (Γ := Γ) p a c),natEq (pw_add (Γ := Γ) p b d)]
  ipra_simps

def clock (p a b v j : PTm n) := ratio p (j*a+zero*b+v) (j*b+zero*a+zero)
ipra_subst clock

theorem start (p a b v : PTm n) :
    Γ ⊢[PRAAx] clock p a b v zero ≐ ratio p v zero := by
  unfold clock
  ipra_congr (ratio (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,show Γ ⊢[PRAAx] zero*a+zero*b+v ≐ v by ipra_ring,
      show Γ ⊢[PRAAx] zero*b+zero*a+zero ≐ zero by ipra_ring]

theorem step (p a b v j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qmul (embed (ratio p a b)) (embed (clock p a b v j)) ≐ embed (clock p a b v (succ j)) := by
  refine (embed_multiply _ _).eqSymm.eqTrans (embed_congr ((add _ _ _ _ _ hp).eqTrans ?_))
  unfold clock
  ipra_congr (ratio (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,show Γ ⊢[PRAAx] a+(j*a+zero*b+v) ≐ succ j*a+zero*b+v by ipra_ring,
      show Γ ⊢[PRAAx] b+(j*b+zero*a+zero) ≐ succ j*b+zero*a+zero by ipra_ring]

#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedRatio
