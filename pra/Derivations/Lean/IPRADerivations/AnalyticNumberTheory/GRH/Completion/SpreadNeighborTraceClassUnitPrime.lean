import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitDelta

/-! Evaluate the signed convolution at an arbitrary prime power.
The two surviving terms give precisely the adjacent residue tests
used in the integral Gram construction. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution weight productLaw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

private theorem point_mass (f : PTm 2) (x N c w : PTm n)
    (hc : Γ ⊢[PRAAx] lt c N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ eqb (Syn.shift c) (var 0) * Syn.shift w)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ w := by
  have v : inst2 (var 1) c w = w := by simp [inst2]
  have u := sum_delta (var 1) (x := w) hc
  rw [v] at u
  refine Prf.eqTrans ?_ u
  apply sum_congr_bounded
  ipra_enter [hi] using [subst_pairT]
  rw [inst2_dB]
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  ipra_rw [fst_pair,snd_pair]
  exact h.allOpen.wk.impE hi

theorem positive_prime (e k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt p (succ q)) :
    let m := pw p (succ e)
    Γ ⊢[PRAAx] component true m q k ≐ amount m k := by
  intro m
  refine point_mass _ _ _ _ _ (Order.lt_succ_of_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)) ?_
  ipra_enter [_hd] with [hp,h] using [m,subst_amount,one,pw]
  exact (side_at _ _ _ _ _).eqTrans (term_delta (Syn.shift e) (Syn.shift k) (var 0) hp h).andE₁

theorem negative_prime (e k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt p (succ q)) :
    Γ ⊢[PRAAx] component false (pw p (succ e)) q k ≐ amount (pw p e) k := by
  have ht := pw_one_le (le_trans Common.one_le_two hp.andE₁) e
  have hi := le_congr (one_mul _) (pw_succ _ _).eqSymm (mul_le_mul_right p ht)
  refine point_mass _ _ _ _ _ (Order.lt_succ_of_le hi) ?_
  ipra_enter [_hd] with [hp,h] using [subst_amount,pw]
  exact (side_at _ _ _ _ _).eqTrans (term_delta (Syn.shift e) (Syn.shift k) (var 0) hp h).andE₂

theorem total_prime (e k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt p (succ q)) :
    Γ ⊢[PRAAx] total (pw p (succ e)) q k ≐ ramanujanFactor p e k zero := by
  refine (signed_congr_parts (positive_prime e k hp h) (negative_prime e k hp h)).eqTrans ?_
  unfold ramanujanFactor amount
  dsimp only
  ipra_rw [rem_zero,rem_zero] using [subst_signed]

#print axioms total_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
