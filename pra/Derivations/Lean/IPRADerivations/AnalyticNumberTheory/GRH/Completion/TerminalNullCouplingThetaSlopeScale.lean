import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeDivisibility
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceScale

/-! # Transfer both slope divisibility tests from a scaled comparison

The shared precision requirement concerns the stronger check on the
first b coordinates. Its divisor also covers the full packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_reserve {m : ℕ} (σ : Fin n → PTm m) (q c t : PTm n) :
    (dvd (gcd c q*t) q).subst σ =
      dvd (gcd (Syn.subst σ c) (Syn.subst σ q)*Syn.subst σ t) (Syn.subst σ q) := by
  simp only [dvd,Fm.subst_eq,rem,subst_ap2,PTm.subst_mul,gcd,subst_ex2,PTm.subst_succ,PTm.subst_zero]

theorem vector_divisible_of_scaled {q D b c t A B : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le b D)
    (reserve : Γ ⊢[PRAAx] dvd (gcd c q*t) q)
    (eq : Γ ⊢[PRAAx] scalarVector q D t A ≐ scalarVector q D t B)
    (div : Γ ⊢[PRAAx] vectorDivisible q b c A) :
    Γ ⊢[PRAAx] vectorDivisible q b c B := by
  unfold vectorDivisible
  ipra_enter [hi] with [hq,hc,ht,hb,eq,div] using [subst_entry,
    subst_scalarVector,subst_vectorDivisible]
  ipra_scope i sh Δ shifting [q,D,c,t,A,B]
  have bound := lt_of_lt_of_le hi hb
  have atRow := (scalar_vector_at q' D' t' A' i bound).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl _)).eqTrans (scalar_vector_at _ _ _ _ _ bound))
  have pos := Common.one_le_of_pos (gcd_pos (B := q') (Common.pos_of_one_le hc))
  have res := reserve.shift
  simp only [Fm.shift,subst_reserve] at res
  exact dvd_of_scaled hq pos ht res.wk atRow (vector_divisible_at div hi)

theorem slope_divisible_of_scaled {q p D b j t A B : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le two j)
    (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le one t)
    (hb : Γ ⊢[PRAAx] le b D)
    (reserve : Γ ⊢[PRAAx] dvd (gcd (inst2 derivativeWeight j p*p) q*t) q)
    (eq : Γ ⊢[PRAAx] scalarVector q D t A ≐ scalarVector q D t B)
    (div : Γ ⊢[PRAAx] slopeDivisible q p D b j A) :
    Γ ⊢[PRAAx] slopeDivisible q p D b j B := by
  have hc := derivative_weight_pos p j hp hj
  have pos := le_trans Common.one_le_two hp.andE₁
  exact .andI
    (vector_divisible_of_scaled hq hc ht (le_refl _) (reserve_factor hc pos ht reserve) eq div.andE₁)
    (vector_divisible_of_scaled hq (Common.one_le_mul _ _ hc pos) ht hb reserve eq div.andE₂)

#print axioms vector_divisible_of_scaled
#print axioms slope_divisible_of_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
