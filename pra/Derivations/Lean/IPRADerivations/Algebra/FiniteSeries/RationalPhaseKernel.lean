import IPRADerivations.Algebra.FiniteSeries.RationalPhaseFrequency

/-! # Prime-length Fourier selection in the rational cyclic algebra

For a fixed output index b, sum the normalized phase traces at
frequencies a − b. The input at a can be any rational vector.
Only the term at b survives. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Analysis
open RationalNaturalFractions (unitWeight subst_unitWeight inverse_nat)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArithmetic (multiply_guard)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalSumSingle (sum_value supportedAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frequencyGap (m a b : PTm n) := rem (monus m b + a) m
ipra_subst frequencyGap [rem,subst_ap2]

theorem frequency_diagonal (m b : PTm n) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] frequencyGap m b b ≐ zero := by
  have e := (add_comm _ _).eqTrans (eq_add_of_le (le_of_lt hb)).eqSymm
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ b) hb)
  have id : Γ ⊢[PRAAx] m ≐ m*one+zero :=
    ((add_zero _).eqTrans (Common.mul_one_right _)).eqSymm
  exact (congrAp2 remF (e.eqTrans id) (.eqRefl m)).eqTrans
    ((DiophantineNumberTheory.ModularCertificate.rem_add_mul pos one zero).eqTrans (rem_zero _))

theorem frequency_distinct (m a b : PTm n) (ha : Γ ⊢[PRAAx] lt a m)
    (hb : Γ ⊢[PRAAx] lt b m) (hne : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] le one (frequencyGap m a b) := by
  ipra_cases zero_or_succ (frequencyGap m a b) as [z,pos] with [ha,hb,hne]
  · have pm := Common.pos_of_one_le (le_trans (Common.one_le_succ b) hb)
    have e := (congrAdd (.eqRefl b) z).eqTrans (add_zero _)
    exact .botE _ (hne.impE ((rotation_preimage _ _ _ hb ha).eqSymm.eqTrans
      ((congrAp2 remF e (.eqRefl m)).eqTrans (Division.div_mod_of_lt pm hb).andE₂)))
  · exact Common.one_le_of_pos pos

def phaseKernel (s a b Z : PTm n) :=
  unitWeight (frequencySum s (frequencyGap (succ s) a b) Z) (succ s)
ipra_subst phaseKernel [subst_unitWeight,subst_frequencySum,subst_frequencyGap]

theorem phase_kernel_same (s b Z : PTm n) (hb : Γ ⊢[PRAAx] lt b (succ s)) :
    Γ ⊢[PRAAx] phaseKernel s b b Z ≐ rationalTrace Z s := by
  unfold phaseKernel
  ipra_rw [frequency_diagonal _ _ hb] using [subst_unitWeight,subst_frequencySum]
  exact (multiply_congr (zero_frequency _ _) (.eqRefl _)).eqTrans
    ((multiply_associative _ _ _).eqTrans
      ((multiply_congr (.eqRefl _) (inverse_nat _ (Common.one_le_succ s))).eqTrans
        (RationalSumConstants.multiply_one_right _ (multiply_guard _ _))))

theorem phase_kernel_other (s a b Z : PTm n) (hp : Γ ⊢[PRAAx] prime (succ s))
    (ha : Γ ⊢[PRAAx] lt a (succ s)) (hb : Γ ⊢[PRAAx] lt b (succ s))
    (hne : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] phaseKernel s a b Z ≐ scalarZero :=
  (multiply_congr (prime_frequency s _ Z hp (frequency_distinct _ _ _ ha hb hne)
    (rotation_index _ _ _ ha)) (.eqRefl _)).eqTrans (RationalDivision.multiply_zero_left _)

def kernelBody : PTm 2 :=
  let d := fstT (var 1)
  phaseKernel (fstT d) (var 0) (sndT d) (entry (sndT (var 1)) (var 0))

theorem kernel_term (s b Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 kernelBody i (pairT (pairT s b) Y) ≐ phaseKernel s i b (entry Y i) := by
  ipra_eval [kernelBody,subst_phaseKernel,subst_entry]

theorem phase_kernel_select (s b Y : PTm n) (hp : Γ ⊢[PRAAx] prime (succ s))
    (hb : Γ ⊢[PRAAx] lt b (succ s)) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum kernelBody (succ s) (pairT (pairT s b) Y) ≐
      rationalTrace (entry Y b) s := by
  refine sum_value kernelBody _ b _ _ hb ?_
    ((kernel_term _ _ _ _).eqTrans (phase_kernel_same _ _ _ hb)) (multiply_guard _ _)
  unfold supportedAt
  ipra_enter [ha,ne] with [hp,hb] using [subst_prime,subst_inst2,subst_pairT,subst_scalarZero]
  exact (kernel_term _ _ _ _).eqTrans (phase_kernel_other _ _ _ _ hp ha hb ne)

#print axioms phase_kernel_same
#print axioms phase_kernel_other
#print axioms phase_kernel_select

end LeanProofs.IPRA.Algebra.FiniteSeries
