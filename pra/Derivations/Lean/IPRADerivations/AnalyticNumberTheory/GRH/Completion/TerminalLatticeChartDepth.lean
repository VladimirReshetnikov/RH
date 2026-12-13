import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartLong

/-! A single prime-independent survey suffices. All the lattice losses
are bounded by the binary length of the numerator of the Hankel
determinant, determined by the initial 2m entries of T. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalTraceRecovery (hankel nonsingular)
open TerminalLatticeDescent (loss hankel_rank)
open Valuation (val pw_val_pos val_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')

def depth (T m : PTm n) := binaryLength (zabs (numeratorOf (cost (hankel T m) m)))
def horizon (T m : PTm n) := spanLength m (depth T m) + m

ipra_subst depth
ipra_subst horizon

private theorem digits (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (val p x) (binaryLength x) := by
  have u := dvd_le' (pw_val_pos (m := x) hp.andE₁) val_dvd (Common.pos_of_one_le hx)
  have b := (binary_length_correct (Γ := Γ) x).andE₁
  have h := le_trans (pw_le_pw _ hp.andE₁) (le_trans u b)
  refine .orE (lt_or_le (binaryLength x) (val p x)) ?_ Prf.hyp0
  have hs : (lt (binaryLength x) (val p x) :: Γ) ⊢[PRAAx] le (succ (binaryLength x)) (val p x) := Prf.hyp0
  have hi := pw_le_pw_exp (le_succ_self one) hs
  have v := le_congr (pw_succ two (binaryLength x)) (.eqRefl _) (le_trans hi h.wk)
  apply lt_zero_absurd (i := zero) _
  ipra_le sl v + sl (pw_one_le (le_succ_self one) (binaryLength x))

theorem loss_depth (p T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonsingular T m) :
    Γ ⊢[PRAAx] le (loss p (hankel T m) m) (depth T m) :=
  digits p _ hp (hankel_rank T m hn)

theorem horizon_covers (p T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonsingular T m) :
    Γ ⊢[PRAAx] le (spanLength m (loss p (hankel T m) m) + m) (horizon T m) :=
  add_le_add₂ (add_le_add₂ (add_le_add₂ (le_refl _) (mul_le_mul_left _ (loss_depth p T m hp hn)))
    (le_refl _)) (le_refl _)

theorem prefix_horizon (T U m : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] horizon T m ≐ horizon U m := by
  unfold horizon depth
  ipra_rw [same_hankel T U m h]

theorem surveyed (p A T m H Q D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonsingular T m)
    (s : Γ ⊢[PRAAx] survey A T m (horizon T m) H Q D) :
    Γ ⊢[PRAAx] recurs T m (loss p (hankel T m) m) :=
  recurs_of_survey _ _ _ _ _ _ _ _ (horizon_covers p T m hp hn) s

#print axioms loss_depth
#print axioms prefix_horizon
#print axioms surveyed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
