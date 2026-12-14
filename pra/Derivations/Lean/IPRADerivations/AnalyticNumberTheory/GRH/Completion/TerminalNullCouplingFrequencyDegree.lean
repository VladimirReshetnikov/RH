import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFrequency
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingGammaWords
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffXi

/-! Only words of the prescribed degree can occur in a homogeneous list.
For a powered coupling the degree is at least two, including when the
edge exponent is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (degreeWord subst_degreeWord volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_frequency_off_degree (d U P h e k : PTm n)
    (hpure : Γ ⊢[PRAAx] homogeneous d U P h) (w : Γ ⊢[PRAAx] degreeWord d U e k)
    (hne : Γ ⊢[PRAAx] neg (k ≐ h)) :
    Γ ⊢[PRAAx] wordFrequency P e ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] with [hpure,w,hne] using [subst_count,subst_homogeneous,subst_degreeWord]
  have hw := word_at _ _ _ _ _ hpure hi
  refine (frequency_at _ _ _).eqTrans (eqb_of_ne ?_)
  ipra_enter [hit] with [hw,w,hne]
  ipra_rw [hit] at hw using [subst_degreeWord]
  exact hne.impE (w.andE₂.eqSymm.eqTrans hw.andE₂)

theorem word_frequency_below (d U P h e k : PTm n)
    (hpure : Γ ⊢[PRAAx] homogeneous d U P h) (w : Γ ⊢[PRAAx] degreeWord d U e k)
    (low : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] wordFrequency P e ≐ zero :=
  word_frequency_off_degree _ _ _ _ _ _ hpure w (Common.ne_of_lt low)

/-- The exponent list for a single term of the coupling sum. Its
coefficient vectors are empty because only the multiplicities matter. -/
def poweredGammaWords (p d Q b m T a j : PTm n) :=
  power p zero zero zero (gammaWords d Q b m T (pw p a)) (pw p j)
ipra_subst poweredGammaWords [subst_power,subst_gammaWords,pw]

theorem powered_gamma_homogeneous (p d Q b m T B a j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (room : Γ ⊢[PRAAx] le (couplingDegree p a j) d) :
    Γ ⊢[PRAAx] homogeneous d (volume Q b m) (poweredGammaWords p d Q b m T a j)
      (couplingDegree p a j) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) j
  have fit : Γ ⊢[PRAAx] lt (pw p a) d :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (pw p a + one) pos)) room
  have h := gamma_words_homogeneous d Q b m T (pw p a) B perm fit
  exact (word_power p one zero zero zero d (volume Q b m) _ _ (pw p j)
    hp (le_refl _) h room zero zero zero).andE₁

theorem powered_gamma_frequency_low (p d Q b m T B a j e k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (room : Γ ⊢[PRAAx] le (couplingDegree p a j) d)
    (w : Γ ⊢[PRAAx] degreeWord d (volume Q b m) e k) (low : Γ ⊢[PRAAx] lt k two) :
    Γ ⊢[PRAAx] wordFrequency (poweredGammaWords p d Q b m T a j) e ≐ zero :=
  word_frequency_below _ _ _ _ _ _ (powered_gamma_homogeneous _ _ _ _ _ _ _ _ _ hp perm room)
    w (lt_of_lt_of_le low (coupling_degree_two _ _ _ hp))

#print axioms word_frequency_off_degree
#print axioms word_frequency_below
#print axioms powered_gamma_homogeneous
#print axioms powered_gamma_frequency_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
