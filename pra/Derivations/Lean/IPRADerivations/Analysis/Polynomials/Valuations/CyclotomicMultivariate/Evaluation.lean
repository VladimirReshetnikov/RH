import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Readout

/-!
# Moving arbitrary multivariate points to one tuple of roots

The rows may have different polynomials, different points and
different prescribed exponents. One tuple works for all of them.
A bound on the sum at the original points suffices. The order
bound is independent of the degrees and number of rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open PrimePowerGauss (denom)
open RationalCyclotomicLattice (action generator generator_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s d N K M r L C B R S k : PTm n}

def estimates (p U m H D s d K R C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    estimate (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (polynomial (Syn.shift D) (var 0)) (original (Syn.shift D) (var 0))
      (Syn.shift s) (Syn.shift d) (Syn.shift R) (exponent (Syn.shift D) (var 0)) (Syn.shift C))
ipra_subst estimates [subst_estimate,subst_polynomial,subst_original,subst_exponent,
  Syn.subst_shift,Syn.shift_subst]

theorem estimates_at (a : Γ ⊢[PRAAx] estimates p U m H D s d K R C) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] estimate p U m H (polynomial D k) (original D k) s d R (exponent D k) C := by
  ipra_elim a at k with [hk] using [estimates,subst_estimate,subst_polynomial,subst_original,
    subst_exponent]

private theorem readout (h : Γ ⊢[PRAAx] controlled (args p U m H D s d N S zero)
    (args p U m H D s d N R s) K (valFin one C)) :
    Γ ⊢[PRAAx] estimates p U m H D s d K R C := by
  unfold estimates
  ipra_enter [hk] with [h] using [subst_controlled,subst_args,subst_valFin,subst_estimate,
    subst_polynomial,subst_original,subst_exponent]
  exact estimate_at h hk

def result (p U m H D s d N K M r L C B R : PTm n) :=
  roots p U m H s M r L C B R ⋏ estimates p U m H D s d K R C ⋏
    valLE (total p U m H D s d N K R s) (valAdd (initialSum p U m H D s d K) (valFin one C))
ipra_subst result [subst_roots,subst_estimates,subst_valLE,subst_total,subst_valAdd,
  subst_initialSum,subst_valFin]

theorem move (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (orderBound p s M L C B) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L)
    (cap : Γ ⊢[PRAAx] valLE (initialSum p U m H D s d K) (valFin B one)) :
    Γ ⊢[PRAAx] result p U m H D s d N K M r L C B (output p U m H D s d N K M L C B) := by
  have q := initialSum_eq (Γ := Γ) p U m H D s d N K (table (run p U m H D s d N K M L C B) zero)
  have e := specialize hp u hN hM hC hr hL large dim a (valLE_trans q.andE₁ cap)
  exact .andI e.andE₁ (.andI (readout e.andE₂)
    (valLE_trans e.andE₂.andE₂ (valAdd_mono q.andE₁ (valLE_refl _))))

theorem move_points (hp : Γ ⊢[PRAAx] prime p)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (orderBound p s M L C B) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] family p (generator p m H) m H D s d N K M r L)
    (cap : Γ ⊢[PRAAx] valLE (initialSum p (generator p m H) m H D s d K) (valFin B one)) :
    let U := generator p m H
    Γ ⊢[PRAAx] result p U m H D s d N K M r L C B (output p U m H D s d N K M L C B) :=
  move hp (generator_action hp dim (le_trans (CyclotomicPowers.bound_pos _ _ _ _ hL) large))
    hN hM hC hr hL large dim a cap

#print axioms estimates_at
#print axioms move
#print axioms move_points

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
