import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPacked

/-! Use a modular factorization on d² cells to prove injectivity on
all stationary words. The encoder uses only the r linear coordinates
from R. The potentially larger V and S serve as proof witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed_lt)
open SourceCoefficientReductionRadix (eq_of_digits)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Program

theorem recover (P : Program) (A : System) (r i h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hi : Γ ⊢[PRAAx] lt i (inst1 A.d x))
    (cert : Γ ⊢[PRAAx] P.factors A r x) (rad : Γ ⊢[PRAAx] A.radical h x) :
    let q := inst1 A.q x
    Γ ⊢[PRAAx] digit q h i ≐ rem (P.restore q (inst1 A.d x) r h i x) q := by
  intro q
  have a : Γ ⊢[PRAAx] lt (inst2 P.V i x) (A.size x) ⋏ P.equation A r i x := by
    ipra_elim cert at i with [hi] using [factors,System.subst_size,subst_equation]
  have b : Γ ⊢[PRAAx] A.rate h (inst2 P.V i x) x ≐ zero := by
    ipra_elim rad at (inst2 P.V i x) with [a.andE₁] using [System.radical,System.subst_size,
      System.subst_rate]
  exact (P.contract A r i h x hq hi a.andE₂).eqTrans
    ((rem_add_congr (Common.pos_of_two_le hq) (b.eqTrans (rem_zero q).eqSymm)
      (.eqRefl _)).eqTrans (congrAp2 remF (zero_add _) (.eqRefl _)))

theorem injective (P : Program) (A : System) (r : PTm 1) (h k x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (cert : Γ ⊢[PRAAx] P.factors A (inst1 r x) x)
    (hh : Γ ⊢[PRAAx] lt h (A.size x)) (hk : Γ ⊢[PRAAx] lt k (A.size x))
    (rh : Γ ⊢[PRAAx] A.radical h x) (rk : Γ ⊢[PRAAx] A.radical k x)
    (e : Γ ⊢[PRAAx] inst2 (P.encode A r) h x ≐ inst2 (P.encode A r) k x) :
    Γ ⊢[PRAAx] h ≐ k := by
  refine eq_of_digits (inst1 A.q x) (inst1 A.d x) _ _ (le_trans Common.one_le_two hq) hh hk ?_
  have d : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (inst1 A.d x)) ⟶
      digit (Syn.shift (inst1 A.q x)) (Syn.shift h) (var 0) ≐
        digit (Syn.shift (inst1 A.q x)) (Syn.shift k) (var 0)) := by
    ipra_enter [hi] with [hq,cert,rh,rk,e] using [subst_digit,subst_inst1,System.subst_radical,
      subst_factors]
    exact (P.recover A _ _ _ _ hq hi cert rh).eqTrans
      ((P.same A r _ _ _ _ hq e).eqTrans (P.recover A _ _ _ _ hq hi cert rk).eqSymm)
  exact d.allOpen.wk.impE Prf.hyp0

theorem separates (P : Program) (A : System) (r : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (cert : Γ ⊢[PRAAx] P.factors A (inst1 r x) x) :
    Γ ⊢[PRAAx] A.separates (P.encode A r) (pw (inst1 A.q x) (inst1 r x)) x := by
  unfold System.separates
  ipra_enter [hh,rh] with [hq,cert] using [System.subst_size,System.subst_radical,System.subst_unique,
    subst_inst1,subst_factors]
  refine .andI ?_ ?_
  · rw [encode_at]
    exact packed_lt _ _ _ _ (P.valid A r _ _ hq)
  unfold System.unique
  ipra_enter [hk,rk,e] with [hh,rh,hq,cert] using [System.subst_size,System.subst_radical,
    subst_inst1,subst_factors]
  exact P.injective A r _ _ _ hq cert hk hh rk rh e

end Program

#print axioms Program.separates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
