import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalDistinct
import IPRADerivations.Foundations.FiniteImageIndicators

/-! # Listing the conjugates of a generator power by exponent

Starting at exponent i, the kth conjugate has exponent i·p^k
modulo p^d−1. Stop exactly at the minimal polynomial degree. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteImageIndicators (misses injection separates)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H g i j e w k l : PTm n}

def indices (p d i : PTm n) := pairT (pairT p d) i
def exponent (p d i k : PTm n) := rem (i*pw p k) (size p d)
def exponents : PTm 2 := exponent (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (var 1)) (var 0)

ipra_subst indices
ipra_subst exponent [subst_size]

theorem exponent_at (p d i k : PTm n) :
    Γ ⊢[PRAAx] inst2 exponents k (indices p d i) ≐ exponent p d i k := by
  unfold indices
  ipra_eval [exponents,subst_exponent]

theorem in_range (f : Γ ⊢[PRAAx] valid p d H) (i k : PTm n) :
    Γ ⊢[PRAAx] lt (inst2 exponents k (indices p d i)) (size p d) :=
  lt_congr (exponent_at _ _ _ _).eqSymm (.eqRefl _) (rem_lt _ _ (size_pos f))

theorem exponent_value (f : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] member p d g)
    (i k : PTm n) :
    Γ ⊢[PRAAx] power p d H g (inst2 exponents k (indices p d i)) ≐
      conjugate p d H (power p d H g i) k := by
  ipra_rw [exponent_at] using [subst_power]
  exact (frobenius f hg _ _).eqSymm

theorem separate_exponents (hg : Γ ⊢[PRAAx] member p d g)
    (h : Γ ⊢[PRAAx] relation p d H (power p d H g i) e w)
    (hk : Γ ⊢[PRAAx] lt k e) (hl : Γ ⊢[PRAAx] lt l e)
    (eq : Γ ⊢[PRAAx] inst2 exponents k (indices p d i) ≐ inst2 exponents l (indices p d i)) :
    Γ ⊢[PRAAx] k ≐ l := by
  have a := exponent_value h.andE₁ hg i k
  ipra_rw [eq,exponent_value h.andE₁ hg] at a using [subst_power]
  exact injective h hk hl a.eqSymm

theorem enumeration (hg : Γ ⊢[PRAAx] member p d g)
    (h : Γ ⊢[PRAAx] relation p d H (power p d H g i) e w) :
    Γ ⊢[PRAAx] injection exponents e (size p d) (indices p d i) := by
  unfold injection
  ipra_enter [hk] with [h,hg] using [subst_size,subst_indices,subst_relation,subst_member,subst_power]
  refine .andI (in_range h.andE₁ _ _) ?_
  unfold separates
  ipra_enter [hl,eq] with [h,hg,hk] using [subst_indices,subst_relation,subst_member,subst_power]
  exact separate_exponents hg h hk hl eq

theorem avoids_of_miss (f : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (hj : Γ ⊢[PRAAx] lt j (size p d)) (a : Γ ⊢[PRAAx] misses exponents e (indices p d i) j) :
    Γ ⊢[PRAAx] avoids p d H (power p d H g i) (power p d H g j) e := by
  unfold avoids
  ipra_enter [hk] with [f,hg,hj] using [subst_generator,subst_size,subst_power,subst_valid,subst_conjugate]
  have miss := a.allOpen.wk.impE hk
  simp only [Syn.shift,subst_indices] at miss
  exact .impI (miss.wk.impE ((exponent_at _ _ _ _).eqTrans
    (read_exponent f.wk hg.wk _ _ hj.wk .hyp0)))

theorem reached (hg : Γ ⊢[PRAAx] generator p d H g)
    (hj : Γ ⊢[PRAAx] lt j (size p d))
    (h : Γ ⊢[PRAAx] relation p d H (power p d H g i) e w)
    (v : Γ ⊢[PRAAx] relation p d H (power p d H g j) e w) :
    Γ ⊢[PRAAx] neg (misses exponents e (indices p d i) j) := by
  exact .impI ((same_relation h v).wk.impE (avoids_of_miss h.andE₁.wk hg.wk hj.wk .hyp0))

#print axioms enumeration
#print axioms reached

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal
