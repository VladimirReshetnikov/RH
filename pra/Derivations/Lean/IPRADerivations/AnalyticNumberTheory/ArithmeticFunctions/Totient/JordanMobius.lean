import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.JordanDivisorSum
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.JordanTotient
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.FactorialLambda

/-! # The Möbius expansion of a fixed-dimensional primitive tuple count

Use one common prime cutoff N+1 for every running gcd g in [1,N].
The two Möbius signs satisfy the same recurrence. At dimension zero
their difference is the indicator of g = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.JordanTotient

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (sum_add2)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds (GP GN G_at sum_congr_pair cancel_gen)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N g : PTm n}

def positive : PTm 2 := muP (succ (var 1)) (var 0)
def negative : PTm 2 := muN (succ (var 1)) (var 0)

theorem positive_at (d N : PTm n) : inst2 positive d N = muP (succ N) d := by
  simp [inst2,positive]

theorem negative_at (d N : PTm n) : inst2 negative d N = muN (succ N) d := by
  simp [inst2,negative]

private theorem initial_term (f : PTm 2) (N g d : PTm n) :
    Γ ⊢[PRAAx] inst2 (divisorBody f 0) d (pairT g N) ≐
      sg d * eqb (rem g d) zero * inst2 f d N :=
  (divisor_at f 0 N g d).eqTrans
    ((congrMul (.eqRefl _) (pw_zero (multiples N d))).eqTrans (Common.mul_one_right _))

theorem weighted_zero (hg : Γ ⊢[PRAAx] le one g) (hN : Γ ⊢[PRAAx] le g N) :
    Γ ⊢[PRAAx] weighted positive 0 N g ≐ weighted negative 0 N g + count 0 N g := by
  have rows := sum_congr_pair (Γ := Γ) (divisorBody positive 0) (divisorBody negative 0)
    GP GN (succ N) (pairT g N) (pairT (succ N) g) (by
      ipra_enter [_hd]
      ipra_scope d sh Δ
      have p := initial_term (Γ := Δ) positive (sh N) (sh g) d
      have q := initial_term (Γ := Δ) negative (sh N) (sh g) d
      rw [positive_at] at p
      rw [negative_at] at q
      have r := G_at (Γ := Δ) d (succ (sh N)) (sh g)
      exact .andI (p.eqTrans r.andE₁.eqSymm) (q.eqTrans r.andE₂.eqSymm))
  have bound := Order.succ_le_succ hN
  rw [count_zero]
  exact rows.andE₁.eqTrans ((cancel_gen (Common.pos_of_one_le hg) bound bound).eqTrans
    (congrAdd rows.andE₂.eqSymm (.eqRefl _)))

/-- For a running gcd g, sum μ(d) times the kth power of the number
of multiples of d in [0,N), over positive divisors of g. -/
theorem mobius_count (k : ℕ) : ∀ {m : ℕ} {Δ : List (Fm PTm m)} {N g : PTm m},
    (Δ ⊢[PRAAx] le one g) → (Δ ⊢[PRAAx] le g N) →
    (Δ ⊢[PRAAx] weighted positive k N g ≐ weighted negative k N g + count k N g) := by
  induction k with
  | zero =>
    intro m Δ N g hg hN
    exact weighted_zero hg hN
  | succ k ih =>
    intro m Δ N g hg hN
    rw [count_succ]
    refine (weighted_step positive k N g).eqSymm.eqTrans
      ((sum_add2 (oB (rectangle negative k)) (step (body k)) (oB (rectangle positive k))
        (K := N) (x := pairT (succ N) (pairT g N)) (x' := pairT g N)
        (z := pairT (succ N) (pairT g N)) ?_).eqTrans
        (congrAdd (weighted_step negative k N g) (.eqRefl _)))
    ipra_enter [_hv] with [hg,hN]
    ipra_scope v sh _
    have pos := Common.pos_of_one_le hg
    have lower := Common.one_le_of_pos (Gcd.gcd_positive_of_right (a := v) pos)
    have upper := le_trans (dvd_le_of_pos (Gcd.gcd_dvd_all v (sh g)).andE₂ pos) hN
    exact (row_sum positive k _ _ _).eqTrans ((ih lower upper).eqTrans
      (congrAdd (row_sum negative k _ _ _).eqSymm (step_at k _ _ _).eqSymm))

theorem mobius_jordan (k : ℕ) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] weighted positive k N N ≐ weighted negative k N N + jordan k N :=
  mobius_count k hN (le_refl N)

def signedCount (k : ℕ) (N : PTm n) : ZT n :=
  ⟨weighted positive k N N, weighted negative k N N⟩
ipra_subst signedCount [ZT.subst,subst_weighted]

theorem mobius_signed (k : ℕ) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (signedCount k N) (ZT.ofNat (jordan k N)) :=
  (add_zero _).eqTrans ((mobius_jordan k hN).eqTrans (add_comm _ _))

#print axioms weighted_zero
#print axioms mobius_count
#print axioms mobius_jordan
#print axioms mobius_signed

end LeanProofs.IPRA.AnalyticNumberTheory.JordanTotient
