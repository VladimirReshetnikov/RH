import Mathlib.Data.Nat.PrimeFin

/-! # Nonempty sums of distinct steps m/p do not vanish modulo m

At each unused prime p we keep a multiplier c prime to p that clears
the running sum modulo m. Adding m/p destroys this property at p
and leaves such a multiplier available at every other unused prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

def unusedSteps (m x : ℕ) (ps : List ℕ) :=
  ∀ p ∈ ps, ∃ c, ¬ p ∣ c ∧ m ∣ x*c

theorem unused_steps_zero (m : ℕ) (ps : List ℕ) (pr : ∀ p ∈ ps, Nat.Prime p) :
    unusedSteps m 0 ps := by
  intro p mem
  exact ⟨1, (pr p mem).not_dvd_one, by simp⟩

theorem unused_steps_next {m p x : ℕ} {ps : List ℕ} (hm : 0 < m) (hp : p.Prime) (dp : p ∣ m)
    (fresh : p ∉ ps) (pr : ∀ r ∈ ps, Nat.Prime r) (h : unusedSteps m x (p :: ps)) :
    ¬ m ∣ x + m / p ∧ unusedSteps m (x + m / p) ps := by
  constructor
  · obtain ⟨c, hc, dx⟩ := h p List.mem_cons_self
    intro d
    have bad := dvd_mul_of_dvd_left d c
    rw [Nat.add_mul] at bad
    have step := (Nat.dvd_add_right dx).mp bad
    have div : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm dp) hp.pos
    exact hc (Nat.dvd_of_mul_dvd_mul_left div (by simpa only [Nat.div_mul_cancel dp] using step))
  · intro r mem
    obtain ⟨c, hc, dx⟩ := h r (List.mem_cons_of_mem p mem)
    refine ⟨c*p, ?_, ?_⟩
    · intro d
      have rp := ((pr r mem).dvd_mul.mp d).resolve_left hc
      exact fresh (((hp.dvd_iff_eq (pr r mem).ne_one).mp rp).symm ▸ mem)
    · rw [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm c p, ← Nat.mul_assoc, Nat.div_mul_cancel dp]
      exact dvd_add (dvd_mul_of_dvd_left dx p) (Nat.dvd_mul_right m c)

#print axioms unused_steps_zero
#print axioms unused_steps_next

end LeanProofs.IPRA.Algebra.FiniteSeries
