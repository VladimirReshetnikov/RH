import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurCounts

/-! # Summing a lattice bound over finitely many translates

Partition once by coset, then by lattice address. A bound on the
total at each pair of labels also permits repeated addresses.
No positivity of the domain size or the multipliers is required. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag addr W K : PTm 2} {N J L z a x y D B : PTm n}

def row (tag addr W K : PTm 2) (N L z a x y D B t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    le (Syn.shift D * mass addr (cell tag W) (Syn.shift N) (var 0) (Syn.shift a)
      (pairT (Syn.shift t) (pairT (Syn.shift z) (Syn.shift x))))
      (Syn.shift B * inst2 K (var 0) (Syn.shift y)))

def bounded (tag addr W K : PTm 2) (N J L z a x y D B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ row tag addr W K (Syn.shift N) (Syn.shift L)
    (Syn.shift z) (Syn.shift a) (Syn.shift x) (Syn.shift y) (Syn.shift D) (Syn.shift B) (var 0))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_mass]
ipra_subst bounded [Syn.subst_shift,Syn.shift_subst,subst_row]

variable {t l : PTm n}

theorem bounded_at (h : Γ ⊢[PRAAx] bounded tag addr W K N J L z a x y D B)
    (ht : Γ ⊢[PRAAx] lt t J) (hl : Γ ⊢[PRAAx] lt l L) :
    Γ ⊢[PRAAx] le (D * mass addr (cell tag W) N l a (pairT t (pairT z x)))
      (B * inst2 K l y) := by
  have r : Γ ⊢[PRAAx] row tag addr W K N L z a x y D B t := by
    ipra_elim h at t with [ht] using [bounded,subst_row]
  ipra_elim r at l with [hl] using [row,subst_mass,subst_inst2]

theorem coset_bound (ha : Γ ⊢[PRAAx] covers addr N L a)
    (h : Γ ⊢[PRAAx] bounded tag addr W K N J L z a x y D B) (ht : Γ ⊢[PRAAx] lt t J) :
    Γ ⊢[PRAAx] le (D * mass tag W N t z x) (B * ap2 (sumF K) L y) := by
  have split := partition addr (cell tag W) N L a (pairT t (pairT z x)) ha
  refine le_congr (congrMul (.eqRefl D) split) (.eqRefl _) ?_
  ipra_sum_lin on L [hl] with [h,ht] using [subst_bounded]
  ipra_rw [body_at]
  exact bounded_at h ht hl

theorem translate_of_fibers (ht : Γ ⊢[PRAAx] covers tag N J z) (ha : Γ ⊢[PRAAx] covers addr N L a)
    (h : Γ ⊢[PRAAx] bounded tag addr W K N J L z a x y D B) :
    Γ ⊢[PRAAx] le (D * ap2 (sumF W) N x) (J * (B * ap2 (sumF K) L y)) := by
  refine le_congr (congrMul (.eqRefl D) (partition tag W N J z x ht)) (.eqRefl _) ?_
  ipra_sum_lin on J [hj] with [ha,h] using [subst_covers,subst_bounded]
  ipra_rw [body_at]
  exact coset_bound ha h hj

theorem bounded_of_distinct (J L : PTm n)
    (inj : Γ ⊢[PRAAx] distinct tag addr N z a)
    (cap : Γ ⊢[PRAAx] prices addr W K N a x y D B) :
    Γ ⊢[PRAAx] bounded tag addr W K N J L z a x y D B := by
  unfold bounded
  ipra_enter [_ht] with [inj,cap] using [subst_row,subst_distinct,subst_prices]
  unfold row
  ipra_enter [_hl] with [inj,cap] using [subst_mass,subst_distinct,subst_prices]
  exact pair_bound _ _ inj cap

theorem translate (ht : Γ ⊢[PRAAx] covers tag N J z) (ha : Γ ⊢[PRAAx] covers addr N L a)
    (inj : Γ ⊢[PRAAx] distinct tag addr N z a)
    (cap : Γ ⊢[PRAAx] prices addr W K N a x y D B) :
    Γ ⊢[PRAAx] le (D * ap2 (sumF W) N x) (J * (B * ap2 (sumF K) L y)) :=
  translate_of_fibers ht ha (bounded_of_distinct J L inj cap)

#print axioms bounded_at
#print axioms translate_of_fibers
#print axioms translate

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
