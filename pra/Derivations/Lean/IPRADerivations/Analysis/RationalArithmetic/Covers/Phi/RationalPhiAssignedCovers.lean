import IPRADerivations.Analysis.RationalArithmetic.Covers.Phi.RationalPhiCoverBound
import IPRADerivations.Foundations.FiniteCoverGroupBudgets

/-!
# Cover counts for finitely many original point conditions

The actual bounded first-match assignment separates the original points
by a fixed numerical condition reader. Each group retains the original
raw points and satisfies its selected condition. The local cover for
condition i is tested with the stored budget at i. Applying the source
curve bound and summing the actual partition gives m times the sum of
the stored budgets.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPhiAssignedCovers

open_ipra
open RationalPhiCoverAssignment (sourceCoverBit)
open RationalPhiSectionNonzero (curveInput)
open RationalCurvePointsGaussianEmbedding (distinct distinctFrom distinct_at)
open RationalSuperellipticNormDegree (pointPowers point_power_at)
open GaussianRationalFiberGrouping (abscissa ordinate)
open RationalArgmin (rationalEq rationalEq_congr)
open LeanProofs.IPRA.Foundations.FiniteCoverAssignment
  (cover group group_lookup group_length index_bound indices indices_increasing group_test)
open LeanProofs.IPRA.Foundations.FiniteCoverGroupBudgets (budgetSum groupBudgets)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem group_powers (t : PTm 3) (f r P K p g : PTm n) (h : Γ ⊢[PRAAx] pointPowers f r P) :
    Γ ⊢[PRAAx] pointPowers f r (group t P K p g) :=
  RationalPhiCoverAssignment.generic_group_powers t f r P K p g h

theorem group_distinct (t : PTm 3) (P K p g : PTm n) (h : Γ ⊢[PRAAx] distinct P) :
    Γ ⊢[PRAAx] distinct (group t P K p g) :=
  RationalPhiCoverAssignment.generic_group_distinct t P K p g h

def satisfies (t : PTm 3) (Q g p : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift Q)) ⟶
    neg (inst3 t (Syn.shift g) (entry (Syn.shift Q) (var 0)) (Syn.shift p) ≐ zero))

ipra_subst satisfies [Syn.subst_shift, Syn.shift_subst]

theorem group_satisfies (t : PTm 3) (P K p g : PTm n) (h : Γ ⊢[PRAAx] cover t P K p) :
    Γ ⊢[PRAAx] satisfies t (group t P K p g) g p := by
  ipra_enter [hi] with [h]
  exact group_test t _ _ _ _ (var 0) h (lt_congr (.eqRefl _) (group_length _ _ _ _ _) hi)

def budgetCovers (t : PTm 3) (s P K p B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶ sourceCoverBit (Syn.shift s)
    (group t (Syn.shift P) (Syn.shift K) (Syn.shift p) (var 0)) (entry (Syn.shift B) (var 0)) ≐ one)

ipra_subst budgetCovers [Syn.subst_shift, Syn.shift_subst, one]

theorem budget_cover_at (t : PTm 3) (s P K p B g : PTm n) (h : Γ ⊢[PRAAx] budgetCovers t s P K p B)
    (hg : Γ ⊢[PRAAx] lt g K) :
    Γ ⊢[PRAAx] sourceCoverBit s (group t P K p g) (entry B g) ≐ one := by
  ipra_elim h at g with [hg] using [budgetCovers, one]

theorem group_bounds (t : PTm 3) (f s r m P K p B : PTm n)
    (hf : Γ ⊢[PRAAx] curveInput f s r m) (hd : Γ ⊢[PRAAx] distinct P) (hp : Γ ⊢[PRAAx] pointPowers f r P)
    (hb : Γ ⊢[PRAAx] budgetCovers t s P K p B) : Γ ⊢[PRAAx] groupBudgets t P K p B m := by
  ipra_enter [hg] with [hf, hd, hp, hb]
  exact RationalPhiCoverBound.cover_bit_bound _ _ _ _ _ _ hf
    (group_distinct _ _ _ _ _ hd) (group_powers _ _ _ _ _ _ _ hp) (budget_cover_at _ _ _ _ _ _ (var 0) hb hg)

theorem assigned_bound (t : PTm 3) (f s r m P K p B : PTm n)
    (hf : Γ ⊢[PRAAx] curveInput f s r m) (hd : Γ ⊢[PRAAx] distinct P) (hp : Γ ⊢[PRAAx] pointPowers f r P)
    (ht : Γ ⊢[PRAAx] cover t P K p) (hb : Γ ⊢[PRAAx] budgetCovers t s P K p B) :
    Γ ⊢[PRAAx] le (length P) (m * budgetSum K B) :=
  LeanProofs.IPRA.Foundations.FiniteCoverGroupBudgets.cover_count t P K p B m ht
    (group_bounds t f s r m P K p B hf hd hp hb)

/-- A fixed first-order property of each original raw point and a parameter. -/
def allPoints (φ : Fm PTm 2) (P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift P)) ⟶ φ.subst ![entry (Syn.shift P) (var 0), Syn.shift x])

@[simp] theorem subst_allPoints {k : ℕ} (σ : Fin n → PTm k) (φ : Fm PTm 2) (P x : PTm n) :
    (allPoints φ P x).subst σ = allPoints φ (Syn.subst σ P) (Syn.subst σ x) := by
  simp only [allPoints,Fm.subst_all,Fm.subst_imp,subst_lt,Foundations.SequenceComposition.subst_length,
    Fm.subst_subst,Syn.subst_var,Syn.up_zero,Syn.subst_shift,Syn.shift_subst]
  congr 2
  congr 1
  funext i
  fin_cases i <;> simp [Syn.subst_shift]

theorem group_all_points (φ : Fm PTm 2) (t : PTm 3) (P K p g x : PTm n) (h : Γ ⊢[PRAAx] allPoints φ P x) :
    Γ ⊢[PRAAx] allPoints φ (group t P K p g) x := by
  ipra_enter [hi] with [h]
  exact Foundations.FiniteCoverAssignment.group_property_at φ t _ _ _ _ (var 0) _ h
    (lt_congr (.eqRefl _) (group_length _ _ _ _ _) hi)

/-- The cover assertion for one condition concerns each original tuple in it. -/
def groupCoverRule (φ : Fm PTm 2) (t : PTm 3) (f s r M g p x : PTm n) : Fm PTm n :=
  .all (distinct (var 0) ⟶ pointPowers (Syn.shift f) (Syn.shift r) (var 0) ⟶
    satisfies t (var 0) (Syn.shift g) (Syn.shift p) ⟶ allPoints φ (var 0) (Syn.shift x) ⟶
    sourceCoverBit (Syn.shift s) (var 0) (Syn.shift M) ≐ one)

ipra_subst groupCoverRule [Syn.subst_shift, Syn.shift_subst, one]

/-- Each condition uses the budget stored at its own index. -/
def conditionCovers (φ : Fm PTm 2) (t : PTm 3) (f s r K p B x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶ groupCoverRule φ t (Syn.shift f) (Syn.shift s) (Syn.shift r)
    (entry (Syn.shift B) (var 0)) (var 0) (Syn.shift p) (Syn.shift x))

ipra_subst conditionCovers [Syn.subst_shift, Syn.shift_subst]

theorem condition_cover_at (φ : Fm PTm 2) (t : PTm 3) (f s r K p B g Q x : PTm n)
    (h : Γ ⊢[PRAAx] conditionCovers φ t f s r K p B x)
    (hg : Γ ⊢[PRAAx] lt g K) (hd : Γ ⊢[PRAAx] distinct Q) (hp : Γ ⊢[PRAAx] pointPowers f r Q)
    (ht : Γ ⊢[PRAAx] satisfies t Q g p) (hx : Γ ⊢[PRAAx] allPoints φ Q x) :
    Γ ⊢[PRAAx] sourceCoverBit s Q (entry B g) ≐ one := by
  have atCondition : Γ ⊢[PRAAx] groupCoverRule φ t f s r (entry B g) g p x := by
    ipra_elim h at g with [hg] using [conditionCovers]
  ipra_elim atCondition at Q with [hd, hp, ht, hx] using [groupCoverRule, one]

theorem budget_covers_of_conditions (φ : Fm PTm 2) (t : PTm 3) (f s r P K p B x : PTm n) (hd : Γ ⊢[PRAAx] distinct P)
    (hp : Γ ⊢[PRAAx] pointPowers f r P) (ht : Γ ⊢[PRAAx] cover t P K p)
    (hx : Γ ⊢[PRAAx] allPoints φ P x) (hc : Γ ⊢[PRAAx] conditionCovers φ t f s r K p B x) :
    Γ ⊢[PRAAx] budgetCovers t s P K p B := by
  ipra_enter [hg] with [hd, hp, ht, hx, hc]
  exact condition_cover_at φ t _ _ _ _ _ _ (var 0) _ _ hc hg
    (group_distinct _ _ _ _ _ hd) (group_powers _ _ _ _ _ _ _ hp) (group_satisfies _ _ _ _ _ ht)
    (group_all_points _ _ _ _ _ _ _ hx)

theorem condition_cover_bound (φ : Fm PTm 2) (t : PTm 3) (f s r m P K p B x : PTm n)
    (hf : Γ ⊢[PRAAx] curveInput f s r m) (hd : Γ ⊢[PRAAx] distinct P) (hp : Γ ⊢[PRAAx] pointPowers f r P)
    (ht : Γ ⊢[PRAAx] cover t P K p) (hx : Γ ⊢[PRAAx] allPoints φ P x)
    (hc : Γ ⊢[PRAAx] conditionCovers φ t f s r K p B x) :
    Γ ⊢[PRAAx] le (length P) (m * budgetSum K B) :=
  assigned_bound t f s r m P K p B hf hd hp ht (budget_covers_of_conditions φ t f s r P K p B x hd hp ht hx hc)

theorem actual_condition_group_bound_closed (t : PTm 3) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (curveInput (var 0) (var 1) (var 2) (var 3) ⟶ distinct (var 4) ⟶ pointPowers (var 0) (var 2) (var 4) ⟶
      cover t (var 4) (var 5) (var 6) ⟶ budgetCovers t (var 1) (var 4) (var 5) (var 6) (var 7) ⟶
      le (length (var 4)) (var 3 * budgetSum (var 5) (var 7))) :=
  closeUniv 8 (.impI (.impI (.impI (.impI (.impI (assigned_bound t
    (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (.hyp (by simp)) (.hyp (by simp)) (.hyp (by simp)) Prf.hyp1 Prf.hyp0))))))

theorem actual_original_condition_cover_closed (φ : Fm PTm 2) (t : PTm 3) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (curveInput (var 0) (var 1) (var 2) (var 3) ⟶ distinct (var 4) ⟶ pointPowers (var 0) (var 2) (var 4) ⟶
      cover t (var 4) (length (var 6)) (var 5) ⟶ allPoints φ (var 4) (var 7) ⟶
      conditionCovers φ t (var 0) (var 1) (var 2) (length (var 6)) (var 5) (var 6) (var 7) ⟶
      le (length (var 4)) (var 3 * budgetSum (length (var 6)) (var 6))) :=
  closeUniv 8 (.impI (.impI (.impI (.impI (.impI (.impI (condition_cover_bound φ t
    (var 0) (var 1) (var 2) (var 3) (var 4) (length (var 6)) (var 5) (var 6) (var 7)
    (.hyp (by simp)) (.hyp (by simp)) (.hyp (by simp)) (.hyp (by simp)) Prf.hyp1 Prf.hyp0)))))))

end LeanProofs.IPRA.Analysis.RationalPhiAssignedCovers
