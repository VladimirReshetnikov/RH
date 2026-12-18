import IPRADerivations.Algebra.DividedPowers.TableProductLength
import IPRADerivations.Algebra.DividedPowers.TablePowerRule
import IPRADerivations.Algebra.DividedPowers.TablePrefix
import IPRADerivations.Algebra.FiniteSeries.Convolution
import IPRADerivations.Foundations.SequencePrefixRules

/-! # A table with constant term one and a prescribed logarithmic derivative

For every divided-power table `a` there is a table `Z` with `Z(0) = 1` and
`Z′ = a·Z` (`table_log_derivative_exists`). With `a = h′` this is an exponential of
`h` (`table_exp_exists`). Theorems on theta quotients take such tables as
hypotheses; this gives them for every right-hand side.

The table is built by Picard iteration, which needs no division:

* `tableCons N x A`: the table with constant term `x` whose entry `i+1` is
  entry `i` of `A`;
* `tablePicard q F R S N a m`: the iterates `Z₀ = 1`, `Z_{m+1} = 1 + ∫ a·Z_m`,
  where the integral shifts the entries up;
* `table_picard_stable`: `Z_{m+1}` and `Z_m` have the same entries of index at
  most `m`, because entry `i` of a product reads entries of index at most `i`
  of the factors. Induction in iPRA on `m`.

After `N + 1` iterations at length `N + 1` the equation holds on the first `N`
rows. Neither the length nor the modulus needs a numeral bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at
  same_through_refl same_through_symm)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def consData (x A : PTm n) := pairT x A
omit [Coefficients] in
ipra_subst consData

def consBody : PTm 2 :=
  select (sg (var 0)) (fstT (var 1)) (entry (sndT (var 1)) (pred (var 0)))

/-- The table with constant term `x` whose entry `i+1` is entry `i` of `A`. -/
def tableCons (N x A : PTm n) := sequence consBody N (consData x A)
omit [Coefficients] in
ipra_subst tableCons [subst_sequence,subst_consData]

omit [Coefficients] in
private theorem cons_at (x A i : PTm n) :
    Γ ⊢[PRAAx] inst2 consBody i (consData x A) ≐ select (sg i) x (entry A (pred i)) := by
  ipra_eval [consBody,consData,subst_select,subst_entry,sg,pred]

omit [Coefficients] in
theorem table_cons_zero (N x A : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] entry (tableCons N x A) zero ≐ x :=
  (sequence_decode consBody (i := zero) hN).eqTrans
    ((cons_at _ _ _).eqTrans (select_zero _ _ _ sg_zero))

omit [Coefficients] in
theorem table_cons_succ (N x A i : PTm n) (hi : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] entry (tableCons N x A) (succ i) ≐ entry A i :=
  (sequence_decode consBody hi).eqTrans
    ((cons_at _ _ _).eqTrans ((select_one _ _ _ (sg_succ i)).eqTrans
      (entry_congr (.eqRefl A) (pred_succ i))))

private def picardStart : PTm 1 :=
  let a := fstT (fstT (var 0))
  let b := sndT (fstT (var 0))
  jetUnit (fstT a) (sndT a) (fstT b) (sndT b) (fstT (sndT (var 0)))

private def picardStep : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  tableCons (fstT c) (coeffUnit (fstT a) (sndT a) (fstT b) (sndT b))
    (tableMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 1))

/-- The `m`-th Picard iterate for `Z′ = a·Z`, `Z(0) = 1`, at length `N`. -/
def tablePicard (q F R S N a m : PTm n) :=
  ap2 (rec2 picardStart picardStep) m (productData q F R S N a)
omit [Coefficients] in
ipra_subst tablePicard [subst_ap2,subst_productData]

theorem table_picard_zero (q F R S N a : PTm n) :
    Γ ⊢[PRAAx] tablePicard q F R S N a zero ≐ jetUnit q F R S N := by
  refine (rec2_zero picardStart picardStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 picardStart (productData q F R S N a) ≐ _
  ipra_eval [inst1,picardStart,productData,subst_jetUnit]

theorem table_picard_succ (q F R S N a m : PTm n) :
    Γ ⊢[PRAAx] tablePicard q F R S N a (succ m) ≐
      tableCons N (coeffUnit q F R S) (tableMul q F R S N a (tablePicard q F R S N a m)) := by
  refine (rec2_succ picardStart picardStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 picardStep m (tablePicard q F R S N a m) (productData q F R S N a) ≐ _
  ipra_eval [picardStep,productData,subst_tableMul,subst_tableCons,subst_coeffUnit]

theorem table_picard_succ_zero (q F R S N a m : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] entry (tablePicard q F R S N a (succ m)) zero ≐ coeffUnit q F R S :=
  (entry_congr (table_picard_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (table_cons_zero _ _ _ hN)

theorem table_picard_succ_succ (q F R S N a m i : PTm n) (hi : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] entry (tablePicard q F R S N a (succ m)) (succ i) ≐
      entry (tableMul q F R S N a (tablePicard q F R S N a m)) i :=
  (entry_congr (table_picard_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (table_cons_succ _ _ _ _ hi)

private def picardStable (X Y N m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (var 0) (Syn.shift m) ⟶
    entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0))
omit [Coefficients] in
ipra_subst picardStable [subst_entry,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
private theorem picard_stable_at {X Y N m i : PTm n} (h : Γ ⊢[PRAAx] picardStable X Y N m)
    (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] le i m) : Γ ⊢[PRAAx] entry X i ≐ entry Y i := by
  ipra_elim h at i with [hi,hl] using [picardStable,subst_entry]

omit [Coefficients] in
private theorem picard_stable_through {X Y N m i : PTm n} (h : Γ ⊢[PRAAx] picardStable X Y N m)
    (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] le i m) : Γ ⊢[PRAAx] sameThrough X Y i := by
  unfold sameThrough
  ipra_enter [hk] with [h,hi,hl] using [subst_picardStable]
  exact picard_stable_at h (lt_of_le_of_lt hk hi) (le_trans hk hl)

private theorem picard_stable_base_at (q F R S N a i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] le i zero) :
    Γ ⊢[PRAAx] entry (tablePicard q F R S N a (succ zero)) i ≐
      entry (tablePicard q F R S N a zero) i := by
  have hN : Γ ⊢[PRAAx] le one N := le_trans (Common.one_le_succ i) hi
  ipra_cases (zero_or_succ i) as [z,s] with [hi,hl,hN]
  · exact (entry_congr (.eqRefl _) z).eqTrans
      ((table_picard_succ_zero _ _ _ _ _ _ _ hN).eqTrans
        (((entry_congr (table_picard_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans
          (jet_unit_at_zero _ _ _ _ _ hN)).eqSymm.eqTrans (entry_congr (.eqRefl _) z).eqSymm))
  · exact lt_zero_absurd _ (le_congr s (.eqRefl _) hl)

private theorem picard_stable_step_at (q F R S N a m i : PTm n)
    (ih : Γ ⊢[PRAAx] picardStable (tablePicard q F R S N a (succ m))
      (tablePicard q F R S N a m) N m)
    (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] le i (succ m)) :
    Γ ⊢[PRAAx] entry (tablePicard q F R S N a (succ (succ m))) i ≐
      entry (tablePicard q F R S N a (succ m)) i := by
  have hN : Γ ⊢[PRAAx] le one N := le_trans (Common.one_le_succ i) hi
  ipra_cases (zero_or_succ i) as [z,s] with [ih,hi,hl,hN]
  · exact (entry_congr (.eqRefl _) z).eqTrans
      ((table_picard_succ_zero _ _ _ _ _ _ _ hN).eqTrans
        ((table_picard_succ_zero _ _ _ _ _ _ _ hN).eqSymm.eqTrans
          (entry_congr (.eqRefl _) z).eqSymm))
  · have hs := lt_congr s (.eqRefl _) hi
    have hp := Common.le_of_lt_succ (le_congr s (.eqRefl _) hl)
    have hpN := le_trans (le_succ_self (succ (pred i))) hs
    have same := table_mul_agree q F R S N N a (tablePicard q F R S N a (succ m)) a
      (tablePicard q F R S N a m) (pred i) hpN hpN (same_through_refl a (pred i))
      (picard_stable_through ih hpN hp)
    refine (entry_congr (.eqRefl _) s).eqTrans (Prf.eqTrans ?_ (entry_congr (.eqRefl _) s).eqSymm)
    exact (table_picard_succ_succ _ _ _ _ _ _ _ _ hs).eqTrans
      ((same_through_at same (le_refl _)).eqTrans
        (table_picard_succ_succ _ _ _ _ _ _ _ _ hs).eqSymm)

private theorem picard_stable_zero (q F R S N a : PTm n) :
    Γ ⊢[PRAAx] picardStable (tablePicard q F R S N a (succ zero)) (tablePicard q F R S N a zero)
      N zero := by
  unfold picardStable
  ipra_enter [hi,hl] using [subst_tablePicard]
  exact picard_stable_base_at _ _ _ _ _ _ _ hi hl

private theorem picard_stable_succ (q F R S N a m : PTm n)
    (ih : Γ ⊢[PRAAx] picardStable (tablePicard q F R S N a (succ m))
      (tablePicard q F R S N a m) N m) :
    Γ ⊢[PRAAx] picardStable (tablePicard q F R S N a (succ (succ m)))
      (tablePicard q F R S N a (succ m)) N (succ m) := by
  unfold picardStable
  ipra_enter [hi,hl] with [ih] using [subst_picardStable,subst_tablePicard]
  exact picard_stable_step_at _ _ _ _ _ _ _ _ ih hi hl

private theorem picard_stable_all (q F R S N a m : PTm n) :
    Γ ⊢[PRAAx] picardStable (tablePicard q F R S N a (succ m)) (tablePicard q F R S N a m)
      N m := by
  ipra_binduct m using [subst_picardStable,subst_tablePicard]
  · exact picard_stable_zero _ _ _ _ _ _
  · ipra_step [ih] using [subst_picardStable,subst_tablePicard]
    exact picard_stable_succ _ _ _ _ _ _ _ ih

/-- Consecutive iterates have the same entries of index at most `m`. -/
theorem table_picard_stable (q F R S N a m i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hl : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] entry (tablePicard q F R S N a (succ m)) i ≐
      entry (tablePicard q F R S N a m) i :=
  picard_stable_at (picard_stable_all q F R S N a m) hi hl

/-- Consecutive iterates agree through every index at most `m` below the length. -/
theorem table_picard_stable_through (q F R S N a m i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hl : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] sameThrough (tablePicard q F R S N a (succ m)) (tablePicard q F R S N a m) i :=
  picard_stable_through (picard_stable_all q F R S N a m) hi hl

/-- The linear equation on the first `N` rows, for the iterate `N + 1` at length `N + 1`. -/
theorem table_picard_equation_at (q F R S N a i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (tableDiff N (tablePicard q F R S (succ N) a (succ N))) i ≐
      entry (tableMul q F R S N a (tablePicard q F R S (succ N) a (succ N))) i := by
  have hiM : Γ ⊢[PRAAx] lt i (succ N) := le_trans hi (le_succ_self N)
  have hsi : Γ ⊢[PRAAx] lt (succ i) (succ N) := Common.succ_le_succ hi
  have hle : Γ ⊢[PRAAx] le i N := Common.le_of_lt_succ hiM
  have same := table_mul_agree q F R S (succ N) N a (tablePicard q F R S (succ N) a N) a
    (tablePicard q F R S (succ N) a (succ N)) i hiM hi (same_through_refl a i)
    (same_through_symm (table_picard_stable_through q F R S (succ N) a N i hiM hle))
  exact (table_diff_at _ _ _ hi).eqTrans
    ((table_picard_succ_succ q F R S (succ N) a N i hsi).eqTrans
      (same_through_at same (le_refl i)))

variable (c : TableContext Γ)

/-- For every table `a` there is a table `Z` with constant term one and `Z′ = a·Z`. -/
theorem table_log_derivative_exists (a : PTm n) :
    ∃ Z : PTm n, (Γ ⊢[PRAAx] entry Z zero ≐ coeffUnit c.q c.F c.R c.S) ∧
      slope c Z = ofTable c a * ofTable c Z := by
  refine ⟨tablePicard c.q c.F c.R c.S (succ c.N) a (succ c.N),
    table_picard_succ_zero _ _ _ _ _ _ _ (Common.one_le_succ _), ?_⟩
  unfold slope
  rw [← of_table_mul]
  refine of_table_prefix c _ _ ?_
  ipra_enter [hi] using [subst_tableDiff,subst_tablePicard,subst_tableMul,subst_entry]
  exact table_picard_equation_at _ _ _ _ _ _ _ hi

/-- An exponential: for every table `h` there is a table `Z` with constant term one and
`Z′ = h′·Z`. -/
theorem table_exp_exists (h : PTm n) :
    ∃ Z : PTm n, (Γ ⊢[PRAAx] entry Z zero ≐ coeffUnit c.q c.F c.R c.S) ∧
      slope c Z = slope c h * ofTable c Z :=
  table_log_derivative_exists c (tableDiff c.N h)

#print axioms table_cons_zero
#print axioms table_cons_succ
#print axioms table_picard_zero
#print axioms table_picard_succ
#print axioms table_picard_stable
#print axioms table_picard_stable_through
#print axioms table_picard_equation_at
#print axioms table_log_derivative_exists
#print axioms table_exp_exists

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
