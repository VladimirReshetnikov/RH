import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedMeshFloorGoal

/-!
# Modulus one has no retained character

`GeneratedExponentTables.count q` is the number of retained codes of nonprincipal Dirichlet
characters modulo `q`: the raw codes below `(φ(q)+1)^q` that pass the four tests of
`RawCharacterVerifier.validitySyntax`. Two of the tests are

* the identity test: the digit of the code at the residue `1 mod q` is `1`;
* the nonprincipal witness: some residue `i < q` has a digit greater than `1`.

At `q = 1` the residue `1 mod 1` is `0` and the only residue `i < 1` is `0`, so the two tests
contradict each other. Hence no index is below `count 1`, in iPRA, for every context:

* `no_character_at_one`: `i < count 1` derives every formula;
* `count_one`: `count 1 = 0`.

The retained inputs of the report side are stated in the context of a retained slot, which
contains the hypothesis `b < count q` on the retained ordinal `b` (`var 0`). At `q = 1` that
context is contradictory, so the retained inputs hold for every context `Γ` and all terms `N`, `y`:

* `no_slot_at_one`: the slot context at `q = 1` derives every formula;
* `slot_goal_at_one`: `CompletionPointwise.RetainedSlotGoal Γ N y 1`;
* `mesh_floor_at_one`: `RetainedMeshFloorGoal.RetainedMeshFloor Γ N y 1`;
* `retained_report_at_one`: the retained scan `remainingOutsideWideOrdinate N y 1`.

Nothing is assumed: the module has no hypothesis.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHEndpointCharacters

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open CompletionPointwise (RetainedSlotGoal retained_of_slots)
open GeneratedExponentTables (count rawAt retained_validity)
open RawCharacterVerifier (validitySyntax)
open RawExponentTableProgram (rawDigit totientT)
open RetainedCountedMarginContext (slotContext)
open RetainedMeshFloorGoal (RetainedMeshFloor)
open RetainedStrictLeftReport (remainingOutsideWideOrdinate)
open RightGridVertexMargin (liftGrid)

variable {n : ℕ}

/-- The digit of a raw code depends on the residue up to derivable equality. -/
private theorem digit_congr {Γ : List (Fm PTm n)} (raw h : PTm n) {i j : PTm n}
    (e : Γ ⊢[PRAAx] i ≐ j) : Γ ⊢[PRAAx] rawDigit raw h i ≐ rawDigit raw h j := by
  ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl raw, .eqRefl h, e]

/-- The only index below the shifted bound one is zero. -/
private theorem index_zero {Δ : List (Fm PTm (n+1))} {x : PTm (n+1)}
    (b : Δ ⊢[PRAAx] lt x (Syn.shift (succ zero : PTm n))) : Δ ⊢[PRAAx] x ≐ zero := by
  have b' : Δ ⊢[PRAAx] lt x (succ zero) := by
    simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using b
  exact le_antisymm (Order.le_of_lt_succ b') (zero_le _)

/-- The bound on the digit at the residue zero, read under the binder of the witness. -/
private theorem shift_digit_bound {Δ : List (Fm PTm (n+1))} (raw h : PTm n)
    (w : Δ ⊢[PRAAx] lt (succ zero) (rawDigit (Syn.shift raw) (Syn.shift h) zero)) :
    Δ ⊢[PRAAx] Fm.shift (lt (succ zero) (rawDigit raw h zero)) := by
  simpa only [Fm.shift, subst_lt, Syn.shift, RawExponentTableProgram.subst_rawDigit,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using w

/-- **No retained character at modulus one.** An index below `count 1` gives a raw code whose digit
at the residue `0` is `1` (identity test) and greater than `1` (nonprincipal witness). -/
theorem no_character_at_one {Γ : List (Fm PTm n)} (φ : Fm PTm n) (i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (count one)) : Γ ⊢[PRAAx] φ := by
  let raw := rawAt (one : PTm n) i
  let h := totientT (one : PTm n)
  have valid : Γ ⊢[PRAAx] formula (validitySyntax raw one h) := retained_validity one i hi
  have identity : Γ ⊢[PRAAx] rawDigit raw h (rem one one) ≐ one := valid.andE₁
  have witness : Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift (succ zero : PTm n)) ⋏
      lt (succ zero) (rawDigit (Syn.shift raw) (Syn.shift h) (var 0))) := valid.andE₂.andE₂.andE₂
  have unit : Γ ⊢[PRAAx] rawDigit raw h zero ≐ one :=
    (digit_congr raw h (AnalyticNumberTheory.Euler.rem_one one)).eqSymm.eqTrans identity
  have large : Γ ⊢[PRAAx] lt (succ zero) (rawDigit raw h zero) := by
    refine Prf.exE witness (shift_digit_bound raw h ?_)
    have body : ((lt (var 0) (Syn.shift (succ zero : PTm n)) ⋏
        lt (succ zero) (rawDigit (Syn.shift raw) (Syn.shift h) (var 0))) :: Γ.map Fm.shift)
        ⊢[PRAAx] (lt (var 0) (Syn.shift (succ zero : PTm n)) ⋏
          lt (succ zero) (rawDigit (Syn.shift raw) (Syn.shift h) (var 0))) := Prf.hyp0
    exact lt_congr (.eqRefl _) (digit_congr _ _ (index_zero body.andE₁)) body.andE₂
  exact lt_irrefl one φ (lt_congr (.eqRefl _) unit large)

/-- **`count 1 = 0`.** -/
theorem count_one {Γ : List (Fm PTm n)} : Γ ⊢[PRAAx] count (one : PTm n) ≐ zero :=
  .orE (zero_or_succ (count one)) Prf.hyp0
    (no_character_at_one _ zero (Common.one_le_of_pos Prf.hyp0))

/-- The slot bound of the slot context at modulus one, in the variables of that context. -/
private theorem lift_count_one :
    Syn.shift (count (liftGrid (one : PTm n))) = count (one : PTm (n+3)) := by
  simp only [liftGrid, Syn.shift, GeneratedExponentTables.subst_count,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- **The slot context at modulus one is contradictory.** -/
theorem no_slot_at_one {Γ : List (Fm PTm n)} (N y : PTm n) (φ : Fm PTm (n+3)) :
    slotContext Γ N y one ⊢[PRAAx] φ := by
  have slot : slotContext Γ N y one ⊢[PRAAx]
      lt (var 0) (Syn.shift (count (liftGrid (one : PTm n)))) := Prf.hyp0
  have live : slotContext Γ N y one ⊢[PRAAx] lt (var 0) (count one) :=
    lift_count_one (n := n) ▸ slot
  exact no_character_at_one φ (var 0) live

/-- **The retained per-slot contract at modulus one.** -/
theorem slot_goal_at_one {Γ : List (Fm PTm n)} (N y : PTm n) : RetainedSlotGoal Γ N y one :=
  no_slot_at_one N y _

/-- **The retained mesh floor at modulus one.** -/
theorem mesh_floor_at_one {Γ : List (Fm PTm n)} (N y : PTm n) : RetainedMeshFloor Γ N y one :=
  no_slot_at_one N y _

/-- **The retained scan at modulus one.** -/
theorem retained_report_at_one {Γ : List (Fm PTm n)} (N y : PTm n) :
    Γ ⊢[PRAAx] remainingOutsideWideOrdinate N y one :=
  retained_of_slots N y one (slot_goal_at_one N y)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHEndpointCharacters
