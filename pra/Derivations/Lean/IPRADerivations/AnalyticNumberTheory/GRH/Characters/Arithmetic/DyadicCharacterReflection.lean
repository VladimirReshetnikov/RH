import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.DyadicCharacterPrefix
import IPRADerivations.Foundations.EliminationDegree

/-!
# Reading negative numerators as a periodic window

A prefix of length `N` of the reflected residue sequence uses the natural
representatives `m(N+1)-(i+1)` for `i<N`. Reversing the finite index set
reads the same terms in the forward window starting at `m(N+1)-N`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicCharacterReflection

open_ipra
open DyadicCharacterIntervals (window windowAbs)
open LeanProofs.IPRA.Permutation (FS inst2_FS invAll retAll prod_perm_bounded)
open LeanProofs.IPRA.Foundations.EliminationDegree (expB exp_inj FS_exp prod_exp)
open AbsDiff (absd absd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first representative in the forward window. -/
abbrev start (N m : PTm n) : PTm n := monus (m*succ N) N

private abbrev reverseIndex : PTm 2 := monus (fstT (var 1)) (succ (var 0))

private theorem reverse_at (N m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 reverseIndex i (pairT N (pairT m x)) ≐ monus N (succ i) := by
  simp only [reverseIndex, inst2, PTm.subst_monus, subst_fstT, PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMonus (fst_pair _ _) (.eqRefl _)

private theorem reverse_at_bounded (N m x i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    let w := pairT N (pairT m x)
    Γ ⊢[PRAAx] lt (inst2 reverseIndex i w) N ⋏
      (inst2 reverseIndex (inst2 reverseIndex i w) w ≐ i) := by
  intro w
  let j := monus N (succ i)
  have ej := reverse_at (Γ := Γ) N m x i
  have live := lt_congr ej.eqSymm (.eqRefl N) (Common.monus_succ_lt N i hi)
  have back := (reverse_at N m x (inst2 reverseIndex i w)).eqTrans
    (congrMonus (.eqRefl N) (congrSucc ej))
  have restored : Γ ⊢[PRAAx] N ≐ succ j+i := by
    change Γ ⊢[PRAAx] N ≐ succ (monus N (succ i))+i
    ipra_lc natEq (eq_add_of_le hi)
  exact .andI live (back.eqTrans (Common.monus_of_eq restored))

private def forwardBody (f : PTm 2) : PTm 2 :=
  inst2 (perB f) (start (fstT (var 1)) (fstT (sndT (var 1)))+var 0) (sndT (var 1))

/-- The reflected periodic body, with parameter `⟨N,⟨m,x⟩⟩`. -/
def reflectedBody (f : PTm 2) : PTm 2 :=
  inst2 (perB f) (monus (fstT (sndT (var 1))*succ (fstT (var 1))) (succ (var 0))) (sndT (var 1))

private theorem forward_at (f : PTm 2) (N m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (forwardBody f) i (pairT N (pairT m x)) ≐
      inst2 (perB f) (start N m+i) (pairT m x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT N (pairT m x)] (forwardBody f) ≐ _
  simp only [forwardBody, start, subst_inst2, subst_fstT, subst_sndT, PTm.subst_add,
    PTm.subst_monus, PTm.subst_mul, PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) N (pairT m x)
  have top := fst_pair (Γ := Γ) N (pairT m x)
  exact congrInst2 (perB f) (congrAdd (congrMonus
    (congrMul ((congrFst tail).eqTrans (fst_pair m x)) (congrSucc top)) top) (.eqRefl i)) tail

private theorem reflected_periodic_at (f : PTm 2) (N m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (reflectedBody f) i (pairT N (pairT m x)) ≐
      inst2 (perB f) (monus (m*succ N) (succ i)) (pairT m x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT N (pairT m x)] (reflectedBody f) ≐ _
  simp only [reflectedBody, subst_inst2, subst_fstT, subst_sndT, PTm.subst_monus, PTm.subst_mul,
    PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) N (pairT m x)
  have top := fst_pair (Γ := Γ) N (pairT m x)
  exact congrInst2 (perB f) (congrMonus
    (congrMul ((congrFst tail).eqTrans (fst_pair m x)) (congrSucc top)) (.eqRefl _)) tail

/-- Read the character at the chosen nonnegative representative of a negative index. -/
theorem reflected_at (f : PTm 2) (N m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (reflectedBody f) i (pairT N (pairT m x)) ≐
      inst2 f (rem (monus (m*succ N) (succ i)) m) x :=
  (reflected_periodic_at f N m x i).eqTrans (perB_at f _ m x)

private theorem reverse_address (N m i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] monus (m*succ N) (succ i) ≐ start N m+monus N (succ i) := by
  have room : Γ ⊢[PRAAx] le N (m*succ N) := by ipra_le! with [hm]
  have first := eq_add_of_le room
  have second := eq_add_of_le hi
  exact Common.monus_of_eq (by dsimp only [start]; ipra_lc natEq first + natEq second)

/-- The reflected index plus the original positive index is zero modulo `m`. -/
theorem reflected_residue (N m i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (monus (m*succ N) (succ i)+succ i) m ≐ zero := by
  have room : Γ ⊢[PRAAx] le N (m*succ N) := by ipra_le! with [hm]
  have split := eq_add_of_le (le_trans hi room)
  have numerator : Γ ⊢[PRAAx] monus (m*succ N) (succ i)+succ i ≐ zero+m*succ N := by
    ipra_lc -natEq split
  exact (congrAp2 remF numerator (.eqRefl m)).eqTrans
    ((rem_add_mul' (Common.pos_of_one_le hm)).eqTrans (rem_zero m))

private theorem reflected_sum (f : PTm 2) (N m x : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ap2 (sumF (reflectedBody f)) N (pairT N (pairT m x)) ≐
      window (perB f) (start N m) N (pairT m x) := by
  let w := pairT N (pairT m x)
  have swap : Γ ⊢[PRAAx] invAll reverseIndex reverseIndex N w := by
    unfold invAll
    ipra_enter [hi] using [w, subst_pairT]
    exact reverse_at_bounded (Syn.shift N) (Syn.shift m) (Syn.shift x) (var 0) hi
  have range : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 reverseIndex (var 0) (Syn.shift w)) (Syn.shift N)) := by
    ipra_enter [hi] using [w, subst_pairT]
    exact (reverse_at_bounded (Syn.shift N) (Syn.shift m) (Syn.shift x) (var 0) hi).andE₁
  have back : Γ ⊢[PRAAx] retAll reverseIndex reverseIndex N w := by
    unfold retAll
    ipra_enter [hi] using [w, subst_pairT]
    exact (reverse_at_bounded (Syn.shift N) (Syn.shift m) (Syn.shift x) (var 0) hi).andE₂
  have agree : Γ ⊢[PRAAx] ap2 (sumF (reflectedBody f)) N w ≐
      ap2 (sumF (FS (forwardBody f) reverseIndex)) N w := by
    refine sum_congr_bounded _ _ _ _ N ?_
    ipra_enter [hi] with [hm] using [w, subst_pairT]
    let A := Syn.shift N
    let M := Syn.shift m
    let X := Syn.shift x
    let i : PTm (n+1) := var 0
    rw [inst2_FS]
    have address := (reverse_address A M i hm hi).eqTrans
      (congrAdd (.eqRefl (start A M)) (reverse_at A M X i).eqSymm)
    exact (reflected_periodic_at f A M X i).eqTrans
      ((congrInst2 (perB f) address (.eqRefl _)).eqTrans (forward_at f A M X _).eqSymm)
  have product := prod_perm_bounded (F := expB (forwardBody f)) range swap back
  rw [FS_exp] at product
  have reindex := exp_inj ((prod_exp (FS (forwardBody f) reverseIndex) N w).eqSymm.eqTrans
    (product.eqTrans (prod_exp (forwardBody f) N w)))
  refine agree.eqTrans (reindex.eqTrans ?_)
  refine sum_congr_bounded _ _ _ _ N ?_
  ipra_enter [_hi] using [w, start, subst_pairT]
  exact (forward_at f (Syn.shift N) (Syn.shift m) (Syn.shift x) (var 0)).eqTrans
    (inst2_offB_pair (perB f) _ _ _).eqSymm

/-- Reflecting a periodic character prefix is exactly a change of its starting point. -/
theorem reflected_magnitude (f g : PTm 2) (N m x : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] absd (ap2 (sumF (reflectedBody f)) N (pairT N (pairT m x)))
        (ap2 (sumF (reflectedBody g)) N (pairT N (pairT m x))) ≐
      windowAbs (perB f) (perB g) (start N m) N (pairT m x) :=
  absd_congr (reflected_sum f N m x hm) (reflected_sum g N m x hm)

#print axioms reflected_residue
#print axioms reflected_magnitude

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicCharacterReflection
