import IPRADerivations.DiophantineNumberTheory.MinkowskiPigeonhole
import IPRADerivations.Core.CongruenceTactic

/-!
# A candidate that no item of a finite list hits

`test : PTm 2` is a program of an item index `k` (variable `0`) and a pair `(D, a)` (variable `1`) of
a datum `D` and a candidate `a`. Item `k` *hits* the candidate `a` if `test(k, (D, a)) = 0`.

* `hitIndex test N D a`: the first item `k < N` that hits `a`, or `N` if there is none (bounded
  search).
* `mark test N D`: the first candidate `a ≤ N` that no item below `N` hits, or `N + 1` if there is
  none (bounded search over the `N + 1` candidates `0, …, N`).
* `mark_in_range`: `mark test N D ≤ N`.
* `mark_away`: no item `k < N` hits the candidate `mark test N D`.

Both statements are derivations in an arbitrary context for arbitrary terms `N`, `D`. They have one
hypothesis, `sep`: no item hits two different candidates, that is, for all terms `i`, `j`, `k` the
context derives `i < j → test(k, (D, i)) = 0 → test(k, (D, j)) = 0 → ⊥`. The proof is the pigeonhole
principle (`MinkowskiPigeonhole.bounded_collision`): if every candidate `a ≤ N` were hit, the map
`a ↦ hitIndex test N D a` would send `N + 1` candidates to indices below `N`, two candidates would
have the same first hit, and that item would hit both.

The module does not prove `sep` for any test; it is an explicit argument.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SideMarksSearch

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiPigeonhole (prefixRange bounded_collision first second)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first item below `N` that hits the candidate `a`, or `N` if there is none. -/
def hitIndex (test : PTm 2) (N D a : PTm n) : PTm n := Search.mu test N (pairT D a)

@[simp] theorem subst_hitIndex {k : ℕ} (τ : Fin n → PTm k) (test : PTm 2) (N D a : PTm n) :
    Syn.subst τ (hitIndex test N D a) =
      hitIndex test (Syn.subst τ N) (Syn.subst τ D) (Syn.subst τ a) := by
  simp only [hitIndex, Search.mu, subst_ap2, subst_pairT]

theorem hit_index_le (test : PTm 2) (N D a : PTm n) : Γ ⊢[PRAAx] le (hitIndex test N D a) N :=
  (Search.search_spec (Γ := Γ) (f := test) N zero (pairT D a)).andE₁

/-- If the search stops below `N`, the item it returns hits the candidate. -/
theorem hit_index_hit (test : PTm 2) (N D a : PTm n)
    (h : Γ ⊢[PRAAx] lt (hitIndex test N D a) N) :
    Γ ⊢[PRAAx] inst2 test (hitIndex test N D a) (pairT D a) ≐ zero :=
  (Search.search_spec (Γ := Γ) (f := test) N zero (pairT D a)).andE₂.andE₁.impE h

private def selectBody (test : PTm 2) : PTm 2 :=
  monus one (eqb (hitIndex test (fstT (var 1)) (sndT (var 1)) (var 0)) (fstT (var 1)))

/-- The first candidate `a ≤ N` that no item below `N` hits, or `N + 1` if there is none. -/
def mark (test : PTm 2) (N D : PTm n) : PTm n := Search.mu (selectBody test) (succ N) (pairT N D)

@[simp] theorem subst_mark {k : ℕ} (τ : Fin n → PTm k) (test : PTm 2) (N D : PTm n) :
    Syn.subst τ (mark test N D) = mark test (Syn.subst τ N) (Syn.subst τ D) := by
  simp only [mark, Search.mu, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ]

private theorem select_body_at (test : PTm 2) (N D a : PTm n) :
    Γ ⊢[PRAAx] inst2 (selectBody test) a (pairT N D) ≐ monus one (eqb (hitIndex test N D a) N) := by
  simp only [selectBody, inst2, eqb, subst_hitIndex, subst_fstT, subst_sndT,
    PTm.subst_monus, PTm.subst_add, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (monus one (eqb (hitIndex test (var 0) (var 1) (var 2)) (var 0)) : PTm 3)
    with [fst_pair N D, snd_pair N D, .eqRefl a]
    using [eqb, subst_hitIndex]

private theorem hit_before_mark (test : PTm 2) (N D a : PTm n)
    (below : Γ ⊢[PRAAx] lt a (mark test N D)) :
    Γ ⊢[PRAAx] lt (hitIndex test N D a) N := by
  have spec := Search.search_spec (Γ := Γ) (f := selectBody test) (succ N) a (pairT N D)
  have rejected := spec.andE₂.andE₂.impE below
  refine .orE (lt_or_eq_of_le (hit_index_le test N D a)) Prf.hyp0 ?_
  have equal : (hitIndex test N D a ≐ N) :: Γ ⊢[PRAAx] hitIndex test N D a ≐ N := Prf.hyp0
  have zeroTest := (congrMonus (.eqRefl one) (eqb_of_eq equal)).eqTrans (monus_self one)
  exact .botE _ (rejected.wk.impE ((select_body_at test N D a).wk.eqTrans zeroTest))

private theorem hit_of_failed_search (test : PTm 2) (N D a : PTm n)
    (hf : Γ ⊢[PRAAx] mark test N D ≐ succ N) (ha : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] lt (hitIndex test N D a) N :=
  hit_before_mark test N D a (lt_congr (.eqRefl _) hf.eqSymm (Order.lt_succ_of_le ha))

private def colorBody (test : PTm 2) : PTm 2 :=
  hitIndex test (fstT (var 1)) (sndT (var 1)) (var 0)

private def colorF (test : PTm 2) : PR 2 := PTm.toPR (colorBody test)

private theorem color_at (test : PTm 2) (N D a : PTm n) :
    Γ ⊢[PRAAx] ap2 (colorF test) a (pairT N D) ≐ hitIndex test N D a := by
  refine (show Γ ⊢[PRAAx] ap2 (colorF test) a (pairT N D) ≐ inst2 (colorBody test) a (pairT N D) from by
    simpa only [colorF, ap2, inst2] using toPR_eq (Γ := Γ) (colorBody test) ![a, pairT N D]).eqTrans ?_
  simp only [colorBody, inst2, subst_hitIndex, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (hitIndex test (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair N D, snd_pair N D, .eqRefl a] using [subst_hitIndex]

private theorem bad_color_prefix (test : PTm 2) (N D : PTm n)
    (hf : Γ ⊢[PRAAx] mark test N D ≐ succ N) :
    Γ ⊢[PRAAx] prefixRange (colorF test) N (pairT N D) := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := le i (Syn.shift N) :: Γ.map Fm.shift
  have fail : Δ ⊢[PRAAx] mark test (sh N) (sh D) ≐ succ (sh N) := by
    simpa only [Δ, sh, Fm.shift, Fm.subst_eq, Syn.shift, mark, Search.mu, subst_ap2, subst_pairT,
      ConciseIPRA.PTm.subst_succ] using hf.shift.wk
  have bound : Δ ⊢[PRAAx] le i (sh N) := Prf.hyp0
  have within := hit_of_failed_search test (sh N) (sh D) i fail bound
  simpa only [Δ, sh, i, Syn.shift, subst_pairT] using
    lt_congr (color_at test (sh N) (sh D) i).eqSymm (.eqRefl _) within

/-- One of the candidates `0, …, N` is hit by no item below `N`, if no item hits two candidates. -/
theorem mark_in_range (test : PTm 2) (N D : PTm n)
    (sep : ∀ i j k : PTm n, Γ ⊢[PRAAx] lt i j ⟶ (inst2 test k (pairT D i) ≐ zero) ⟶
      (inst2 test k (pairT D j) ≐ zero) ⟶ Fm.bot) :
    Γ ⊢[PRAAx] le (mark test N D) N := by
  have spec := Search.search_spec (Γ := Γ) (f := selectBody test) (succ N) zero (pairT N D)
  refine .orE (lt_or_eq_of_le spec.andE₁) (Order.le_of_lt_succ Prf.hyp0) ?_
  let Δ := (mark test N D ≐ succ N) :: Γ
  have failure : Δ ⊢[PRAAx] mark test N D ≐ succ N := Prf.hyp0
  have firstBad := hit_of_failed_search test N D zero failure (zero_le _)
  have positive : Δ ⊢[PRAAx] le one N := le_trans (zero_lt_succ _) firstBad
  let f := colorF test
  let data := pairT N D
  let i := first f N data
  let j := second f N data
  have found := bounded_collision f N data positive (bad_color_prefix test N D failure)
  have order : Δ ⊢[PRAAx] lt i j := found.andE₁
  have hj : Δ ⊢[PRAAx] le j N := found.andE₂.andE₁
  have hi : Δ ⊢[PRAAx] le i N := le_trans (le_of_lt order) hj
  have e : Δ ⊢[PRAAx] hitIndex test N D i ≐ hitIndex test N D j :=
    (color_at (Γ := Δ) test N D i).eqSymm.eqTrans (found.andE₂.andE₂.eqTrans (color_at test N D j))
  have hitI := hit_index_hit test N D i (hit_of_failed_search test N D i failure hi)
  have hitJ := hit_index_hit test N D j (hit_of_failed_search test N D j failure hj)
  have hitI' : Δ ⊢[PRAAx] inst2 test (hitIndex test N D j) (pairT D i) ≐ zero :=
    (congrInst2 test e.eqSymm (.eqRefl (pairT D i))).eqTrans hitI
  exact .botE _ ((((sep i j (hitIndex test N D j)).wk.impE order).impE hitI').impE hitJ)

/-- No item below `N` hits the selected candidate. -/
theorem mark_away (test : PTm 2) (N D k : PTm n)
    (sep : ∀ i j k : PTm n, Γ ⊢[PRAAx] lt i j ⟶ (inst2 test k (pairT D i) ≐ zero) ⟶
      (inst2 test k (pairT D j) ≐ zero) ⟶ Fm.bot)
    (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] neg (inst2 test k (pairT D (mark test N D)) ≐ zero) := by
  let a := mark test N D
  have outer := Search.search_spec (Γ := Γ) (f := selectBody test) (succ N) zero (pairT N D)
  have zeroTest := outer.andE₂.andE₁.impE (Order.lt_succ_of_le (mark_in_range test N D sep))
  have none : Γ ⊢[PRAAx] hitIndex test N D a ≐ N :=
    Common.eq_of_eqb_compl_zero ((select_body_at test N D a).eqSymm.eqTrans zeroTest)
  have inner := Search.search_spec (Γ := Γ) (f := test) N k (pairT D a)
  exact inner.andE₂.andE₂.impE (lt_congr (.eqRefl _) none.eqSymm hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SideMarksSearch
