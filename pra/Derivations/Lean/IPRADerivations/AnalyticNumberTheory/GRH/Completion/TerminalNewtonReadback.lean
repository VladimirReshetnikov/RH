import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonProducts

/-! Read the last row through the rational monic polynomial of
the determinant. Zero flags are required to agree in both directions.
Only nonzero entries must give a valuation, in the common L! units.
No intermediate split coefficient needs to be rational. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonFactors.Table

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open PolynomialBisection (zle_congr)
open RationalPrimeValuation (nonzero subst_nonzero)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalNewtonEnvelope (estimates tight lower drops ordinate subst_ordinate)
open TerminalNewtonGrid (vertices)
open TerminalNewtonPrefix (subst_zle)
open TerminalNewtonTrace (slopes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reads (R : Table) (P p L m y j : PTm n) :=
  (nonzero (entry P j) ⟶ R.present m j y) ⋏
  (R.present m j y ⟶ nonzero (entry P j) ⋏ ZT.eq (R.val m j y) (ordinate P p L j))

def aligned (R : Table) (P p L m y : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶
    R.reads (Syn.shift P) (Syn.shift p) (Syn.shift L) (Syn.shift m) (Syn.shift y) (var 0))

ipra_subst reads [subst_entry,subst_nonzero,subst_present,subst_val,subst_ordinate,ZT.subst_eq]
ipra_subst aligned [Syn.subst_shift,Syn.shift_subst,subst_reads]

theorem aligned_at (R : Table) (P p L m y j : PTm n)
    (h : Γ ⊢[PRAAx] R.aligned P p L m y) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] R.reads P p L m y j := by
  ipra_elim h at j with [hj] using [aligned,subst_reads]

theorem exact_at (R : Table) (V : ZB) (P p L m y j : PTm n)
    (h : Γ ⊢[PRAAx] R.reads P p L m y j)
    (eq : Γ ⊢[PRAAx] R.sharp V m j y) :
    Γ ⊢[PRAAx] tight V P p L m y j := by
  have a := h.andE₂.impE eq.andE₁
  exact .andI a.andE₁ (ZT.derive ((ZT.toZ_eq a.andE₂).symm.trans (ZT.toZ_eq eq.andE₂)))

theorem bound_at (R : Table) (V : ZB) (P p L m y j : PTm n)
    (h : Γ ⊢[PRAAx] R.reads P p L m y j)
    (r : Γ ⊢[PRAAx] R.record V m j y) :
    Γ ⊢[PRAAx] lower V P p L m y j := by
  unfold lower
  ipra_enter [nz] with [r,h]
  have seen := h.andE₁.impE nz
  exact zle_congr rfl (ZT.toZ_eq (h.andE₂.impE seen).andE₂) (r.andE₁.impE seen)

theorem drop_at (R : Table) (V : ZB) (P p L m y j : PTm n)
    (h : Γ ⊢[PRAAx] R.reads P p L m y (succ j))
    (r : Γ ⊢[PRAAx] R.record V m (succ j) y) :
    Γ ⊢[PRAAx] drops V P p L m y j := by
  ipra_cases r.andE₂ as [eq,tie] with [h]
  · exact .orI₁ (exact_at _ _ _ _ _ _ _ _ h eq)
  · have cmp := tie.andE₂.andE₂
    ipra_rw [pred_succ j] at cmp using [subst_zle,TerminalNewtonPrefix.subst_val]
    exact .orI₂ (.andI tie.andE₂.andE₁ cmp)

theorem envelope (R : Table) (V : ZB) (P p L m y : PTm n)
    (d : Γ ⊢[PRAAx] R.data V m y) (h : Γ ⊢[PRAAx] R.aligned P p L m y) :
    Γ ⊢[PRAAx] estimates V P p L m y := by
  have r := finalRow R V m y d
  have first := member R V m zero y r (zero_le _)
  refine .andI d.andE₁ (.andI ?_ ?_)
  · have start := aligned_at R P p L m y zero h (zero_le _)
    ipra_cases first.andE₂ as [eq,no] with [start]
    · exact exact_at _ _ _ _ _ _ _ _ start eq
    · exact lt_irrefl zero _ no.andE₁
  · ipra_enter [hj] with [r,h] using [subst_row,subst_aligned]
    refine .andI (bound_at _ _ _ _ _ _ _ _ (aligned_at _ _ _ _ _ _ _ h hj)
      (member _ _ _ _ _ r hj)) ?_
    ipra_enter [hi] with [r,h]
    exact drop_at _ _ _ _ _ _ _ _ (aligned_at _ _ _ _ _ _ _ h hi) (member _ _ _ _ _ r hi)

theorem correspondence (R : Table) (V : ZB) (P L m : PTm 1) (p i t x : PTm n)
    (d : Γ ⊢[PRAAx] R.data V (scalarAt m x) (pairT p x))
    (h : Γ ⊢[PRAAx] R.aligned (scalarAt P x) p (scalarAt L x) (scalarAt m x) (pairT p x))
    (hi : Γ ⊢[PRAAx] lt i (scalarAt m x))
    (hL : Γ ⊢[PRAAx] le (scalarAt m x) (scalarAt L x))
    (lo : Γ ⊢[PRAAx] le (inst2 (vertices P m) i (pairT p x)) t)
    (high : Γ ⊢[PRAAx] lt t (inst2 (vertices P m) (succ i) (pairT p x))) :
    Γ ⊢[PRAAx] ZT.eq ((slopes P L (vertices P m)).val i (pairT p x)) (V.val t (pairT p x)) :=
  TerminalNewtonConjugates.at_grid V P L m p i t x (envelope _ _ _ _ _ _ _ d h) hi hL lo high

#print axioms correspondence

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonFactors.Table
