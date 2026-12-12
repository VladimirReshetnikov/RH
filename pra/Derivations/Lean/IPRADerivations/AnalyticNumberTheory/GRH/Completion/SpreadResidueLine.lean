import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueInjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueTiling

/-! Linear-form inputs to the residue determinant bound. A zero
form vanishes everywhere, and a nonzero form admits translations
which hit its kernel once. A line with an inverse scalar coordinate
certifies the lower bound for a singular matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueLine

open_ipra
open SpreadResidueCount (count regular)
open SpreadResidueSingular (kernel rank_drop)
open SpreadResidueInjection (embeds count_lower)
open SpreadResidueTiling (tiling cardinality)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def code (s z : PTm n) := pairT s z

def alternatives (A : PTm 3) (K p inv hit : PTm 2) (M q s z : PTm n) : Fm PTm n :=
  ((inst2 K s z ≐ one) ⋏
    .all (lt (var 0) (Syn.shift M) ⟶
      inst2 (colB A) (var 0) (pairT (Syn.shift s) (Syn.shift z)) ≐ one)) ⋎
  ((inst2 K s z ≐ zero) ⋏ tiling (colB A) p inv hit M q (code s z) (code s z))

def forms (A : PTm 3) (K p inv hit : PTm 2) (G M q z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ alternatives A K p inv hit (Syn.shift M)
    (Syn.shift q) (var 0) (Syn.shift z))

def line (K bad f rev : PTm 2) (M q s z : PTm n) :=
  neg (inst2 bad s z ≐ zero) ⟶
    embeds f rev (colB (kernel K)) q M (code s z) (code s z) (inst2 bad s z)

def lines (K bad f rev : PTm 2) (G M q z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ line K bad f rev (Syn.shift M)
    (Syn.shift q) (var 0) (Syn.shift z))

ipra_subst code
ipra_subst alternatives [Syn.subst_shift,Syn.shift_subst]
ipra_subst forms [Syn.subst_shift,Syn.shift_subst]
ipra_subst line
ipra_subst lines [Syn.subst_shift,Syn.shift_subst]

theorem density (A : PTm 3) (K p inv hit : PTm 2) (M q s z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] alternatives A K p inv hit M q s z) :
    Γ ⊢[PRAAx] q*count A M s z ≐ M + pred q*M*inst2 K s z := by
  refine .orE h ?_ ?_
  · let P : Fm PTm n := (inst2 K s z ≐ one) ⋏
      .all (lt (var 0) (Syn.shift M) ⟶ inst2 (colB A) (var 0) (pairT (Syn.shift s) (Syn.shift z)) ≐ one)
    have a : P :: Γ ⊢[PRAAx] P := .hyp0
    have t : P :: Γ ⊢[PRAAx] count A M s z ≐ M := by
      unfold count
      refine Prf.eqTrans ?_ (sum_one_body M zero)
      apply sum_congr_bounded
      ipra_enter [hi]
      rw [show ∀ (i x : PTm (n+1)), inst2 (one : PTm 2) i x = one by simp [inst2]]
      exact a.andE₂.allOpen.wk.impE hi
    ipra_rw [t,a.andE₁]
    exact (congrMul ((Common.pos_of_one_le hq.wk).eqTrans (succ_eq_add_one _)) (.eqRefl _)).eqTrans
      (by ipra_ring)
  · have e : ((inst2 K s z ≐ zero) ⋏ tiling (colB A) p inv hit M q (code s z) (code s z)) :: Γ
        ⊢[PRAAx] (inst2 K s z ≐ zero) ⋏ tiling (colB A) p inv hit M q (code s z) (code s z) := .hyp0
    ipra_rw [e.andE₁] using [SpreadResidueCount.subst_count]
    exact (cardinality _ _ _ _ _ _ _ _ e.andE₂).eqTrans (by ipra_ring)

theorem balanced (A : PTm 3) (K p inv hit : PTm 2) (G M q z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] forms A K p inv hit G M q z) :
    Γ ⊢[PRAAx] regular A K G M q z := by
  unfold regular
  ipra_enter [hs] with [hq] using [SpreadResidueCount.subst_count]
  exact density A K p inv hit _ _ _ _ hq (h.allOpen.wk.impE hs)

theorem drop_at (K bad f rev : PTm 2) (M q s z : PTm n)
    (h : Γ ⊢[PRAAx] line K bad f rev M q s z) :
    Γ ⊢[PRAAx] le (q*inst2 bad s z) (count (kernel K) M s z) := by
  refine .orE (eq_or_ne (inst2 bad s z) zero) ?_ ?_
  · have e : (inst2 bad s z ≐ zero) :: Γ ⊢[PRAAx] inst2 bad s z ≐ zero := .hyp0
    ipra_rw [e,mul_zero _] using [SpreadResidueCount.subst_count]
    exact zero_le _
  · exact count_lower _ _ _ _ _ _ _ _ (h.wk.impE .hyp0)

theorem singular (K bad f rev : PTm 2) (G M q z : PTm n)
    (h : Γ ⊢[PRAAx] lines K bad f rev G M q z) :
    Γ ⊢[PRAAx] rank_drop K bad G M q z := by
  unfold rank_drop
  ipra_enter [hs] using [SpreadResidueCount.subst_count]
  exact drop_at K bad f rev _ _ _ _ (h.allOpen.wk.impE hs)

#print axioms balanced
#print axioms singular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueLine
