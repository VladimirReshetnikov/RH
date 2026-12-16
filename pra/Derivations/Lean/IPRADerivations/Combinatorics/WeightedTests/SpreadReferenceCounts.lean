import IPRADerivations.Combinatorics.WeightedTests.SpreadPreimagePowers
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameAddress
import IPRADerivations.Combinatorics.WeightedTests.SpreadLocalBudgets

/-! # A shared reference sum for several families of pairs

Use a single labelled table of positive divisors for the target
moments. Each source has its own projection and decoding map. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)

structure Reference where
  label : PTm 2
  divisor : PTm 2

namespace Reference

variable {m : ℕ} {Γ : List (Fm PTm m)}
variable {S : Reference} {r : Rates} {tag out p back : PTm 2}
variable {n k f b N M x y z R C H B A V : PTm m}

def moments (S : Reference) (M y n t H C : PTm m) :=
  le one C ⋏ covers S.label M (pw n (num 3) + one) y ⋏
  (Fm.all (lt (var 0) (Syn.shift M) ⟶ le one (inst2 S.divisor (var 0) (Syn.shift y)))) ⋏
  Fm.all (lt (var 0) (Syn.shift (pw n (num 3) + one)) ⟶
    targetMoment S.label S.divisor (Syn.shift M) (Syn.shift y) (Syn.shift t)
      (Syn.shift H) (Syn.shift C) (var 0))

def projection (S : Reference) (tag d p back : PTm 2) (N M x y z R n b f : PTm m) :=
  projects tag d p S.label S.divisor N M x y ⋏
  Fm.all (lt (var 0) (Syn.shift (pw n (num 3) + one)) ⟶
    triples p S.label back (Syn.shift N) (Syn.shift M) (Syn.shift x) (Syn.shift y)
      (Syn.shift z) (var 0) (Syn.shift R)
      (pw (Syn.shift b) (frameExponent (Syn.shift n) (var 0) (Syn.shift f))))

private theorem label_lt {label : PTm 2} {i J : PTm m}
    (h : Γ ⊢[PRAAx] covers label M J y) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] lt (inst2 label i y) J := by
  ipra_elim h at i with [hi] using [covers]

theorem projected_labels {d label δ : PTm 2} {J : PTm m}
    (h : Γ ⊢[PRAAx] projects tag d p label δ N M x y)
    (cover : Γ ⊢[PRAAx] covers label M J y) :
    Γ ⊢[PRAAx] covers tag N J x := by
  unfold covers
  ipra_enter [hi] with [cover] using [subst_covers]
  have q := h.allOpen.wk.impE hi
  exact lt_congr q.andE₂.andE₁.eqSymm (.eqRefl _) (label_lt cover q.andE₁)

theorem bounds (hn : Γ ⊢[PRAAx] le one n) (hnb : Γ ⊢[PRAAx] le n b)
    (hk : Γ ⊢[PRAAx] le (num 32000 * pw n (num 9)) k)
    (hb : Γ ⊢[PRAAx] le two b) (hf : Γ ⊢[PRAAx] le one f) (hR : Γ ⊢[PRAAx] le one R)
    (mom : Γ ⊢[PRAAx] S.moments M y n (pw b (k * f)) H C)
    (proj : Γ ⊢[PRAAx] S.projection tag r.d p back N M x y z R n b f)
    (output : Γ ⊢[PRAAx] covers out N B x)
    (cost : Γ ⊢[PRAAx] r.localCosts tag N (pw b (k * f)) x A (H * V)) :
    Γ ⊢[PRAAx] r.bounds tag out N B (pw n (num 3) + one) (R * C) H (pw b (k * f)) x A V := by
  unfold moments at mom
  unfold projection at proj
  ipra_rcases mom as ⟨hc,cover,pos,cap⟩
  refine .andI (Common.one_le_mul _ _ hR hc) (.andI (le_add_left _ _)
    (.andI (label_count hn hk hb hf hnb) (.andI output
      (.andI (projected_labels proj.andE₁ cover) (.andI ?_ cost)))))
  refine projected_counts proj.andE₁ (denominator_pos pos) (le_refl (R * C)) ?_ cap
  have rows := proj.andE₂
  simp only [Syn.shift,PTm.subst_add,pw,subst_ap2,PTm.subst_num,one,PTm.subst_succ,PTm.subst_zero] at rows
  ipra_enter [hj] with [hn,hk,hb] using [subst_preimageBound,pw,subst_ap2]
  exact preimage_of_frames hn hk (le_trans Common.one_le_two hb) hj
    (multiplicity_of_triples (rows.allOpen.wk.impE hj))

#print axioms projected_labels
#print axioms bounds

end Reference
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
