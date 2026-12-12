import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMarkedTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSplitForm

/-! Turn a marked chart by a complement automorphism. The reference
basis is the inverse before the turn. Multiplying the new forward
map by this reference recovers the exact padded automorphism. The
mark is fixed because it lies on the last summand. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTurn

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq recode_canonical)
open SpreadMatrixTrace (same subst_same chain assoc)
open SpreadNeighborTraceForm (pull subst_pull compose)
open SpreadNeighborIdentity (normal subst_normal entry right)
open SpreadNeighborLattice (inverse subst_inverse preserves product)
open SpreadNeighborPadding (pad subst_pad inside outer_row outer_column carry supported pad_inverse
  agree subst_agree tail_at)
open SpreadNeighborSplitForm (layout)
open SpreadNeighborInverseBound (pull_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {T : PTm 2} {L M N F G X Y V E a b u v s t : PTm n}

def equations (F G V E B R N : PTm n) :=
  inverse F G N ⋏ same (rightMap F V N N one) E N one ⋏ same (rightMap F B N N N) R N N

ipra_subst equations [subst_inverse,subst_same,subst_rightMap]

private theorem canonical_delta {q i j : PTm n} (h : Γ ⊢[PRAAx] q ≐ delta i j) :
    Γ ⊢[PRAAx] recode q ≐ q :=
  (recode_congr h).eqTrans ((recode_eq _ (delta_canonical i j)).eqTrans h.eqSymm)

theorem canonical (h : Γ ⊢[PRAAx] le M N) (q : Γ ⊢[PRAAx] normal X M) :
    Γ ⊢[PRAAx] normal (pad X M N) N := by
  ipra_enter [hi,hj] with [h,q] using [subst_normal,subst_pad,subst_cell,subst_recode]
  ipra_rcases lt_or_le (var 1) (Syn.shift (Syn.shift M)) as l | r with [h,q,hi,hj]
  · ipra_rcases lt_or_le (var 0) (Syn.shift (Syn.shift M)) as w | z with [h,q,l,hi,hj]
    · ipra_rw [inside _ h l w] using [subst_recode]
      exact entry q l w
    · exact canonical_delta (outer_column _ hi hj z)
  · exact canonical_delta (outer_row _ hi hj r)

theorem tail (g : Γ ⊢[PRAAx] agree u v M N) : Γ ⊢[PRAAx] agree v v M N := by
  ipra_enter [hi,l,hj,r] with [g] using [subst_agree,subst_recode,subst_cell]
  have e := tail_at g hi hj l r
  exact (recode_congr e.eqSymm).eqTrans ((recode_eq _ (recode_canonical _)).eqTrans e)

theorem self_layout (g : Γ ⊢[PRAAx] layout T L M N a b u v s) :
    Γ ⊢[PRAAx] layout T L M N b b v v s := by
  ipra_enter [hi] using [SpreadNeighborSplitForm.subst_compatible]
  ipra_obtain ⟨_,q,w,_,z⟩ := g.allOpen.wk.impE hi
  exact .andI q (.andI q (.andI (tail w) (.andI z z)))

theorem follow {w : PTm n} (r : Γ ⊢[PRAAx] preserves T L N t u F)
    (p : Γ ⊢[PRAAx] preserves T L N u w X) :
    Γ ⊢[PRAAx] preserves T L N t w (rightMap X F N N N) := by
  ipra_enter [hi] using [subst_same,subst_pull,subst_rightMap]
  exact chain (compose _ _ _ _) (chain (pull_same _ (p.allOpen.wk.impE hi)) (r.allOpen.wk.impE hi))

theorem turn (h : Γ ⊢[PRAAx] le M N) (q : Γ ⊢[PRAAx] normal X M)
    (r : Γ ⊢[PRAAx] inverse X Y M) (k : Γ ⊢[PRAAx] inverse F G N)
    (e : Γ ⊢[PRAAx] supported E M) (z : Γ ⊢[PRAAx] same (rightMap F V N N one) E N one) :
    let R := pad X M N
    Γ ⊢[PRAAx] equations (rightMap R F N N N) (rightMap G (pad Y M N) N N N) V E G R N := by
  have p := pad_inverse h r
  exact .andI (.andI (product k.andE₁ p.andE₁) (product p.andE₂ k.andE₂))
    (.andI (carry X e z) (chain (assoc _ _ _ _ _ _ _) (right k.andE₂ (canonical h q))))

#print axioms self_layout
#print axioms follow
#print axioms turn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTurn
