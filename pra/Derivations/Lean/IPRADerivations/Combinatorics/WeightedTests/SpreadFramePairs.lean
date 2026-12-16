import IPRADerivations.Foundations.FilteredTripleTerms
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameMembers

/-! # Bound the multiplicity of a filtered pair table from single-term counts

The two terms recover the filtered row. Inside a fiber with fixed mark
their ranks in the same list recover the two terms. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank sel sel_rank rank_lt_size)
open FilteredTriples (count data term row col term_bounds terms_injective subst_count subst_data)

namespace FrameList

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : FrameList}
variable {A B N M x y i j h R U b r f t u v w : PTm n}
variable {K L D tag d : PTm 2} {S : Reference}

def pairCode (F : FrameList) (K : PTm 2) := F.code (term K (row K)) (term K (col K))

def listed (F : FrameList) (K tag : PTm 2) (M B x R b r f : PTm n) :=
  let a := data (Syn.shift M) (Syn.shift B) (Syn.shift x)
  Fm.all (lt (var 0) (count K (Syn.shift M) (Syn.shift B) (Syn.shift x)) ⟶
    F.over (term K (row K)) (term K (col K)) (var 0) a (Syn.shift M*Syn.shift B) (Syn.shift R)
      (pw (Syn.shift b) (frameExponent (Syn.shift r) (inst2 tag (var 0) a) (Syn.shift f))))

ipra_subst listed [Syn.shift_subst,Syn.subst_shift,subst_over,subst_count,subst_data,frameExponent]

theorem listed_at (ok : Γ ⊢[PRAAx] F.listed K tag M B x R b r f)
    (hi : Γ ⊢[PRAAx] lt i (count K M B x)) :
    let a := data M B x
    Γ ⊢[PRAAx] F.over (term K (row K)) (term K (col K)) i a (M*B) R
      (pw b (frameExponent r (inst2 tag i a) f)) := by
  intro a
  ipra_elim ok at i with [hi] using [listed,subst_over,subst_count,subst_data,frameExponent]

theorem separates (ok : Γ ⊢[PRAAx] F.listed K tag M B x R b r f) :
    Γ ⊢[PRAAx] (F.pairCode K).separates (count K M B x) (data M B x) := by
  unfold FrameCode.separates
  ipra_enter [hi] with [ok] using [subst_listed,subst_count,subst_data]
  ipra_enter [hj,eq] with [ok,hi] using [subst_listed,subst_count,subst_data]
  have ei := term_bounds hi
  have ej := term_bounds hj
  have terms := same_terms ei.andE₁ ei.andE₂ ej.andE₁ ej.andE₂ (listed_at ok hi) (listed_at ok hj) eq
  exact terms_injective hi hj terms.andE₁ terms.andE₂

theorem ranges (ok : Γ ⊢[PRAAx] F.listed K tag M B x R b r f) :
    Γ ⊢[PRAAx] (F.pairCode K).ranges tag (count K M B x) (data M B x) R b r f := by
  unfold FrameCode.ranges
  ipra_enter [hi] with [ok] using [subst_listed,subst_count,subst_data,FrameCode.subst_fits,frameExponent]
  exact fits (term_bounds hi).andE₁ (term_bounds hi).andE₂ (listed_at ok hi)

theorem projection (ok : Γ ⊢[PRAAx] F.listed K tag M B x R b r f)
    (pr : Γ ⊢[PRAAx] projects tag d F.project S.label S.divisor (count K M B x) N (data M B x) y) :
    let J := count K M B x
    let a := data M B x
    Γ ⊢[PRAAx] S.projection tag d F.project (F.pairCode K).decoder J N a y (pairT J a) R r b f := by
  intro J a
  exact FrameCode.projection (.andI pr (.andI (ranges ok) (separates ok)))

#print axioms separates
#print axioms ranges
#print axioms projection

end FrameList
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
