import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPaddingIsometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceScale

/-! Reading an isometry of lower-rank lattices in the split form at
the next rank. The old ambient forms may already include a squared
prime, so a common scale is allowed in the leading square. The
forms on the added summand must agree for both candidates. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitForm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open SpreadNeighborTraceForm (subst_pull)
open SpreadMatrixTrace (subst_same)
open SpreadNeighborLattice (isometry inverse preserves product relative)
open SpreadNeighborIntegral (integral)
open SpreadNeighborTraceScale (scaled subst_scaled)
open SpreadNeighborPadding (pad subst_pad block subst_block agree subst_agree isometric
  pad_integral pad_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compatible (A B U V s M N : PTm n) :=
  block U U M N ⋏ block V V M N ⋏ agree U V M N ⋏ scaled U A s M ⋏ scaled V B s M

def layout (T : PTm 2) (L M N a b u v s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    compatible (inst2 T (var 0) (pairT zero (Syn.shift a)))
      (inst2 T (var 0) (pairT zero (Syn.shift b)))
      (inst2 T (var 0) (pairT one (Syn.shift u)))
      (inst2 T (var 0) (pairT one (Syn.shift v)))
      (Syn.shift s) (Syn.shift M) (Syn.shift N))

ipra_subst compatible [subst_block,subst_agree,subst_scaled]
ipra_subst layout [Syn.subst_shift,Syn.shift_subst,subst_compatible]

variable {T : PTm 2} {L M N a b u v s X Y F G t : PTm n}

theorem extend (h : Γ ⊢[PRAAx] le M N) (g : Γ ⊢[PRAAx] layout T L M N a b u v s)
    (f : Γ ⊢[PRAAx] preserves T L M (pairT zero b) (pairT zero a) X) :
    Γ ⊢[PRAAx] preserves T L N (pairT one v) (pairT one u) (pad X M N) := by
  ipra_enter [hi] with [h] using [subst_same,subst_pull,subst_pad]
  ipra_obtain ⟨l,r,e,hx,hy⟩ := g.allOpen.wk.impE hi
  have z := f.allOpen.wk.impE hi
  simp only [Syn.shift,subst_pairT,PTm.subst_zero] at z
  exact isometric h l r e (SpreadNeighborTraceScale.preserves hx hy z)

theorem extend_pair (h : Γ ⊢[PRAAx] le M N) (g : Γ ⊢[PRAAx] layout T L M N a b u v s)
    (f : Γ ⊢[PRAAx] isometry T L M b a X Y) :
    Γ ⊢[PRAAx] integral (pad X M N) N ⋏ integral (pad Y M N) N ⋏
      inverse (pad X M N) (pad Y M N) N ⋏
      preserves T L N (pairT one v) (pairT one u) (pad X M N) := by
  ipra_obtain ⟨x,y,r,d⟩ := f
  exact .andI (pad_integral h x) (.andI (pad_integral h y)
    (.andI (pad_inverse h r) (extend h g d)))

theorem redirect (h : Γ ⊢[PRAAx] le M N) (g : Γ ⊢[PRAAx] layout T L M N a b u v s)
    (f : Γ ⊢[PRAAx] isometry T L M b a X Y)
    (k : Γ ⊢[PRAAx] inverse F G N)
    (r : Γ ⊢[PRAAx] preserves T L N t (pairT one u) F) :
    let F' := rightMap (pad Y M N) F N N N
    let G' := rightMap G (pad X M N) N N N
    Γ ⊢[PRAAx] inverse F' G' N ⋏ preserves T L N t (pairT one v) F' := by
  have q := (extend_pair h g f).andE₂.andE₂
  exact .andI (.andI (product k.andE₁ q.andE₁.andE₂) (product q.andE₁.andE₁ k.andE₂))
    (relative q.andE₁.andE₂ r q.andE₂)

#print axioms extend_pair
#print axioms redirect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitForm
