import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameList

/-! # From individual term lists to bounds and uniqueness for pairs -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank sel sel_rank rank_lt_size)

namespace FrameList

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : FrameList}
variable {A B N M x y i j h R U b r f t u v w : PTm n}
variable {K L D tag d : PTm 2} {S : Reference}

def over (F : FrameList) (L D : PTm 2) (i x N R U : PTm n) :=
  let a := inst2 (F.readMark L) i x
  let h := inst2 F.project i x
  lt a R ⋏ F.member (inst2 L i x) a h x ⋏ F.member (inst2 D i x) a h x ⋏
    le (F.number N a h x) U

ipra_subst over [subst_member,subst_number]

theorem over_of_agree (L D : PTm 2)
    (agree : Γ ⊢[PRAAx] inst2 F.mark (inst2 L i x) x ≐ inst2 F.mark (inst2 D i x) x)
    (small : Γ ⊢[PRAAx] lt (inst2 F.mark (inst2 L i x) x) R)
    (left : Γ ⊢[PRAAx] F.member (inst2 L i x) (inst2 F.mark (inst2 L i x) x) (inst2 F.project i x) x)
    (right : Γ ⊢[PRAAx] F.member (inst2 D i x) (inst2 F.mark (inst2 D i x) x) (inst2 F.project i x) x)
    (cap : Γ ⊢[PRAAx] le (F.number N (inst2 F.mark (inst2 L i x) x) (inst2 F.project i x) x) U) :
    Γ ⊢[PRAAx] F.over L D i x N R U := by
  unfold over
  rw [mark_at]
  refine .andI small (.andI left (.andI ?_ cap))
  ipra_rw [agree]
  exact right

theorem fits (lo : Γ ⊢[PRAAx] lt (inst2 L i x) N) (hi : Γ ⊢[PRAAx] lt (inst2 D i x) N)
    (ok : Γ ⊢[PRAAx] F.over L D i x N R U) :
    Γ ⊢[PRAAx] (F.code L D).fits i x R U := by
  unfold over at ok
  ipra_rcases ok as ⟨ha,first,second,cap⟩
  simp only [FrameCode.fits,code,frame_at]
  exact .andI ha (.andI (number_lt lo first cap) (number_lt hi second cap))

theorem same_terms {V : PTm n}
    (li : Γ ⊢[PRAAx] lt (inst2 L i x) N) (di : Γ ⊢[PRAAx] lt (inst2 D i x) N)
    (lj : Γ ⊢[PRAAx] lt (inst2 L j x) N) (dj : Γ ⊢[PRAAx] lt (inst2 D j x) N)
    (oi : Γ ⊢[PRAAx] F.over L D i x N R U) (oj : Γ ⊢[PRAAx] F.over L D j x N R V)
    (eq : Γ ⊢[PRAAx] inst2 (F.code L D).key i x ≐ inst2 (F.code L D).key j x) :
    Γ ⊢[PRAAx] inst2 L i x ≐ inst2 L j x ⋏ inst2 D i x ≐ inst2 D j x := by
  have parts := FrameCode.equal_parts eq
  simp only [code,frame_at] at parts
  ipra_rcases parts as ⟨mark,left,right,ref⟩
  exact .andI (number_injective li lj oi.andE₂.andE₁ oj.andE₂.andE₁ mark ref left)
    (number_injective di dj oi.andE₂.andE₂.andE₁ oj.andE₂.andE₂.andE₁ mark ref right)

#print axioms over_of_agree
#print axioms fits
#print axioms same_terms

end FrameList
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
