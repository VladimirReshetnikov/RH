import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelFibers

/-! Frobenius sends exponent a to pa modulo m.
Encode a unit by the rank of its polynomial word and the
first rotation of that word's representative giving a.
The covering condition refers only to a single exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Primitive

def rotate (p m a j : PTm n) := rem (a*pw p j) m
def rotations : PTm 2 :=
  rotate (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def orbit (p m N a b : PTm n) :=
  inst2 (listed rotations) b (pairT N (pairT p (pairT m a))) ≐ one

def slot (p m N a b : PTm n) := index rotations N (pairT p (pairT m a)) b

ipra_subst rotate
ipra_subst orbit
ipra_subst slot

theorem rotates (p m a j : PTm n) :
    Γ ⊢[PRAAx] inst2 rotations j (pairT p (pairT m a)) ≐ rotate p m a j := by
  ipra_eval [rotations,rotate]

theorem in_orbit (p m N a b j : PTm n) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] rotate p m a j ≐ b) : Γ ⊢[PRAAx] orbit p m N a b :=
  hit rotations _ _ _ j hj ((rotates _ _ _ _).eqTrans e)

theorem slot_at (p m N a b : PTm n) (h : Γ ⊢[PRAAx] orbit p m N a b) :
    let j := slot p m N a b
    Γ ⊢[PRAAx] lt j N ⋏ rotate p m a j ≐ b := by
  ipra_obtain ⟨hj,e⟩ := lookup rotations N (pairT p (pairT m a)) b (SpreadSingular.nz_of_one h)
  exact .andI hj ((rotates _ _ _ _).eqSymm.eqTrans e)

def covered (F : PTm 2) (p m N x a : PTm n) :=
  let w := inst2 F a x
  lt w (pw p N) ⋏ orbit p m N (first F m x w) a

def covers (F : PTm 2) (p m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ inst2 totBody (var 0) (Syn.shift m) ≐ one ⟶
    covered F (Syn.shift p) (Syn.shift m) (Syn.shift N) (Syn.shift x) (var 0))

ipra_subst covered
ipra_subst covers [Syn.subst_shift,Syn.shift_subst]

def address (F : PTm 2) (p m N x i : PTm n) :=
  let a := exponent m i
  let w := inst2 F a x
  offset F m x w*N+slot p m N (first F m x w) a

def recover (F : PTm 2) (p m N x k : PTm n) :=
  let w := label F (pw p N) m x (quo k N)
  size totBody (rotate p m (first F m x w) (rem k N)) m

ipra_subst address
ipra_subst recover

theorem decode (F : PTm 2) (p m N x i : PTm n)
    (h : Γ ⊢[PRAAx] covers F p m N x) (hi : Γ ⊢[PRAAx] lt i (phi m)) :
    let k := address F p m N x i
    Γ ⊢[PRAAx] lt k (offset F m x (pw p N)*N) ⋏ recover F p m N x k ≐ i := by
  ipra_obtain ⟨ha,u,r⟩ := unit_at m i hi
  have v : Γ ⊢[PRAAx] inst2 totBody (exponent m i) m ≐ one := by
    rw [inst2_tot]
    exact eqb_of_eq u
  ipra_specialize h at (exponent m i) as found with [ha,v] using [covers,subst_covered]
  ipra_obtain ⟨hw,rot⟩ := found
  ipra_obtain ⟨hl,e⟩ := position_of F _ _ _ _ ha u hw
  ipra_obtain ⟨hj,b⟩ := slot_at _ _ _ _ _ rot
  refine .andI (Order.mul_add_lt_mul hl hj) ?_
  have qr := BlockSum.qr_block (i := offset F m x (inst2 F (exponent m i) x))
    (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hj)) hj
  dsimp only [recover,address]
  ipra_rw [qr.andE₁,qr.andE₂,e,b] using [subst_size,subst_rotate,subst_first,subst_label]
  exact r

#print axioms in_orbit
#print axioms slot_at
#print axioms decode

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
