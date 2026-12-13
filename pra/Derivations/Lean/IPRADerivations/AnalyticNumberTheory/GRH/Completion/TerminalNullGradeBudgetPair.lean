import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetEnvelope

/-! A paired term spends q units of its source slot and one unit of
its partner slot. Bound the actual indexed grade by this expense,
with one table fixed across all edge and direction choices. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atom (q x y : PTm n) := pairT q (pairT x y)
def valid (N z : PTm n) := lt (fstT (sndT z)) N ⋏ lt (sndT (sndT z)) N
def expense (C z : PTm n) :=
  fstT z * entry C (fstT (sndT z)) + entry C (sndT (sndT z))

ipra_subst atom
ipra_subst valid
ipra_subst expense

theorem valid_atom (N q x y : PTm n) (hx : Γ ⊢[PRAAx] lt x N) (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] valid N (atom q x y) := by
  unfold valid atom
  ipra_rw [snd_pair,fst_pair,snd_pair]
  exact .andI hx hy

theorem expense_atom (C q x y : PTm n) :
    Γ ⊢[PRAAx] expense C (atom q x y) ≐ q * entry C x + entry C y := by
  unfold expense atom
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_entry]

variable (a : FamilyNetwork n)

def item (b u w : PTm n) :=
  atom (pw a.p (entry a.edges u))
    (index b (dirSite w) (dirHeight w) (dirIndex w) (dirRow w))
    (index b (partner a u (dirSite w)) (partnerHeight w) (partnerIndex w) (dirRow w))

def fits (b w : PTm n) :=
  lt (succ (dirHeight w)) b ⋏ lt (succ (partnerHeight w)) b ⋏ lt (dirRow w) b
ipra_subst fits

def earned (D I u w : PTm n) :=
  indexedGrade a.p a.degree a.S a.m a.J a.N a.directions a.marks a.counts a.forward
    a.inverse a.edges a.r u w D I

def common (b D I : PTm n) := labels a b (tariffs a (opposite a) b) D I

theorem item_bound (b D I u w : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N) (perm : Γ ⊢[PRAAx] a.permutation) (hu : Γ ⊢[PRAAx] lt u a.r)
    (hw : Γ ⊢[PRAAx] indicesAdmissible a.Q a.N a.degree w) (fit : Γ ⊢[PRAAx] fits b w) :
    Γ ⊢[PRAAx] valid (slotCount a.Q b) (item a b u w) ⋏
      le (earned a D I u w) (expense (common a b D I) (item a b u w)) := by
  have hs := hw.andE₁
  have hk := hw.andE₂.andE₂.andE₁
  have hj := hw.andE₂.andE₂.andE₂.andE₂.andE₁
  have ht := both_ends a _ u perm hs hu
  have hh := fit.andE₁
  have hg := fit.andE₂.andE₁
  have hi := fit.andE₂.andE₂
  refine .andI (valid_atom _ _ _ _ (column_slot_lt _ _ _ _ _ _ hs hh hk hi)
    (column_slot_lt _ _ _ _ _ _ ht.andE₁ hg hj hi)) ?_
  exact le_congr (.eqRefl _) (expense_atom _ _ _ _).eqSymm (Common.add_le_add
    (mul_le_mul_left _ (direction_le a _ _ _ _ _ _ _ _ _ hb hs hh hk hi ht.andE₂.andE₁))
    (direction_le a _ _ _ _ _ _ _ _ _ hb ht.andE₁ hg hj hi ht.andE₂.andE₂))

#print axioms valid_atom
#print axioms expense_atom
#print axioms item_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
