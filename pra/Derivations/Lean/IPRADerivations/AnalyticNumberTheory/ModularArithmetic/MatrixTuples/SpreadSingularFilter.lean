import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularSelect

/-! For any test that supplies a normalized kernel vector at
each flagged tuple, the unflagged words cover at least half
the ambient space when 2s ≤ p−1. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov
open SpreadDualVolume (dimension matrices support density)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def markedAt (K v L T : PTm 2) (p N s t i : PTm n) :=
  let z := args p N s t
  lt (inst2 L i z) s ⋏
    witness (table (selected K)) v p N (pairT (inst2 L i z) (pairT i z)) (inst2 T i z)

def flags (K v L T : PTm 2) (p N s t : PTm n) :=
  Fm.all (lt (var 0) (amount K (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift t)) ⟶
    markedAt K v L T (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift t) (var 0))

ipra_subst markedAt
ipra_subst flags [Syn.subst_shift,Syn.shift_subst]

theorem filtered (K v L T : PTm 2) (p N s t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] flags K v L T p N s t) :
    Γ ⊢[PRAAx] badList (table (selected K)) v L T p N s (args p N s t) (amount K p N s t) := by
  unfold badList
  ipra_enter [hi] with [hp,hn] using [subst_member,subst_amount,subst_args]
  have a := h.allOpen.wk.impE hi
  exact .andI a.andE₁ (.andI a.andE₂ (distinct K _ _ _ _ _ hp hn hi))

theorem half (K v L T : PTm 2) (p r k s t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le (two*s) (pred p))
    (h : Γ ⊢[PRAAx] flags K v L T p (dimension r k) s t) :
    Γ ⊢[PRAAx] le (matrices p r k s) (amount (opposite K) p (dimension r k) s t * two) := by
  let N := dimension r k
  have hn : Γ ⊢[PRAAx] le one N := by unfold N dimension; ipra_le!
  have l := filtered K v L T _ _ _ _ hp hn h
  have sing := count_dimension _ _ _ _ _ r k _ _ _ hp l
  have cover := (partition (Γ := Γ) K (matrices p r k s) (args p N s t)).eqSymm
  exact density _ _ _ _ _ hp hs (le_congr (.eqRefl _) cover (le_refl _)) sing

theorem level_of_filter (U X R Y : PTm 3) (A b h d V S ρ v B K w L T : PTm 2)
    (p r k t s H z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le (two*s) (pred p))
    (l : Γ ⊢[PRAAx] perPlace U X R Y A b h d V S ρ v B p r k t s)
    (card : Γ ⊢[PRAAx] le H (ap2 (prodF B) s t))
    (bad : Γ ⊢[PRAAx] flags K w L T p (dimension r k) s z) :
    Γ ⊢[PRAAx] le (support p r k s*H) (amount (opposite K) p (dimension r k) s z * two) :=
  le_trans (mul_le_mul_left _ card) (le_trans
    (count_places U X R Y A b h d V S ρ v B p r k t s hp l)
    (half K w L T p r k s z hp hs bad))

#print axioms filtered
#print axioms half
#print axioms level_of_filter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
