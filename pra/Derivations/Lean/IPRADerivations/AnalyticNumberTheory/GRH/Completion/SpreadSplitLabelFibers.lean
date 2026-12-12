import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelUnits

/-! List the distinct words obtained from unit exponents.
Recover a specific unit from each listed word, even when many
exponents give the same word. -/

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

def image (F : PTm 2) := listed (words F)
def first (F : PTm 2) (m x w : PTm n) :=
  exponent m (index (words F) (phi m) (pairT m x) w)

ipra_subst first [phi]

theorem appears (F : PTm 2) (m x a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (u : Γ ⊢[PRAAx] gcd a m ≐ one) :
    Γ ⊢[PRAAx] inst2 (image F) (inst2 F a x) (source m x) ≐ one := by
  ipra_obtain ⟨hi,e⟩ := unit_rank _ _ ha u
  exact hit _ _ _ _ _ hi ((words_at _ _ _ _).eqTrans (congrInst2 F e (.eqRefl _)))

theorem representative (F : PTm 2) (m x w : PTm n)
    (h : Γ ⊢[PRAAx] neg (inst2 (image F) w (source m x) ≐ zero)) :
    let a := first F m x w
    Γ ⊢[PRAAx] lt a m ⋏ gcd a m ≐ one ⋏ inst2 F a x ≐ w := by
  ipra_obtain ⟨hi,e⟩ := lookup (words F) (phi m) (pairT m x) w h
  ipra_obtain ⟨ha,u,_⟩ := unit_at _ _ hi
  exact .andI ha (.andI u ((words_at _ _ _ _).eqSymm.eqTrans e))

def offset (F : PTm 2) (m x w : PTm n) := size (image F) w (source m x)
def label (F : PTm 2) (B m x i : PTm n) := sel (image F) i B (source m x)

ipra_subst offset
ipra_subst label [sel,wit]

theorem label_at (F : PTm 2) (B m x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (offset F m x B)) :
    let w := label F B m x i
    let a := first F m x w
    Γ ⊢[PRAAx] lt w B ⋏ offset F m x w ≐ i ⋏ lt a m ⋏ gcd a m ≐ one ⋏ inst2 F a x ≐ w := by
  ipra_obtain ⟨hw,h,e⟩ := sel_spec (image F) hi
  exact .andI hw (.andI e (representative F _ _ _ h))

theorem position_of (F : PTm 2) (B m x a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (u : Γ ⊢[PRAAx] gcd a m ≐ one)
    (hw : Γ ⊢[PRAAx] lt (inst2 F a x) B) :
    let w := inst2 F a x
    let i := offset F m x w
    Γ ⊢[PRAAx] lt i (offset F m x B) ⋏ label F B m x i ≐ w := by
  have h := SpreadSingular.nz_of_one (appears F m x a ha u)
  exact .andI (rank_lt_size _ hw h) (sel_rank _ hw h)

#print axioms appears
#print axioms representative
#print axioms label_at
#print axioms position_of

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
