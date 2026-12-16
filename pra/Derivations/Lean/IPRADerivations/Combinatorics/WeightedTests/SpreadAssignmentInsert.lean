import IPRADerivations.Combinatorics.WeightedTests.SpreadSupportSize
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentFixer
import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerExtension

/-! # Insert a new stabilizer condition at the first vacant place -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RadixInsert (insert_lt digit_insert digit_other subst_insert)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerExtension (contains child)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit (stabilizes subst_stabilizes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X V A : PTm 2} {q f x s j d z G t : PTm n}

def extend (q f x d : PTm n) := Foundations.RadixInsert.insert q f x (firstVacant q f x) d

ipra_subst extend [subst_insert,subst_firstVacant]

theorem growth (hq : Γ ⊢[PRAAx] le one q) (small : Γ ⊢[PRAAx] lt (size q f x) f)
    (hd : Γ ⊢[PRAAx] le one d) (bound : Γ ⊢[PRAAx] lt d q) :
    Γ ⊢[PRAAx] lt (size q f x) (size q f (extend q f x d)) := by
  have h := vacant small
  refine strict_growth h.andE₁ h.andE₂
    (le_congr (.eqRefl _) (digit_insert x hq h.andE₁ bound).eqSymm hd) ?_
  ipra_enter [hi,ne] with [hq] using [subst_digit,subst_firstVacant,subst_insert]
  exact digit_other _ _ _ hq hi ne

theorem insert_fixed (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] lt j f) (bound : Γ ⊢[PRAAx] lt d q)
    (old : Γ ⊢[PRAAx] inst2 (fixer V) s (pairT x (params q f z)) ≐ one)
    (new : Γ ⊢[PRAAx] action V s j d z ≐ action V zero j d z) :
    Γ ⊢[PRAAx] inst2 (fixer V) s
      (pairT (Foundations.RadixInsert.insert q f x j d) (params q f z)) ≐ one := by
  apply fixer_one
  unfold fixed
  ipra_enter [hi] with [hq,hj,bound,old,new] using
    [subst_entry,subst_action,subst_inst2,subst_params,subst_insert]
  have h := fixed_at old hi
  unfold entry at h ⊢
  ipra_rcases eq_or_ne (var 0) (Syn.subst (fun i => var i.succ) j) as e | e with [hq,hj,bound,new,h,hi]
  · ipra_rw [e,digit_insert _ hq hj bound] using [subst_digit,subst_action]
    exact new
  · ipra_rw [digit_other _ _ _ hq hi e] using [subst_action]
    exact h

def represented (X V : PTm 2) (G j d z t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    stabilizes X (var 0) (Syn.shift t) ≐ one ⟶
    action V (var 0) (Syn.shift j) (Syn.shift d) (Syn.shift z) ≐
      action V zero (Syn.shift j) (Syn.shift d) (Syn.shift z))

ipra_subst represented [Syn.subst_shift,Syn.shift_subst]

theorem preserved (hq : Γ ⊢[PRAAx] le one q)
    (small : Γ ⊢[PRAAx] lt (size q f x) f) (bound : Γ ⊢[PRAAx] lt d q)
    (matchV : Γ ⊢[PRAAx] represented X V G (firstVacant q f x) d z t) :
    Γ ⊢[PRAAx] contains (fixer V) X G (pairT x (params q f z))
      (pairT (extend q f x d) (params q f z)) t := by
  have hj := (vacant small).andE₁
  unfold contains
  ipra_enter [hs] with [hq,hj,bound] using
    [subst_stabilizes,subst_inst2,subst_params,subst_extend,subst_firstVacant]
  have r := matchV.allOpen.wk.impE hs
  simp only [Syn.shift,subst_firstVacant] at r
  ipra_rcases bit V (var 0) (pairT (Syn.shift x) (params (Syn.shift q) (Syn.shift f) (Syn.shift z)))
    as old | old with [hq,hj,bound,r]
  · ipra_rw [old,mul_zero]
    exact zero_le _
  unfold stabilizes at r ⊢
  ipra_rcases Common.eqb_zero_or_one (inst2 X (var 0) (Syn.shift t)) (inst2 X zero (Syn.shift t))
    as e | e with [hq,hj,bound,r,old]
  · ipra_rw [e,zero_mul]
    exact zero_le _
  · have a := insert_fixed hq hj bound old (r.impE e)
    unfold extend
    ipra_rw [a,e,old,one_mul]
    exact le_refl _

#print axioms growth
#print axioms preserved

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
