import IPRADerivations.Foundations.BoundedInverse
import IPRADerivations.Foundations.FiniteImageIndicators
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearTransport

/-! # Reindexing line shears by two rows in an adapted basis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedInverse
open LeanProofs.IPRA.Foundations.FiniteImageIndicators (separates)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd pair_eta fst_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N l t q K J i j X Y : PTm n}

def splitShear (p N q l t K J i : PTm n) :=
  let r := size p one t
  transportShear p N q J K (horizontal p one l (quo i r) (rem i r))

def splitShearData (p N q l t K J : PTm n) := dims p N q l (pairT t (pairT K J))

def splitShearBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  let d := sndT c
  splitShear (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (fstT d) (sndT d) (var 0)

ipra_subst splitShear [subst_transportShear,subst_horizontal,subst_size]
ipra_subst splitShearData [subst_dims]

theorem splitShearBody_at (p N q l t K J i : PTm n) :
    Γ ⊢[PRAAx] inst2 splitShearBody i (splitShearData p N q l t K J) ≐ splitShear p N q l t K J i := by
  ipra_eval [splitShearBody,splitShearData,dims,subst_splitShear]

theorem transportShear_congr (p N q K J : PTm n) (e : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] transportShear p N q K J X ≐ transportShear p N q K J Y := by
  ipra_rw [e] using [subst_transportShear]

theorem splitShear_pair (N q l K J X : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hy : Γ ⊢[PRAAx] lt Y (size p one t)) :
    Γ ⊢[PRAAx] inst2 splitShearBody (X * size p one t + Y) (splitShearData p N q l t K J) ≐
      transportShear p N q J K (horizontal p one l X Y) := by
  have r := Common.pos_of_one_le (zero_lt one t hp)
  refine (splitShearBody_at _ _ _ _ _ _ _ _).eqTrans ?_
  exact transportShear_congr _ _ _ _ _ (horizontal_eq p one l (pair_fst r hy) (pair_snd r hy))

theorem splitShear_size (p : PTm n) (hq : Γ ⊢[PRAAx] q ≐ l+t) :
    Γ ⊢[PRAAx] size p one q ≐ size p one l * size p one t :=
  (congrAp2 powF hq (.eqRefl _)).eqTrans (pw_add _ _ _)

theorem splitShear_range (N q l t K J : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] boundedRange splitShearBody (size p one q) (splitShearData p N q l t K J) := by
  unfold boundedRange boundedInto
  ipra_enter [_hi] with [hp] using [subst_size,subst_splitShearData,subst_inst2]
  ipra_rw [splitShearBody_at]
  exact readShear_lt _ _ _ hp

theorem splitShear_injective (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+q) (hq : Γ ⊢[PRAAx] q ≐ l+t)
    (b : Γ ⊢[PRAAx] basisChange p N K J) (h : Γ ⊢[PRAAx] fixesFirst p N K)
    (hi : Γ ⊢[PRAAx] lt i (size p one q)) (hj : Γ ⊢[PRAAx] lt j (size p one q))
    (e : Γ ⊢[PRAAx] inst2 splitShearBody i (splitShearData p N q l t K J) ≐
      inst2 splitShearBody j (splitShearData p N q l t K J)) : Γ ⊢[PRAAx] i ≐ j := by
  have a : Γ ⊢[PRAAx] basisChange p N J K := .andI b.andE₂.andE₁ (.andI b.andE₁ (basisChange_reverse hp b))
  have r := Common.pos_of_one_le (zero_lt one t (le_trans Common.one_le_two hp))
  have m := splitShear_size p hq
  have s := fst_lt r (lt_congr (.eqRefl _) m hi)
  have v := fst_lt r (lt_congr (.eqRefl _) m hj)
  have w := transportShear_injective hp hn a (first_inverse hp h b.andE₂.andE₂)
    (horizontal_lt hq s (div_mod_at r).andE₂) (horizontal_lt hq v (div_mod_at r).andE₂)
    ((splitShearBody_at _ _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (splitShearBody_at _ _ _ _ _ _ _ _)))
  have f := horizontal_components hp s (div_mod_at r).andE₂ v (div_mod_at r).andE₂ w
  exact (pair_eta r i).eqTrans ((congrAdd (congrMul f.andE₁ (.eqRefl _)) f.andE₂).eqTrans (pair_eta r j).eqSymm)

theorem splitShear_permutation (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+q) (hq : Γ ⊢[PRAAx] q ≐ l+t)
    (b : Γ ⊢[PRAAx] basisChange p N K J) (h : Γ ⊢[PRAAx] fixesFirst p N K) :
    Γ ⊢[PRAAx] boundedInjective splitShearBody (size p one q) (splitShearData p N q l t K J) := by
  change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p one q)) ⟶
    separates splitShearBody (Syn.shift (size p one q)) (Syn.shift (splitShearData p N q l t K J)) (var 0))
  unfold separates
  ipra_enter [hi,hj,e] with [hp,hn,hq,b,h] using
    [subst_size,subst_splitShearData,subst_basisChange,subst_fixesFirst,subst_inst2]
  exact splitShear_injective hp hn hq b h hi hj e

#print axioms splitShear_pair
#print axioms splitShear_range
#print axioms splitShear_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
